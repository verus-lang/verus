use std::io::{BufRead, BufReader, Write};
use std::process::{ChildStdin, ChildStdout};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::time::{Duration, Instant};

// this is only used in print command
pub const DONE: &str = "<<Singular DONE>>";

pub struct SingularManager {
    pub singular_executable_name: String,
}

pub struct SingularProcess {
    requests: Option<Sender<Vec<u8>>>,
    /// Lines read from Singular's stdout; `None` signals EOF (or a read error)
    responses: Receiver<Option<String>>,
    child: std::process::Child,
}

/// Why `send_commands` did not return Singular's reply
#[derive(Debug)]
pub enum SingularError {
    /// Singular did not reply within the time limit; the process has been killed
    TimedOut(Duration),
    /// Singular closed its output (crashed, ran out of memory, or was killed) before replying
    Exited(Option<std::process::ExitStatus>),
}

/// this is similar to writer_thread in smt_process.rs
/// the way we ask for acknowledgement is slightly different
fn singular_writer_thread(requests: Receiver<Vec<u8>>, mut singular_pipe_stdin: ChildStdin) {
    while let Ok(req) = requests.recv() {
        let written = singular_pipe_stdin
            .write_all(&req)
            // ask for acknowledgement
            .and_then(|_| writeln!(&singular_pipe_stdin, "print (\"{}\");", DONE))
            .and_then(|_| singular_pipe_stdin.flush());
        if written.is_err() {
            // Singular has exited; the reader thread reports this as EOF
            return;
        }
    }
    // Singular may already have exited (e.g., killed after a timeout)
    let _ = singular_pipe_stdin.write_all(b"quit;\n");
}

/// Forward Singular's stdout line by line, so that the main thread can wait with a timeout
fn singular_reader_thread(
    mut singular_pipe_stdout: BufReader<ChildStdout>,
    responses: Sender<Option<String>>,
) {
    loop {
        let mut line = String::new();
        match singular_pipe_stdout.read_line(&mut line) {
            Ok(0) | Err(_) => {
                let _ = responses.send(None);
                return;
            }
            Ok(_) => {
                let line = line.replace("\n", "").replace("\r", "");
                if responses.send(Some(line)).is_err() {
                    return;
                }
            }
        }
    }
}

impl SingularManager {
    pub fn new() -> Result<Self, String> {
        match std::env::var("VERUS_SINGULAR_PATH") {
            Ok(singular_executable_name) => Ok(SingularManager { singular_executable_name }),
            Err(_) => Err("cannot find Singular: to use `integer_ring`, set `VERUS_SINGULAR_PATH` to the path of the Singular executable".to_string()),
        }
    }

    pub fn launch(&self) -> Result<SingularProcess, String> {
        let mut child = std::process::Command::new(&self.singular_executable_name)
            .arg("--quiet")
            // .arg("--no-tty") // these options are potentially useful for debugging purposes
            // .arg("--no-shell")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .map_err(|e| {
                format!("could not execute Singular at `{}`: {}", self.singular_executable_name, e)
            })?;

        let child_stdout = child.stdout.take().expect("take stdout");
        let singular_pipe_stdout = BufReader::new(child_stdout);
        let (response_sender, responses) = channel();
        std::thread::spawn(move || singular_reader_thread(singular_pipe_stdout, response_sender));

        let child_stdin = child.stdin.take().expect("take stdin");
        let (sender, receiver) = channel();
        std::thread::spawn(move || singular_writer_thread(receiver, child_stdin));
        Ok(SingularProcess { requests: Some(sender), responses, child })
    }
}

impl SingularProcess {
    /// Send `commands` and collect the lines Singular prints in reply (blank lines are skipped).
    /// If `time_limit` elapses first, Singular is killed and `TimedOut` is returned.
    pub fn send_commands(
        &mut self,
        commands: Vec<u8>,
        time_limit: Option<Duration>,
    ) -> Result<Vec<String>, SingularError> {
        // Send request to writer thread
        self.requests
            .as_mut()
            .unwrap()
            .send(commands)
            .expect("internal error: failed to send to writer thread");
        let deadline = time_limit.map(|limit| (Instant::now() + limit, limit));
        let mut lines = Vec::new();
        loop {
            let response = match deadline {
                None => self.responses.recv().map_err(|_| RecvTimeoutError::Disconnected),
                Some((deadline, _)) => {
                    self.responses.recv_timeout(deadline.saturating_duration_since(Instant::now()))
                }
            };
            match response {
                Ok(Some(line)) if line == DONE => return Ok(lines),
                Ok(Some(line)) if line.is_empty() => {}
                Ok(Some(line)) => lines.push(line),
                Ok(None) | Err(RecvTimeoutError::Disconnected) => {
                    // Singular closed stdout, so it is exiting; give it a moment to report its
                    // exit status, but do not wait on it indefinitely
                    let grace = Instant::now() + Duration::from_secs(1);
                    let status = loop {
                        match self.child.try_wait() {
                            Ok(Some(status)) => break Some(status),
                            Ok(None) if Instant::now() < grace => {
                                std::thread::sleep(Duration::from_millis(10))
                            }
                            _ => {
                                let _ = self.child.kill();
                                break self.child.wait().ok();
                            }
                        }
                    };
                    return Err(SingularError::Exited(status));
                }
                Err(RecvTimeoutError::Timeout) => {
                    // kill (and reap) Singular so it does not keep running in the background
                    let _ = self.child.kill();
                    let _ = self.child.wait();
                    return Err(SingularError::TimedOut(deadline.unwrap().1));
                }
            }
        }
    }
}

impl Drop for SingularProcess {
    fn drop(&mut self) {
        std::mem::drop(self.requests.take());
        // Waiting on an already-reaped child returns its saved status, so this is safe after a kill
        if let Err(e) = self.child.wait() {
            panic!("Singular process exited with error: {:?}", e);
        }
    }
}

pub fn log_singular(context: &mut crate::context::Context, query: &String, _func_span: &str) {
    context.air_initial_log.comment(&query);
    context.air_middle_log.comment(&query);
    context.air_final_log.comment(&query);

    // TODO restore these context.singular_log.as_mut().unwrap().write(format!("// {}\n", func_span).as_bytes()).unwrap();
    // TODO restore these context.singular_log.as_mut().unwrap().write(format!("{}\n", query).as_bytes()).unwrap();
}
