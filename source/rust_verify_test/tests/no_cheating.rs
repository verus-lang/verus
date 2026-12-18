#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_body ["--no-cheating"] => verus_code! {
        #[verifier::external_body] fn no_good() // FAILS
        {}
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_body_trait ["--no-cheating"] => verus_code! {
        trait A {
            #[verifier::external_body] fn no_good(&self) // FAILS
            {}
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_body_trait_impl ["--no-cheating"] => verus_code! {
        trait A {
            fn no_good(&self) {}
        }

        struct S;

        impl A for S {
            #[verifier::external_body] fn no_good(&self) // FAILS
            {}
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_assume ["--no-cheating"] => verus_code! {
        proof fn test() {
            assume(1 + 1 == 3); // FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_admit ["--no-cheating"] => verus_code! {
        proof fn test() {
            admit(); // FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_assume_proof_block ["--no-cheating"] => verus_code! {
        fn test() {
            proof {
                assume(1 + 1 == 3); // FAILS
            }
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_admit_proof_block ["--no-cheating"] => verus_code! {
        fn test() {
            proof {
                admit(); // FAILS
            }
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_assume_spec ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        pub assume_specification<T, U> [Option::<(T, U)>::unzip](a: Option<(T, U)>) // FAILS
            -> (r: (Option<T>, Option<U>))
            ensures false
        ;
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_via_fn ["--no-cheating", "--no-verify"] => verus_code! {
        spec fn up(i: int) -> int
            decreases i via no_good
        {
            up(i + 1)
        }

        #[verifier::external_body]
        #[via_fn]
        proof fn no_good(i: int) // FAILS
        {}
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_admit_exec_allows_no_decreases_clause ["--no-cheating"] => verus_code! {
        #[verifier::assume_termination]
        fn a(mut i: u64)
            requires i <= 10,
        {
            a(i)
        }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::assume_termination]` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_ok ["--no-cheating"] => verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external_type_specification]
        struct ExSomeStruct(SomeStruct);

        fn test() {
            let ss = SomeStruct { t: 5 };
            assert(ss.t == 5);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_external_body ["--no-cheating"] => verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external_type_specification]
        #[verifier::external_body]
        struct ExSomeStruct(SomeStruct);
    } => Err(err) => assert_vir_error_msg(err, "`external_type_specification` cannot be used with `external_body` in untrusted code")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_drop ["--no-cheating"] => verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external]
        impl Drop for SomeStruct {
            fn drop(&mut self) { }
        }

        #[verifier::external_type_specification]
        struct ExSomeStruct(SomeStruct);
    } => Err(err) => assert_vir_error_msg(err, "`external_type_specification` cannot be used for a type with a `Drop` impl in untrusted code")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_drop_enum ["--no-cheating"] => verus_code! {
        #[verifier::external]
        enum SomeEnum { A, B }

        #[verifier::external]
        impl Drop for SomeEnum {
            fn drop(&mut self) { }
        }

        #[verifier::external_type_specification]
        struct ExSomeEnum(SomeEnum);
    } => Err(err) => assert_vir_error_msg(err, "`external_type_specification` cannot be used for a type with a `Drop` impl in untrusted code")
}

test_verify_one_file! {
    #[test] test_external_type_specification_drop_and_external_body_without_no_cheating verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external]
        impl Drop for SomeStruct {
            fn drop(&mut self) { }
        }

        #[verifier::external_type_specification]
        #[verifier::external_body]
        struct ExSomeStruct(SomeStruct);
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_spec_with_ok ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;

        #[verus_spec(ret =>
            with Ghost(g): Ghost<int> -> out: Ghost<int>
            requires x == g, x < 100,
            ensures ret == x + 1, out@ == g + 1,
        )]
        fn inc(x: u64) -> u64 {
            proof_decl! { let ghost res = g + 1; }
            proof_with! { |= Ghost(res) }
            x + 1
        }

        #[verus_spec(ret =>
            with Ghost(g): Ghost<int>
            requires x == g, x < 100,
            ensures ret == x + 1,
        )]
        const fn const_inc(x: u64) -> u64 {
            x + 1
        }

        #[verus_verify]
        struct Counter {
            val: u64,
        }

        #[verus_verify]
        impl Counter {
            #[verus_spec(ret =>
                with Ghost(g): Ghost<int>
                requires self.val == g, self.val < 100,
                ensures ret == g + 1,
            )]
            fn next(&self) -> u64 {
                self.val + 1
            }
        }

        #[verus_spec]
        fn caller() {
            #[verus_spec(with Ghost(5) => Ghost(out))]
            let a = inc(5);
            proof! {
                assert(a == 6);
                assert(out == 6);
            }

            #[verus_spec(with Ghost(5))]
            let b = const_inc(5);
            proof! {
                assert(b == 6);
            }

            let c = Counter { val: 5 };
            #[verus_spec(with Ghost(5))]
            let d = c.next();
            proof! {
                assert(d == 6);
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_spec_with_external_body_fails ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;

        #[verus_verify(external_body)]
        #[verus_spec(
            with Ghost(_g): Ghost<int>,
            ensures false,
        )]
        fn cheat() {}
    } => Err(err) => assert_vir_error_msg(err, "`external_body`/`assume_specification` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_spec_with_assume_fails ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;

        #[verus_spec(
            with Ghost(_g): Ghost<int>,
            ensures false,
        )]
        fn cheat() {
            proof! { assume(false); }
        }
    } => Err(err) => assert_vir_error_msg(err, "`assume`/`admit` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_hand_written_internal_exempt_fn_fails ["--no-cheating"] => verus_code! {
        #[verus::internal(no_cheating_exempt)]
        #[verifier::external_body]
        fn cheat() {}
    } => Err(err) => assert_vir_error_msg(err, "`#[verus::internal(...)]` attributes must not be used directly")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_hand_written_internal_exempt_assume_fails ["--no-cheating"] => verus_code! {
        proof fn cheat() {
            #[verus::internal(no_cheating_exempt)]
            assume(false);
        }
    } => Err(err) => assert_vir_error_msg(err, "`#[verus::internal(...)]` attributes must not be used directly")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_state_machine_ok ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;
        use verus_state_machines_macros::state_machine;

        state_machine! {
            CounterSM {
                fields {
                    pub count: int,
                }

                init! {
                    initialize() {
                        init count = 0;
                    }
                }

                transition! {
                    increment() {
                        require(pre.count < 10);
                        assert(pre.count >= 0) by {
                            assert(pre.invariant());
                        };
                        update count = pre.count + 1;
                    }
                }

                #[invariant]
                pub fn inv(self) -> bool {
                    self.count >= 0 && self.count <= 10
                }

                #[inductive(initialize)]
                fn initialize_inductive(post: Self) {}

                #[inductive(increment)]
                fn increment_inductive(pre: Self, post: Self) {}
            }
        }

        verus! {
            proof fn use_sm() {
                let s0 = CounterSM::State { count: 0 };
                let s1 = CounterSM::State { count: 1 };
                CounterSM::show::initialize(s0);
                CounterSM::show::increment(s0, s1);
                let _s2 = CounterSM::take_step::increment(s0);
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_tokenized_state_machine_ok ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;
        use verus_state_machines_macros::tokenized_state_machine;

        tokenized_state_machine! {
            TokenizedSM {
                fields {
                    #[sharding(constant)]
                    pub limit: nat,

                    #[sharding(variable)]
                    pub total: nat,

                    #[sharding(count)]
                    pub credits: nat,

                    #[sharding(option)]
                    pub slot: Option<nat>,

                    #[sharding(persistent_option)]
                    pub sealed: Option<nat>,
                }

                init! {
                    initialize(limit: nat) {
                        init limit = limit;
                        init total = 0;
                        init credits = 0;
                        init slot = None;
                        init sealed = None;
                    }
                }

                transition! {
                    mint() {
                        require(pre.total < pre.limit);
                        assert(pre.total <= pre.limit) by {
                            assert(pre.invariant());
                        };
                        update total = pre.total + 1;
                        add credits += (1);
                    }
                }

                transition! {
                    seal() {
                        add sealed (union)= Some(pre.limit);
                    }
                }

                #[invariant]
                pub fn inv(self) -> bool {
                    self.total == self.credits
                        && self.total <= self.limit
                        && match self.sealed {
                            Some(v) => v == self.limit,
                            None => true,
                        }
                }

                #[inductive(initialize)]
                fn initialize_inductive(post: Self, limit: nat) {}

                #[inductive(mint)]
                fn mint_inductive(pre: Self, post: Self) {}

                #[inductive(seal)]
                fn seal_inductive(pre: Self, post: Self) {}
            }
        }

        verus! {
            proof fn use_tokenized_sm() {
                let tracked (
                    Tracked(inst),
                    Tracked(mut total),
                    Tracked(mut credits),
                    Tracked(_slot),
                    Tracked(_sealed),
                ) = TokenizedSM::Instance::initialize(2);
                let tracked inst_copy = inst.clone();
                assert(inst.id() == inst_copy.id());
                assert(inst.limit() == 2);

                let tracked c1 = inst.mint(&mut total);
                credits.join(c1);
                let tracked c2 = credits.split(1);
                credits.join(c2);
                let tracked sealed_tok = inst.seal();
                let tracked sealed_tok2 = sealed_tok.clone();
                sealed_tok.agree(&sealed_tok2);
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_tokenized_state_machine_assume_in_assert_by_fails ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;
        use verus_state_machines_macros::tokenized_state_machine;

        tokenized_state_machine! {
            BadAssertSM {
                fields {
                    #[sharding(variable)]
                    pub x: int,
                }

                init! {
                    initialize() {
                        init x = 0;
                    }
                }

                transition! {
                    step() {
                        require(pre.x == 0);
                        assert(false) by {
                            assume(false);
                        };
                        update x = 1;
                    }
                }

                #[invariant]
                pub fn inv(self) -> bool {
                    true
                }

                #[inductive(initialize)]
                fn initialize_inductive(post: Self) {}

                #[inductive(step)]
                fn step_inductive(pre: Self, post: Self) {}
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`assume`/`admit` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_tokenized_state_machine_assume_in_inductive_fails ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;
        use verus_state_machines_macros::tokenized_state_machine;

        tokenized_state_machine! {
            BadInductiveSM {
                fields {
                    #[sharding(variable)]
                    pub x: int,
                }

                init! {
                    initialize() {
                        init x = 0;
                    }
                }

                transition! {
                    step() {
                        update x = pre.x + 1;
                    }
                }

                #[invariant]
                pub fn inv(self) -> bool {
                    self.x == 0
                }

                #[inductive(initialize)]
                fn initialize_inductive(post: Self) {}

                #[inductive(step)]
                fn step_inductive(pre: Self, post: Self) {
                    assume(false);
                }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`assume`/`admit` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_macro_rules_internal_exempt_fn_fails ["--no-cheating"] => verus_code! {
        macro_rules! forge_exempt_fn {
            () => {
                #[verus::internal(no_cheating_exempt)]
                #[verifier::external_body]
                fn cheat() {}
            };
        }

        forge_exempt_fn!();
    } => Err(err) => assert_vir_error_msg(err, "`#[verus::internal(...)]` attributes must not be used directly")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_macro_rules_internal_exempt_assume_fails ["--no-cheating"] => verus_code! {
        macro_rules! forge_exempt_assume {
            () => {
                #[verus::internal(no_cheating_exempt)]
                assume_(false);
            };
        }

        proof fn cheat() {
            forge_exempt_assume!();
        }
    } => Err(err) => assert_vir_error_msg(err, "`#[verus::internal(...)]` attributes must not be used directly")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_spec_with_unverified_call_fails ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;

        #[verus_spec(ret =>
            with Ghost(g): Ghost<int>
            requires x == g, x < 100,
            ensures ret == x + 1,
        )]
        fn inc(x: u64) -> u64 {
            x + 1
        }

        #[verus_spec]
        fn caller() {
            let _ = inc(5); // FAILS: calls unverified wrapper which requires(false)
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_tokenized_state_machine_external_body_inductive_fails ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;
        use verus_state_machines_macros::tokenized_state_machine;

        tokenized_state_machine! {
            BadExtBodyInductiveSM {
                fields {
                    #[sharding(variable)]
                    pub x: int,
                }

                init! {
                    initialize() {
                        init x = 0;
                    }
                }

                transition! {
                    step() {
                        update x = pre.x + 1;
                    }
                }

                #[invariant]
                pub fn inv(self) -> bool {
                    self.x == 0
                }

                #[inductive(initialize)]
                fn initialize_inductive(post: Self) {}

                #[verifier::external_body]
                #[inductive(step)]
                fn step_inductive(pre: Self, post: Self) {}
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "`external_body`/`assume_specification` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_tokenized_state_machine_storage_property_readonly_ok ["vstd", "--no-cheating"] => code! {
        use vstd::prelude::*;
        use verus_state_machines_macros::tokenized_state_machine;

        tokenized_state_machine! {
            StorageSM {
                fields {
                    #[sharding(variable)]
                    pub val: Option<int>,

                    #[sharding(storage_option)]
                    pub storage: Option<int>,
                }

                init! {
                    initialize() {
                        init val = None;
                        init storage = None;
                    }
                }

                transition! {
                    deposit_val(x: int) {
                        require(pre.val.is_none());
                        update val = Some(x);
                        deposit storage += Some(x);
                    }
                }

                property! {
                    borrow_val() {
                        require(pre.val.is_some());
                        guard storage >= Some(pre.val.unwrap());
                    }
                }

                readonly! {
                    inspect_val() {
                        require(pre.val.is_some());
                        birds_eye let s = pre.storage;
                        assert(s == pre.val) by {
                            assert(pre.invariant());
                        };
                    }
                }

                transition! {
                    withdraw_val() {
                        require(pre.val.is_some());
                        birds_eye let x = pre.storage.unwrap();
                        withdraw storage -= Some(x);
                        update val = None;
                    }
                }

                #[invariant]
                pub fn inv(self) -> bool {
                    self.val == self.storage
                }

                #[inductive(initialize)]
                fn initialize_inductive(post: Self) {}

                #[inductive(deposit_val)]
                fn deposit_val_inductive(pre: Self, post: Self, x: int) {}

                #[inductive(withdraw_val)]
                fn withdraw_val_inductive(pre: Self, post: Self) {}
            }
        }

        verus! {
            proof fn use_storage_sm(tracked v: int) {
                let tracked (Tracked(inst), Tracked(mut val)) =
                    StorageSM::Instance::initialize(None);
                inst.deposit_val(v, &mut val, v);
                let tracked _borrowed = inst.borrow_val(&val);
                let tracked _out = inst.withdraw_val(&mut val);
            }
        }
    } => Ok(())
}
