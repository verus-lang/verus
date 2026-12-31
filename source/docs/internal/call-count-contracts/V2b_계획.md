# V2b 계획: 두 번째 카운터 RC dup/drop

> 2026-12-03. 사용자가 고른 두 번째 카운터는 RC dup/drop입니다(RNG/DRBG 대신).
> 기준: fork `fip-refactor` @2edb1fe04 (PR #4 머지 직후), 교환 형식 1.1, 백엔드 fa1e9e7.

## 1. 목표

V2_계획.md 5절에서 정한 V2b의 목적은 **형식을 고정하기 전에 두 번째 카운터를 넣어서, 교환 형식과 검사기가 alloc/dealloc 전용으로 굳은 곳을 찾아 고치는 것**입니다. 조사 문서 5.5절의 표현으로는 "일반 틀이 실제로 일반적인지 확인하는 용도"입니다.

## 2. 세는 것

| label | 세는 것 | 대수 | 비고 |
|---|---|---|---|
| `rc_dup` | `Rc::clone`, `Arc::clone` 호출(참조 카운트 증가) | `Nat`, 덧셈형, 하한 허용 | `Rc::new` 는 세지 않음(할당이고 카운트는 1로 시작) |
| `rc_drop` | `Rc`/`Arc` 값의 drop(감소). 다른 타입의 drop glue 안에 든 것도 셈 | `Nat`, 덧셈형, 하한 허용 | 마지막 참조일 때의 해제는 기존 `dealloc` 이 셈 |

- `Arc` 는 원자적 연산이라 따로 세는 쪽이 실용 가치가 큽니다(조사 문서 2.2: "이 경로에서 원자적 RC 연산 0회"). 그래서 label 이름에 종류를 붙여 `rc_dup`/`rc_drop`(Rc)과 `arc_dup`/`arc_drop`(Arc)으로 넷을 두는 안도 있습니다. **권장은 넷**입니다. 형식 쪽 비용은 둘과 같고, 사용자가 쓰지 않는 label은 상한이 없을 뿐입니다.
- drop 쪽 개수는 dealloc과 같은 방식입니다. 타입별로 `drop_rc_drops::<T>(v)` 같은 spec 값을 두고, `Rc<T>` 는 `1 + 0`(안의 값은 마지막 참조일 때만 drop되므로 상한은 `1 + drop_rc_drops(*r)`, 하한은 1), `Box<T>`·`Option<T>`·튜플은 안쪽 합, `Copy`/`NoDeallocDrop` 류 타입은 0입니다. 이 표는 `vstd/alloc_check.rs` 의 dealloc 공리와 1:1로 대응합니다.

## 3. 형식에서 바뀌어야 하는 곳 (지금 찾은 것)

1. `ClosedRow` 가 `alloc`, `dealloc`, `stack` 고정 필드입니다. label 목록(`labels`)은 이미 일반적이지만 행은 그렇지 않습니다. → `ClosedRow` 에 `other: {label: Interval}` 맵을 더하거나(1.2, 하위 호환), 행 전체를 `{label: Interval}` 로 바꿉니다(2.0). **권장은 1.2의 맵 추가**입니다. 기존 export와 검사기가 그대로 동작합니다.
2. 행 변수 카운터 항 `call_allocations`/`call_deallocations` 가 label별 생성자입니다. → `call_count{label, rv}` 하나로 일반화하고, 기존 둘은 그 설탕으로 둡니다.
3. `Body::Charge` 는 이미 `label` 을 가집니다. 바꿀 것 없음.
4. spec 값 bound(`app.bound`, `CallRec.app_bounds`)는 label과 무관합니다. 바꿀 것 없음.
5. 검사기의 `label_interval`, `counter_term` 이 `"alloc" | "dealloc"` 로 분기합니다. → label 표를 export의 `labels` 에서 읽게 합니다.

## 4. 계약을 어디에 쓰고 누가 검사하나 (결정 필요)

| 안 | 내용 | 비용 | 건전성 |
|---|---|---|---|
| **A. 일반 label 기계를 Verus에** | 1단계 초안 4.3절의 `uses { rc_dup: <= n, .. }` 표면 문법, label별 ghost 카운터, label별 drop spec과 공리. alloc/dealloc도 나중에 이 기계의 인스턴스로 옮길 수 있음 | 큼. 문법(builtin_macros, verusfmt, verus-analyzer), VIR, SST, 공리, 시험. dealloc 하나에 지금 400곳 남짓이 걸려 있음 | Verus가 검증(TCB 안) |
| **B. RC 전용 절** | `rc_dups n`, `rc_drops n` 를 `allocates`/`deallocates` 처럼 추가 | A보다 조금 작지만 drop glue 계수 기계를 거의 그대로 복제. 일반화 시험이라는 목적에는 맞지 않음 | Verus가 검증 |
| **C. 내보내기와 백엔드만** | Verus 문법은 건드리지 않고 속성 `#[verifier::uses("rc_dup <= n")]` 을 VIR까지 그대로 싣고, exporter가 RC 연산을 `Charge` 로 내보내고, 백엔드 검사기가 검사 | 작음. fork는 속성 하나와 exporter, 백엔드는 label 일반화 | 백엔드 판정만(TCB 밖). Verus는 이 계약을 검증하지 않음 |

**권장은 C**입니다. V2b의 목적이 형식과 검사기의 일반성 시험이고, C로도 3절의 변경을 모두 겪어 봅니다. 백엔드가 TCB 밖에 있고 결과를 C 번역으로 Verus가 다시 검사한다는 트랙 결정(2026-12-02)과도 맞습니다. A는 1단계 구현(rely-guarantee + grade 대수 + 표면 문법을 한 덩어리로)에서 하는 것이 맞습니다.

C를 고르면 백엔드의 판정은 지금처럼 proved/refuted/unknown이지만, alloc/dealloc과 달리 **Verus가 확인한 정답이 없습니다**. 그래서 완료 기준 3("Verus가 통과시킨 export에서 refuted 0")을 그대로 쓸 수 없고, 대신 손으로 정답을 단 시험 집합(통과해야 하는 것과 refuted가 나와야 하는 것)을 기준으로 씁니다.

## 5. 작업 순서 (C 기준)

1. 형식 1.2: `ClosedRow.other`, `Term::CallCount{label, ..}`, 스키마 문서 갱신.
2. 검사기: label 표를 export에서 읽기, 새 label의 행·충전·호출 위임 처리, 손으로 만든 시험.
3. fork: `#[verifier::uses(..)]` 속성 파싱(rust_verify) → `FunctionAttrs` 에 문자열로 보관 → exporter가 행으로 냄.
4. fork exporter: `Rc::clone`/`Arc::clone` 호출을 `Charge{label: rc_dup|arc_dup, amount: 1}` 로, drop을 타입별 개수로(`Rc` 1, 컨테이너는 안쪽 합, 모르는 타입은 `None` = 상한 없음).
5. 정답 시험 집합: fork 시험 파일 하나(`cnt_export_rc.rs`)에 통과/위반 사례를 두고 corpus로 백엔드에 넣음.
6. 결과 정리, PR.

## 6. 결과 (2026-12-03, 범위 C)

fork PR newsniper-org/verus#5 (브랜치 `claude/project-thread-stpzgu`, a7a89d97d; 외부 함수 기본값 제거 f35e87136), 백엔드 f3b8799 (검사기 수정·선언 파일 878bc63). fork 전체 스위트 6296 통과 / 0 실패 / 63 ignored (f35e87136에서도 같음).

### 6.1 구현

- **계약 표기**: `vstd::cnt` 의 `counts(label, lo, hi)`, `counts_at_most(label, hi)`, `counts_at_least(label, lo)` 를 `ensures` 에 씁니다. label은 `RcLabel::{RcDup, RcDrop, ArcDup, ArcDrop}`. 모두 `true` 라 Verus 검증은 그대로이고, exporter가 `row.closed.other` 로 냅니다.
- **clone**: Verus는 전역 할당자의 `Rc`/`Arc` clone을 항등식으로 바꿔서 VIR에서 사라집니다. `-V emit-cnt` 일 때만 exec clone 옆에 `proof { vstd::cnt::clone_event::<Rc<T>>(); }` 를 넣고, exporter가 이를 `charge {label: rc_dup|arc_dup, amount: 1, origin: clone}` 로 냅니다. 이 표지가 없는 실행(일반 검증)은 바뀌지 않습니다.
- **drop**: 원래 drop 충전은 `deallocates` 가 있는 함수에만 들어갑니다. `-V emit-cnt` 이고 `vstd::cnt` 표지가 있는 함수도 충전을 넣고, 이 충전은 카운터가 없으므로 SST에서 아무것도 하지 않습니다(`ast_to_sst.rs`). exporter는 각 drop에 타입별 감소 수를 붙입니다. `Rc` 자신이 1이고, 마지막 참조이면 안쪽 값도 drop하므로 상한은 1에 안쪽 값을 더한 값입니다. `Box`·`Option`·`Result`·튜플·사용자 struct/enum(`Drop` impl 없음)은 필드 합이고, enum은 변형별 최소·최대입니다. `Vec`/`VecDeque` 는 원소가 RC 없음이면 0, 아니면 `[0, ∞]` 입니다. `Copy`/`NoDeallocDrop` 타입은 0입니다.
- **외부 함수의 RC 행** (2026-12-03 수정): 표지가 없는 외부 함수는 `Rc`/`Arc` 의 `clone` impl(증가 1회, rust 1.100.0 `library/alloc/src/rc.rs:2624-2627`, `sync.rs:2520-2532`)만 행을 받고, 나머지는 RC 행이 없습니다. 처음 구현은 "제네릭이 아니고 시그니처에 `Rc`/`Arc` 가 없으면 0"이라는 가정을 넣었는데, 사용자 결정(목록 방식)에 따라 없앴습니다.
- **선언 파일** (백엔드, 형식 `cnt-decls-1`): export에 행이 없는 외부 함수의 RC 행을 손으로 적는 파일입니다. plain JS에 `.d.ts` 를 붙이는 것과 같은 자리이고, **검사되지 않고 신뢰됩니다**. 함수 id별로, 필요하면 인스턴스(타입 인자 패턴, `*` 허용)별로 행과 근거(`why`)를 적습니다. std/vstd용 기본 목록은 `decls/std.json` 에 있고, 서드파티 crate용은 `verus-cnt check --decls <file>` 로 더합니다(`--no-std-decls` 로 기본 목록 제외). alloc/dealloc은 선언할 수 없습니다(Verus가 검사). 선언에 기대어 나온 판정은 믿은 선언을 `trusted` 로 나열합니다. 서드파티 crate를 Verus로 검증해서 export를 함께 넣으면 그 함수는 선언 대신 몸체로 검사되고 신뢰가 필요 없습니다.
- **검사기 수정** (2026-12-03): 행에 해당 label이 없는 함수 호출을 0회로 세던 것을 `[0, ∞]` 로 고쳤습니다. 이 버그 때문에 `loop_ok` 가 근거 없이 proved였습니다(`into_iter`, for 루프의 `next` 는 RC 행이 없었음). 지금은 `decls/std.json` 의 선언 3개(`IntoIterator` 일괄 impl, `VerusForLoopWrapper::new`, 정수·`char` 의 `Range` 에 대한 `VerusForLoopWrapper::next`)를 믿고 proved이며, 선언 없이는 unknown입니다. alloc/dealloc은 모든 행에 들어 있어서 영향이 없습니다.

### 6.2 형식에서 실제로 바뀐 곳

3절의 예상 그대로입니다. `ClosedRow.other`, `call_count`, 검사기의 label 표(export의 `labels` 에서 읽음)가 바뀌었습니다. 그 밖에 예상하지 못한 것이 하나 있었습니다. **카운터가 VIR에서 보이지 않는 연산**(항등식으로 바뀐 clone)은 형식만 고쳐서는 셀 수 없고, 생산자 쪽에 표지가 필요합니다. 범용 label 기계(안 A)를 만들 때는 label마다 "어디서 세는가"를 rust_verify 단계에서 정해야 한다는 뜻입니다.

### 6.3 정답 시험 집합 (fork `cnt_export_rc_counts`, 함수 16개)

| 기대 | 함수 수 | 검사기 판정 |
|---|---|---|
| 참 (`*_ok`) | 11 | 11개 모두 proved (`loop_ok` 는 std 선언 3개를 믿고) |
| 거짓, 반례가 모든 경로 (`*_bad`) | 2 | 2개 모두 refuted |
| 거짓, 일부 경로·타입 정보 부족 (`*_np`) | 3 | 3개 모두 unknown (`cond_np`: 조건 하나의 한쪽만 반례, `drop_nested_np`: 안쪽 `Rc` 가 마지막 참조일 때만 반례, `vec_np`: 원소 수 모름) |

거짓 계약이 proved된 경우는 없습니다. 백엔드 시험 `rc_ground_truth` 로 고정했습니다. 기존 alloc/dealloc corpus(290개)도 1.2로 다시 만들었고, 수치는 V2_계획.md §6.5와 같습니다(refuted 0).
