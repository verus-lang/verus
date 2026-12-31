# V2c 계획: 교환 형식 고정과 안정적인 함수 식별

> 2026-12-04. 사용자 순서: [형식 고정 + 선언 파일의 함수 식별] → 조기 return의 drop 이중 계산 → alloc/dealloc의 남은 unknown.
> 기준: fork `fip-refactor` @4ce5c6638 (PR #5 머지), 교환 형식 1.2, 백엔드 f27c14e.

## 1. 두 문제가 한 문제인 이유

- **형식 고정**: V2b(RC)로 형식의 일반성을 시험했습니다. 그 결과 alloc/dealloc 전용으로 굳은 곳이 두 군데 남았습니다. 하나는 `ClosedRow` 의 `alloc`/`dealloc`/`stack` 고정 필드와 `other` 맵의 이중 구조입니다. 다른 하나는 `call_allocations`/`call_deallocations` 와 `call_count` 의 이중 구조입니다. 1.2는 이 둘을 하위 호환으로 덧붙인 상태입니다.
- **함수 식별**: 선언 파일은 export의 `id`(Verus 경로)로 함수를 찾습니다. 그런데 impl 안의 함수 id는 `alloc::vec::impl&%44::push` 처럼 **모듈 안 impl 순번**을 씁니다. 이 번호는 std의 impl 순서(Rust 버전), vstd의 impl 순서(Verus 버전)에 따라 바뀝니다. 현재 corpus의 외부 함수 가운데 이런 id가 대부분입니다. 그래서 선언 파일이 버전마다 조용히 빗나갈 수 있습니다. 빗나가면 판정이 unknown으로 떨어질 뿐 건전성은 깨지지 않습니다. 하지만 목록을 유지할 수 없습니다.
- 식별 문제를 풀려면 export에 새 필드를 넣어야 하므로, 형식 고정과 같은 변경으로 묶는 것이 맞습니다.

## 2. 함수 식별: rustc 정의 경로

fork의 rust_verify는 각 VIR 함수의 실제 `DefId` 를 압니다. `assume_specification` 이면 `external_id`, 아니면 자기 `id` 입니다. 여기서 `tcx.def_path_str` 를 trimmed/visible 경로 없이 부르면 Rust 고유의 경로를 얻습니다.

| 종류 | `id` (지금) | `rust_path` (제안) |
|---|---|---|
| 고유 메서드 | `alloc::vec::impl&%44::push` | `alloc::vec::Vec::<T, A>::push` |
| trait impl | `core::iter::traits::collect::impl&%0::into_iter` | `<I as core::iter::IntoIterator>::into_iter` |
| vstd | `vstd::std_specs::iter::impl&%12::next` | `vstd::std_specs::iter::VerusForLoopWrapper::<I>::next` |

(표의 오른쪽 열은 예상 모양입니다. 정확한 글자열은 구현하면서 확인합니다.)

- impl 순번이 아니라 **Self 타입과 trait** 으로 정해지므로, impl을 옮기거나 더해도 바뀌지 않습니다. trait impl은 coherence 규칙 때문에 (Self, trait) 쌍이 겹치지 않습니다.
- 바뀌는 경우는 Rust가 타입이나 trait의 정의 경로를 옮길 때입니다(예: `core::iter::traits::collect` 같은 내부 모듈). 이것은 드물고, 바뀌면 선언이 빗나가 unknown이 됩니다(안전한 쪽).
- 저장 위치: `FunctionAttrsX` 에 `rust_path: Option<String>` 를 둡니다. 이 필드는 VIR 메타데이터(vstd.vir 등)에 함께 저장되므로, vstd를 거쳐 들어온 std 함수도 값을 가집니다. Verus 검증에는 쓰지 않습니다.
- 같은 `rust_path` 가 둘 이상이면(같은 타입의 다른 인스턴스에 대한 고유 impl 등) exporter가 그 함수들의 `rust_path` 를 비웁니다. 선언은 `id` 로만 찾게 됩니다.
- 선언 파일은 `rust_path` 로 찾고, 없으면 `id` 로 찾습니다. `decls/std.json` 은 `rust_path` 로 다시 씁니다.

## 3. 형식: 1.2 고정 vs 2.0

| 안 | 내용 | 비용 |
|---|---|---|
| **A. 2.0으로 정리하고 고정 (권장)** | `ClosedRow` 를 `{label: Interval}` 하나로(alloc/dealloc도 같은 맵, stack은 별도 필드로 유지), 카운터 항은 `call_count{label, row}` 하나로, `FunctionRec.rust_path` 추가. 그 뒤로는 2.x에서 **필드 추가만** 허용(소비자는 모르는 필드를 무시) | fork exporter와 백엔드 둘 다 손봄. 소비자가 지금 백엔드 하나뿐이라 비용이 가장 작은 시점 |
| B. 1.2를 고정하고 1.3으로 `rust_path` 만 추가 | 이중 구조(고정 필드 + `other`, 세 종류의 카운터 항)를 영구히 안고 감 | 지금은 가장 작음. 소비자(C 번역, ASPMT 백엔드)가 생길 때마다 이중 구조를 각자 처리 |

권장은 A입니다. 고정 뒤에는 바꾸기 어렵고, 지금은 바꿀 곳이 fork exporter와 백엔드 한 곳씩뿐입니다.

### 3.1 고정 규칙 (A, B 공통)

- `version` 은 `major.minor`. 같은 major 안에서는 선택 필드 추가와 새 label, 새 `origin` 값만 허용합니다.
- 소비자는 모르는 필드를 무시하고, 모르는 label은 검사하지 않으며, 모르는 major는 거부합니다.
- 항(`Term`)과 몸체(`Body`)의 새 변형은 major를 올립니다. 모르는 변형을 만난 소비자가 그것을 무시하면 건전하지 않기 때문입니다.
- 스키마 문서(V1_VIR_교환형식_스키마.md)에 2.0 절을 새로 두고, 1.x 절은 이력으로 남깁니다.

## 4. 작업 순서 (A 기준)

1. fork: `FunctionAttrsX.rust_path`(rust_verify에서 채움), exporter 2.0(행 맵, `call_count`, `rust_path`, 중복 비우기). 시험: 고유·trait·blanket·vstd 함수 각 하나의 `rust_path` 를 확인합니다.
2. 백엔드: `cnt-exchange` 2.0 타입, 검사기 label 처리 단순화, 선언을 `rust_path` 로 찾기, `decls/std.json` 재작성, corpus 재생성.
3. 측정: alloc/dealloc 판정, RC 정답 시험 집합이 그대로인지 확인합니다(형식만 바뀌므로 같아야 함).
4. 전체 스위트, PR.

## 5. 결과 (2026-12-04, A로 진행; 사용자 결정 전 권장안)

fork PR newsniper-org/verus#6 (`claude/project-thread-stpzgu`, d83dbb178 `rust_path`, ddbef6bb2 형식 2.0), 전체 스위트 6296 통과 / 0 실패 / 63 ignored. 백엔드 5d2b055.

- `rust_path` 예: `<I as core::iter::traits::collect::IntoIterator>::into_iter`, `alloc::vec::Vec::<T, A>::push`, `core::iter::range::<impl core::iter::traits::iterator::Iterator for core::ops::range::Range<A>>::next`, `vstd::std_specs::iter::VerusForLoopWrapper::<I>::next`. 자기 crate 함수는 crate 이름부터 씁니다(`test_crate::dup_ok`). 시험 export 두 파일의 외부 함수 63개 모두 값이 있었습니다.
- 형식 2.0: `row.closed` 는 `{label: Interval}`(alloc/dealloc은 늘 있음, 다른 label은 함수가 상한을 둘 때만, 없으면 `[0, ∞]`), `row.stack` 은 옆으로 옮김, 카운터 항은 `call_count{label, row}`, 상한 항은 `call_bound{label, row}`.
- 선언 파일은 `rust_path` 또는 `id` 중 하나로 함수를 지정합니다. `decls/std.json` 은 `rust_path` 로 다시 썼고 `Range<정수|char>::next` 를 더했습니다.
- 판정: 형식만 바뀐 부분에서는 판정 변화가 없습니다. 아래 drop 수정으로만 6건이 바뀌었습니다.

## 6. 조기 return의 drop 이중 계산 (2026-12-04)

검사기는 순차 실행의 상한을 모든 원소의 합으로 셌습니다. 그래서 `if c { drop(b); return } ; drop(b)` 가 2가 됐습니다. 이제 비용에 "끝까지 간 경로의 상한"을 따로 두고, 일찍 나간 경로에는 뒤 코드를 더하지 않습니다. 하한 계산은 그대로입니다. corpus에서 dealloc 6건이 unknown에서 proved로 바뀌었습니다. 그중 5건이 Verus 통과분(`early`, `if_let_returns`, `if_let_returns_rest`, `ret` 2건)이고, refuted는 0건입니다. Verus 통과분 dealloc proved는 332에서 337이 됐습니다.

## 7. 남은 unknown 줄이기: 형식 2.1 (2026-12-04)

- 함수 값 호출의 인자: `f(x)` 의 인자를 `call_allocations(f, (x,))` 의 튜플과 같은 모양으로 맞췄습니다. 그래서 requires `!f.allocates(x)` 가 그 호출의 카운터를 0으로 정합니다.
- 형식 2.1: `method_bounds`(bound 명세 `T: Clone with {..}`)와 `call_bounds`(vstd의 `T: FbipClone` 류 공리)를 더했습니다. 스키마 §17.1.
- 검사기: 두 목록에서 함수, label, 타입 인자, 인자 수가 맞는 상한을 찾아 호출 인자를 대입합니다.
- 남은 것: Fip 표지 trait에는 dealloc 공리가 vstd에 없어서 `dup`/`E::clone` 류의 dealloc은 여전히 unknown입니다. 측정 결과는 아래에 덧붙입니다.

### 7.1 측정 (fork 7de80e63d, 백엔드 f299f9a)

fork 전체 스위트 6297 통과 / 0 실패. Verus 통과분 판정: alloc proved 353→385, dealloc proved 337→339, refuted 0.
남은 unknown(Verus 통과분, alloc 79 / dealloc 125)의 주요 원인:
- vstd spec 값을 쓰는 상한(`vec_reserve_cost`, `seq_clone_*`, 타입 매개변수의 `drop_deallocations` 등)을 검사기가 계산된 상한과 비교하지 못함: alloc 51, dealloc 51.
- 지역 클로저 호출: dealloc 17, alloc 5.
- 반복 상한이 없는 while 루프: dealloc 14, alloc 5.
- 비선형(`impl&%9::eq` 같은 표지 trait 경유 연산의 비선형 상한, for 루프 반복×비용): 약 20.
- Fip 표지 trait의 dealloc 공리 부재(`dup`, `ne`, `cmp_gen` 류): 약 10.
- 크기를 모르는 assign_drop: dealloc 5.

### 7.2 형식 2.2 (fork b3f464f89, 백엔드 e044c3a)

사용자 결정(12-04): 2.0으로 고정. 2.2는 선택 필드 추가뿐입니다(스키마 §17.2).
- 타입 매개변수를 쓰는 spec 정의가 export에서 빠져 있었음 → `generic_spec_functions` 로 내보내고 백엔드가 타입 인자를 넣어 펼침.
- unsigned 값의 spec 적용은 0 이상.
- fork 전체 스위트 6298 통과 / 0 실패. Verus 통과분: alloc proved 385→396, dealloc 339→340, refuted 0.
- 남은 vstd spec 원인: `drop_deallocations` 가 지역 클로저 호출과 겹친 경우(클로저 쪽이 원인), `seq_clone_*`(재귀 정의라 펼칠 수 없음. vstd의 `lemma_seq_clone_allocates_zero` 같은 보조정리를 실어야 함), `spec_unwrap` 이 인자에 들어간 클로저 호출.

### 7.3 지역 클로저와 while 루프 (fork PR #7, 백엔드 f9b64f9)

- 지역 클로저: `let f = |..| ..; f(x)` 에서 export가 `f` 의 클로저를 몰랐음 → `CallRec.closure`(2.3), 백엔드가 그 클로저 행 사용.
- while/loop: Verus는 정수 `decreases d` 에 대해 완료되는 반복마다 `0 <= d < 시작 시 d` 를 검사하므로(recursion.rs `check_decrease`) 완료 반복 ≤ d0. d0은 루프 앞 같은 블록의 `let mut i = init;` 을 초기값으로 바꿔 구하고, 선언과 루프 사이에 그 변수가 나오면 포기합니다. 조건식에 비용이 있으면 마지막 조건 평가 몫으로 1을 더합니다.
- 백엔드: 반복 비용의 원자를 알려진 범위의 끝값으로 바꿔 상수로 만든 뒤 반복 수와 곱합니다.
- fork 전체 스위트 6300 통과 / 0 실패. Verus 통과분: alloc proved 396→400, dealloc 340→359, refuted 0. 남은 unknown: alloc 64, dealloc 105.

### 7.4 원소 Clone 기반 seq_clone 상한, Vec drop 상한 (fork PR #8, 백엔드 9d73d8c)

- `seq_clone_allocates` / `seq_clone_deallocations::<T>`: 재귀 정의라 펼칠 수 없음. export가 T의 `Clone` impl을 보고, 그 impl이 requires 없이 `allocates 0` / `deallocates 0` 이고 bound가 성립하면(또는 vstd 공리 `axiom_call_bounds` 가 0을 주면) [0,0] 범위를 함수 행과 호출 인스턴스 상한에 싣습니다. 인자 수와 무관하게 spec 적용에 범위를 붙이도록 `instance_bounds` 를 일반화했습니다.
- `Vec<T,A>` 의 drop: T와 A가 해제하지 않는 타입이면 drop_bound [0,1](버퍼 1회).
- 형식 변경 없음(2.3 그대로).
- fork 전체 스위트 6301 통과 / 0 실패. Verus 통과분: alloc proved 400→415, dealloc 359→363, refuted 0. 남은 unknown: alloc 49, dealloc 101.

남은 원인 전부(Verus 통과분, 판정 하나당 첫 원인으로 셈):
- dealloc `drop_deallocations` 상한 비교 실패 23, `spec_unwrap` 과 겹친 것 9: drop flag 상태와 Vec 버퍼 상태의 상관관계가 필요함(현재 검사기 범위 밖).
- 반복 상한 없는 루프: dealloc 10, alloc 5 (while let, slice·iterator for 루프).
- alloc 상한 비교 실패(원인 미분류 "other") 9, dealloc 7: 사용자 정의 allocator 크기·제네릭 클로저 등.
- assign_drop 크기 미상: dealloc 5.
- alloc `spec_unwrap` 상한 5 (클로저 인자 안의 spec_unwrap).
- `seq_clone_deallocations` 5: T의 Clone이 `deallocates 0` 이 아닌 경우(예: 제네릭 T). 남은 정상 한계.
- 비선형: for 반복×비용 4, 표지 trait 연산(`impl&%9::eq` 4, `impl&%10::lt` 3, `into` 5, `Range::contains` 2, `Option::insert` 1).
- 상한 없는 trait 메서드(제네릭 호출): `Clone::clone` 3, `Into::into` 6, `PartialEq::ne` 2, `Add::add` 2, `Ord::cmp` 2.
- vstd 비용 spec 미전개: `iter_next_cost` 3, `iter_next_deallocations` 1, `seq_contains_*` 4, `slice_sort_unstable_*` 4, `hash_lookup_cost` 2.
- 지역 함수 값 호출(클로저 안 `in_closure`) 2, 그 외 1건짜리 몇 개.

### 7.5 루프 탈출 상한(형식 2.4), vstd 비용 공리 확대 (fork PR #9, 백엔드 60927f5)

- 형식 2.4: `LoopRec.exit_bounds: [{label, lo?, hi?}]`. 루프의 `invariant`/`ensures` 절(InvariantExceptBreak 제외)에서 `allocated()`/`deallocated()` 를 `<=,<,==,>=,>` 로 비교한 conjunct를 읽습니다. 우변의 지역 변수는 다른 conjunct가 주는 그 변수의 상한으로 바꿉니다. `for` 루프가 감싼 `{let x=..; inv}` 는 inv가 x를 쓰지 않을 때 벗겨냅니다.
- 백엔드: 함수 본문을 평탄화(중첩 Seq, guard 없는 단일 arm match)한 최상위 Seq에서, `return` 이 없는 루프의 탈출 상한 `hi` 로 누적 비용을 대체합니다(`lo` 가 있으면 하한도).
- vstd 비용 공리: 매개변수가 여럿인 공리(각 인자가 서로 다른 매개변수, `ReadPlace(Local)` 포함), 적용의 타입 인자로 맞추는 `FactKind::Value`, 확장 trait(`trait TSpec: Tr`)의 impl을 통한 trait bound, 백엔드 `Self%` 치환, 인자 없는 bool spec 적용([1,1]/[0,0])을 `cond_value` 에 사용. `seq_contains_*`, `seq_ne/eq_deallocations` 도 원소 메서드가 0이면 0.
- fork 전체 스위트 6303 통과 / 0 실패. Verus 통과분: alloc proved 415→430(unknown 49→34), dealloc 363→398(unknown 101→66), refuted 0.

남은 원인 전부(Verus 통과분, 판정 하나당 첫 원인으로 셈; alloc 34, dealloc 66):
- dealloc: `drop_deallocations` 상한 비교 실패 23, `spec_unwrap` 과 겹친 것 9, `result` 와 겹친 것 1, `seq_prefix_drop_deallocations` 1. drop flag 상태와 버퍼 상태의 상관관계가 필요함(검사기 범위 밖).
- 상한 비교 실패, 특정 spec 없음("other"): alloc 9(사용자 정의 allocator 크기 `sizes` 등), dealloc 7(제네릭 `generic` 등).
- alloc `spec_unwrap` 상한 5, `result`+`spec_unwrap` 1 (클로저 인자 안의 spec_unwrap).
- assign_drop 크기 미상: dealloc 5 (`overwrite_through_ref` 등).
- 상한 없는 trait 메서드(제네릭 호출): `Clone::clone` dealloc 3, `Into::into` alloc 3·dealloc 3, `PartialEq::ne` dealloc 2, `Add::add` alloc 2·dealloc 1, `Ord::cmp` dealloc 2, `From::from` dealloc 1.
- 비선형: `impl&%3::into` alloc 3·dealloc 2, `Range::contains` alloc 2·dealloc 1, `Option::insert` dealloc 1, `outer`/`outer2` alloc 2·dealloc 2, `cmp::max` alloc 1, `Option::clone` alloc 1.
- 지역 함수 값 호출(`in_closure`): dealloc 2.
- 1건씩 남은 vstd spec: `seq_ne_allocates`, `seq_clone_allocates`(`from_mut`), `spec_vec_len`, `fmt_allocates`, `iter_next_cost`(`boxes`) 각 alloc 1.
- 7.4의 "반복 상한 없는 루프"(alloc 5, dealloc 10)와 `iter_next_*`, `seq_contains_*` 대부분은 이번 탈출 상한·공리 확대로 사라졌습니다. `slice_sort_unstable_*`, `hash_lookup_cost` 도 더 이상 원인으로 나오지 않습니다.

### 7.6 drop flag 값, match arm 조건, variant 사실, 클로저 인자(형식 2.5) (fork PR #10, 백엔드 b96cfbb)

- 형식 2.5(선택 필드만 추가, 스키마 §17.5): `Arm.taken` (first-match 조건; arm 1..n-1마다 새 불투명 atom `A_i`, arm i는 `¬A_1…¬A_{i-1} ∧ A_i`, 마지막 arm은 `¬A_1…¬A_{n-1}`; live arm들의 flag·variant 사실이 다를 때만 출력), `CallRec.arg_closures` (인자마다 클로저 id, 함수 항목은 `fn:<id>`).
- exporter: resolution inference가 만든 drop flag 지역 변수(`ResInfTemp`)의 값을 추적하고 `if`/`match` 뒤에 합칩니다(한쪽에서만 알려진 값은 새 불투명 atom, 발산하는 가지는 합치지 않음). 루프는 자기가 대입하는 flag를 무효화하고, 단락 평가 우변 안의 대입은 flag를 미상으로 만듭니다. match arm 패턴에서 variant 사실(`is_variant`, 2-variant datatype의 둘째 variant는 첫째의 `Not`)을 기록하고, 대입·가변 빌림이 있으면 그 지역 변수의 사실만 잊으며, 루프에서 모두 지웁니다. 클로저가 언급하는 지역 변수는 대상에서 뺍니다. 함수의 `requires !drop_may_deallocate::<T>()` 는 `drop_deallocations::<T>` 를 [0,0]으로 만듭니다(vstd의 기존 `axiom_drop_deallocations_no_dealloc` 사용).
- 백엔드: `cond_value` 의 3값 `And`/`Or` (모든 피연산자를 평가해 case split atom으로 등록), 불투명 부분이 없는 bool spec 적용의 펼침(`MAX_UNFOLD` 까지), `assume_requires` 가 펼친 형태와 `Not(Not(x))` 도 가정, `Match` 가 `taken` 으로 arm을 거름, 클로저·함수 항목 인자의 counter를 그 행 상한으로 극성에 맞춰 치환(`CallBound` 는 상한; 조건 안이나 상수가 아닌 곱 안은 치환하지 않음), `MAX_SPLIT` 6. 새 테스트 4개, 백엔드 테스트 30개 통과.
- fork 전체 스위트 6304 통과 / 0 실패 / 63 무시. Verus 통과분: alloc proved 430→438(unknown 34→26), dealloc 398→432(unknown 66→32), refuted 0. 7.5의 최대 원인이던 `drop_deallocations` 상한 비교 실패 34건 중 33건이 사라졌습니다.

남은 원인 전부(Verus 통과분, 판정 하나당 첫 원인으로 셈; alloc 26, dealloc 32):
- assign_drop 크기 미상: dealloc 5 (`overwrite_through_ref` 1, `f` 4).
- 상한 없는 trait 메서드(제네릭 호출): `Into::into` alloc 3·dealloc 3, `Clone::clone` dealloc 3, `Add::add` alloc 2·dealloc 1, `Ord::cmp` dealloc 2, `PartialEq::ne` dealloc 2, `From::from` dealloc 1.
- 비선형: `impl&%3::into` alloc 3·dealloc 2, `Range::contains` alloc 2, `outer` alloc 1·dealloc 1, `outer2` alloc 1·dealloc 1, `cmp::max` alloc 1, `Option::clone` alloc 1, `Option::insert` dealloc 1.
- 지역 함수 값 호출(`in_closure`): dealloc 2.
- `drop_deallocations` 상한 비교 실패: dealloc 1 (`drop_vec`; Vec 버퍼 상태와의 상관관계가 필요함, 검사기 범위 밖).
- 1건씩 남은 vstd spec: `seq_ne_allocates`(`ends`), `seq_clone_allocates`(`from_mut`), `spec_vec_len`(`h`), `fmt_allocates`(`fmt`), `iter_next_cost`(`boxes`) 각 alloc 1.
- 상한 비교 실패, 특정 spec 없음("other"): alloc 7 (`sizes`, `compose`, `push_spare` 2, `push_one`, `push_one_twice`, `p`), dealloc 7 (`generic`, `compose`, `push_spare` 2, `push_empty`, `push_empty_strict`, `push_generic`).
- 7.5에 있던 `spec_unwrap` (alloc 6, dealloc 9), `result`, `seq_prefix_drop_deallocations`, `Range::contains` 의 dealloc 1건은 더 이상 원인으로 나오지 않습니다.

### 7.7 operator marker 호출 상한, 이름으로 센 함수, `&mut` 진입값, 관계 공리(형식 2.6) (fork PR #11, 백엔드 98b5253)

- 형식 2.6(선택 필드만 추가, 스키마 §17.6): `RowVar.typ_args`(`fn:<id>` counter의 타입 인자), `MethodBound.fun = "param:<x>"`(함수 매개변수에 대한 forall 상한), `Exchange.lin_axioms`(requires 없는 broadcast 공리의 비교, trigger로 인스턴스화).
- exporter:
  - 호출한 trait 메서드가 현재 함수의 operator marker로 덮이면 `call_bounds` 에 상한 0. 이름으로 센 함수(`call_allocations(T::max, (a, b))`)를 `fn:` counter로 내고, callee bound가 그 함수를 세면 marker·공리 상한을 호출에 붙임.
  - 대입 drop 금액을 `drop_deallocations::<T>` 값 bound로(정확하면 상수). 인자 없는 정수 값 공리(`size_of::<()>() == 0`, 연쇄 등식, `#![trigger]` 안 ensures).
  - `match` 항을 opaque 조건의 `ite` 로, `#[trigger]` 는 투명. 임시 변수를 거쳐 초기화한 지역 클로저 인식.
  - `&mut` 매개변수의 진입 참조 대상을 requires·bound와 본문 첫 사용(`&mut *x`, `x` 이동·재대여, 루프·클로저 밖, 평가 순서상 첫 언급)에서 같은 `var x` 로. `&mut` 참조 자체는 opaque.
  - operator marker가 있으면 `seq_ne_allocates`/`seq_eq_allocates`(와 기존 수열 합)가 0. forall 상한은 `<=` 외에 `==`, `!g.allocates(ys)`, `!g.deallocates(ys)` 도.
- 백엔드:
  - `fn:` counter를 호출 bound, 함수의 method bound, 그 함수의 행 순으로 극성에 맞춰 묶음. `param:` forall 상한을 counter atom 범위에 반영.
  - 조건에 counter가 있는 `ite` 도 가지를 묶고, `Eq`/`Le`/`Lt` 를 상수 범위로 판정.
  - requires와 현재 경우의 비교를 선형 사실로 만들고, 공리 인스턴스(`len(view(v)) <= cap(v)`, `spec_vec_len(v) == len(view(v))`)와 함께 사실 하나 또는 둘의 합으로 비교 조건과 최종 상한·하한 비교를 판정.
  - 새 테스트 7개, 백엔드 테스트 37개 통과.
- fork 전체 스위트 6305 통과 / 0 실패 / 63 무시 (export 테스트 `cnt_export_entry_referents_and_axioms` 추가). corpus 580개.
- Verus 통과분: alloc proved 438→461 (unknown 26→3), dealloc 432→463 (unknown 32→1), refuted 0. Verus가 거부한 테스트에서 새 refuted 3건(`deallocates_only_overwrite_fails` 의 f1, f3, f4)은 모두 `// FAILS` 표시된 함수로, 맞는 판정입니다.

남은 원인 전부(Verus 통과분; alloc 3, dealloc 1):
- `boxes` alloc (`alloc_check_guide_examples`): `for i in 0..n` 루프. 반복마다 `push` 비용(`vec_reserve_cost`, 루프 안에서 `v` 가 바뀌어 opaque)과 `Box::new` 1, 그리고 `Range<usize>` 의 `iter_next_cost`(인자가 opaque인 적용, 값 bound 없음)가 남습니다. invariant `allocated() <= 1 + i`, `n <= spec_vec_capacity(&v)` 를 반복 비용과 엮으려면 루프 안 지역 상태 추적이 필요합니다.
- `P::fmt` alloc (`alloc_check_fmt_primitives`): `fmt_allocates(args)` 의 인자가 `format_args!` 가 만든 임시값이라 opaque이고, 그 적용에 값 bound가 없습니다.
- `clone_opt` alloc (`alloc_check_rc_allocator_arg_is_runtime`): `Option::<Rc<u8, Rc<Global, MyA>>>::clone` 의 bound가 `call_allocations(fn:core::clone::Clone::clone, ..)` 를 이름으로 세는데, 그 타입 인자(`Rc<..>`)에서 `Clone::clone` 을 구체 impl로 해석해야 합니다(trait impl 해석은 exporter에 아직 없음).
- `drop_vec` dealloc (`deallocates_drops`): `let mut v = Vec::new(); v.push(1);` 뒤 `v` 의 drop. `Vec::new` 의 ensures(용량 0)를 지역 변수 값으로 추적해 `push` 의 `vec_regrows` 가 거짓임을 보여야 하는데, 지역 변수(매개변수가 아닌)의 값 사실 추적은 아직 없습니다.

### 7.8 남은 네 개와 refutation gate(형식 2.7), 건전성 수정 (fork PR #12–#15, 백엔드 f0546ce)

- 형식 2.7(선택 필드만 추가, 스키마 §17.7): `FunctionRec.inputs_exist`/`returns`/`ensures`/`ret`, `CallRec.arg_apps`/`result`.
- 남은 네 개는 모두 proved가 됐습니다.
  - `boxes` alloc: 원인은 for 루프 invariant `allocated() <= 1 + i` 가 desugar의 `let`(peek) 아래에 있어 탈출 bound로 나가지 않던 것입니다(`iter_next_cost` 는 원인이 아니었음). 이제 peek 변수를 범위의 `end` 로 바꿔 냅니다. 조건은 start가 0 이하 상수, end 불변, desugar의 break 하나, return 없음입니다.
  - `P::fmt` alloc: Verus가 `Arguments::new` 에서 가정하는 `fmt_allocates` 값을 `CallRec.arg_apps` 로 내보냅니다(템플릿 해석은 Verus와 같은 함수). 백엔드는 callee bound를 호출자의 항으로 바꾼 뒤 이 값을 넣습니다.
  - `clone_opt` alloc: trait 메서드 impl의 FnDef 공리를 `call_bounds` 로 냅니다. 조건은 impl이 하나만 적용되고, 다른 impl은 어느 것도 맞을 수 없는 것입니다.
  - `drop_vec` dealloc: `let x = f(..);` 다음 언급이 `&mut x` 이면, 호출 결과를 새 opaque로 두어 대여 항과 같게 합니다(`CallRec.result`). 백엔드는 callee의 `ensures`(`Vec::new` 의 용량 0)를 호출 뒤 사실로 씁니다.
- refutation gate: 백엔드는 정상 반환하는 실행이 있을 때만 refuted를 냅니다. 조건은 `requires` 없음, `inputs_exist`, `terminates`, `returns`, 부르는 함수가 모두 반환함입니다. callee `ensures` 사실에 기댄 refutation은 사실 없이 다시 확인합니다.
- 적대적 리뷰 3·4회차에서 찾은 건전성 구멍(전달된 2.6 코드)을 먼저 고쳤습니다. 모두 회귀 테스트가 있습니다.
  - PR #12: 루프 탈출 사실.
  - PR #13: isolation 없는 루프 탈출, 공리 bound의 타입 인자, 외부 데이터형 drop, 문맥 없는 spec 정의.
  - PR #14 (c2fdb036a): `Drop::drop` 이 Rc를 clone할 수 있으면 rc_dup unknown, async 호출과 await.
  - PR #14 (786a8603d): 일부 실행에서만 일어나는 효과(`&&`, `||`, match guard, let-else, drop flag)를 조건 아래로 둠, marker 여러 개는 교집합, std가 사용자 코드를 부를 수 있는 drop·호출은 rc 개수를 unknown으로 둠.
  - 백엔드 3c5f4be: 증명되지 않은 callee 행에 기대는 행 강등, 외부 행은 신뢰하고 목록으로 보고.
  - 백엔드 81da4bb: trait 선언의 rc 행은 impl을 그 행에 대해 검사했을 때만 그 impl에 적용하고, 모든 impl이 검사됐을 때만 해석되지 않은 호출에 적용.
- 2.7 구현 리뷰(5회차, 4개 영역)에서는 기준을 만족하는 구멍이 없었습니다.
  - 부수 발견 하나를 고쳤습니다: impl 매칭에서 projection 안의 impl 타입 매개변수를 호출자의 같은 이름 매개변수로 보던 문제. 지금은 Verus가 거부하는 경우에만 드러나지만 회귀 테스트를 넣었습니다.
  - corpus 생성 중 찾은 문제도 고쳤습니다: 비정규 타입(`ManuallyDrop<P<T>>`)에서 drop 타입 순회가 메모리를 다 쓰던 것.
- fork 전체 스위트 6318 통과 / 0 실패 / 63 무시. corpus 580개.
- Verus 통과분: alloc proved 464/464, dealloc 464/464, refuted 0. Verus가 거부한 테스트의 refuted 2건(`deallocates_only_overwrite_fails` 의 f1, f3)은 `// FAILS` 함수입니다.

한계(전부):
- 신뢰 기반:
  - vstd의 신뢰 명세는 반환하는 실행을 기술한다고 봅니다. 크레이트 수준 신뢰 함수와 다른 크레이트의 함수는 `returns` 가 거짓입니다.
  - 외부 impl과 다른 크레이트 impl의 rc 행은 신뢰하고, 판정마다 목록으로 보고합니다.
- 종료와 자원:
  - 함수 본문의 `assume` 과, `assume(false)` 로 종료 검사를 통과하는 callee는 Verus 자체의 신뢰입니다.
  - `#[global_allocator]` 코드는 런타임으로 봅니다(allocator 코드는 세지 않는다는 기존 결정).
  - 스택이나 메모리 같은 자원 고갈은 모델 밖입니다(재귀 깊이 2^50 처럼 실제로는 반환하지 못하는 함수의 refuted).
  - `assume_termination` 함수는 refute하지 않습니다.
- 대상 범위:
  - Verus가 거부한 크레이트에도 export가 써집니다(판정은 그 크레이트에 대해 의미 없음).
- 판정이 unknown으로 남는 경우(정밀도 손실, 건전성 문제 아님):
  - `Arguments::new` 의 ensures가 입력만 언급하면 `P::fmt` 의 `returns` 는 거짓입니다.
  - `?` 를 거치면 `Option::from_residual` 때문에 refute하지 못합니다.
  - 이름으로 넘긴 generic 함수 항목은 쓰지 않습니다.
  - drop이 사용자 코드를 부를 수 있으면 rc_dup은 unknown입니다.
  - 증명되지 않은 행을 쓰는 호출자는 unknown입니다.
  - async 호출 비용은 상한만 있고, await는 unknown입니다.
  - match guard와 let-else 조건은 opaque입니다.
  - `let args = format_args!(..)` 처럼 지역 변수로 받은 `Arguments` 는 값을 모릅니다.
- 보수적으로 둔 규칙:
  - std drop 화이트리스트, 사용자 allocator 규칙, std 것이 아닌 타입 인자로 부른 vstd 신뢰 함수(`returns` 거짓)는 보수적입니다.
  - impl 매칭은 projection이 있으면 맞을 수 있다고 봅니다.
- opaque 항의 `free_vars` 에 묶인 이름이 들어갈 수 있습니다.
