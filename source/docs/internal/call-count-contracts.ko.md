# 호출 횟수 계약의 표면 문법 (설계)

상태: **설계만 있고 구현은 없다.** 2026-12-31, `fip-refactor` `339259970` 기준.
이 문서의 `uses`, `effect_counter`, `#[grade(..)]`, `f.grade()` 등은 아직 파싱되지 않으며, 예제는
컴파일해 본 것이 아니다.

지금 fork는 할당과 해제만 `allocates n` / `deallocates n`으로, 상한만 센다. 이 설계는 그것을 임의의
연산(난수 생성, `Rc` 복제, 시스템 콜, 오라클 질의 등)의 횟수에 대한 정확·하한·상한·범위 계약으로 넓힌다.

각 항목의 표시:

- **[확정]** 2026-12-02에 정한 것, 또는 2026-12-31에 maintainer가 요구한 것
- **[제안]** 요구를 만족시키려고 이 문서가 고른 구체적인 형태. 바꿔도 된다
- **[미정]** 구현 전에 정해야 하는 것. 10절에 모았다

## 1. 한눈에 보기

```rust
effect_counter rng: Nat;

fn sample_all<F: Fn(u64) -> u64>(
    n: u64,
    reseed: bool,
    #[grade(== n)] f: F,          // f를 정확히 n번 부른다
) -> Vec<u64>
    uses {
        alloc: <= 1,              // 상한
        rng: [n, 2 * n + 1],      // 범위: 하한과 상한이 모두 유한
        rng: >= n + 1 when reseed // 조건부 하한
        | n * f.uses()            // f 자신의 효과가 n번
    }
```

| 구성 요소 | 뜻 | 절 |
|---|---|---|
| `uses { .. }` | 함수가 내는 효과의 행(row) | 2 |
| `== n`, `>= n`, `<= n`, `[m, n]` | 모두 구간 `Int(G)`의 설탕 | 3 |
| `I when c` | 조건부 계약 | 4 |
| `#[grade(I)]` | exec 인자를 부르는 횟수(B-count) | 5 |
| `f.grade()`, `f.uses()`, .. | 정식형인 spec builtin | 6 |
| 크레딧, 영수증 | 의미론(tracked 토큰) | 8 |

## 2. 라벨과 효과 행 [확정]

```
effect_counter ℓ : G [lower: allowed | forbidden]
uses { ℓ₁: I₁, ℓ₂: I₂, .. | ρ }
```

- 라벨마다 grade 대수 `G`를 고른다. 1단계의 대수는 둘이다.

  | `G` | 순차 합성 `⊕` | `n`번 반복 | 하한 | 용도 |
  |---|---|---|---|---|
  | `Nat` | `+` | `n * g` | 허용 | alloc, dealloc, rng, RC, 호출 횟수 |
  | `MaxPlus` | `max` | `n == 0`이면 0, 아니면 `g` | **금지** | 스택 깊이 |

- 구간의 끝점은 상수가 아니라 spec 산술식이다. 행이 구조를, 식이 산술을 맡고, 식 사이의 부등식은
  SMT가 푼다. 식은 `allocates`처럼 함수 진입 시점의 값으로 읽는다.
- `ρ`는 행 변수로, 인자로 받은 함수의 알 수 없는 효과다. 계수를 붙일 수 있다(`n * f.uses()`).
  인자에 의존하는 족 `ρ(ā)`이며, fork의 `call_allocations(f, args)`를 모든 라벨로 넓힌 것이다.
- 행 변수는 덧셈형(`Nat`)과 최대형(`MaxPlus`)으로 나뉘고, 자기 종류의 라벨만 담는다.
- 구체화되지 않은 행 변수의 하한은 0으로 본다.
- spec/proof 함수는 효과를 낼 수 없다.

## 3. 계약의 종류: 모두 구간 하나로 [확정]

| 이름 | 표면 | 구간 | 예 |
|---|---|---|---|
| 정확 | `op: == n` | `[n, n]` | FIP의 재사용, `FnOnce`를 정확히 한 번 |
| 하한 | `op: >= n` | `[n, ∞]` | 누수 없음, flush 의무 |
| 상한 | `op: <= n` | `[0, n]` | 질의 예산, 지금의 `allocates n` |
| **범위** | `op: [m, n]` | `[m, n]`, `m <= n < ∞` | 재시도 1번 이상 5번 이하 |

범위는 하한과 상한이 모두 유한하지만 정확은 아닌 경우(`m < n`)를 적는 형태다. `m == n`이면 정확과,
`m == 0`이면 상한과 같은 계약이 된다. 별도의 검사 규칙은 필요 없다.

구간의 연산:

| 연산 | 정의 |
|---|---|
| 순차 | `[a, b] ; [c, d] = [a ⊕ c, b ⊕ d]` |
| 분기 | `[a, b] ⊔ [c, d] = [min(a, c), max(b, d)]` |
| 반복 | `[m, M]`번: `[m ⊙ a, M ⊙ b]` (`0 ⊙ ∞ = 0`) |
| 포함 | `[a, b] ⊑ [c, d]`는 `c <= a && b <= d` (오른쪽이 더 약한 계약) |

- 하한은 **정상 반환한 실행**에 대한 주장이다. 발산하거나 panic한 실행은 말하지 않는다. 종료 검사를
  받고 unwind하지 않는 함수에서만 "모든 실행에서 n번 이상"으로 읽을 수 있다.
- 종료 검사를 받지 않는 함수의 하한은 0으로 약화한다.
- `m > n`인 구간은 오류다. 끝점이 식이므로 `requires` 아래에서 `m <= n`을 진입 시점에 검사한다. [제안]

## 4. 조건부 상한과 하한

조건부 계약을 쓸 수 있게 하는 것은 [확정], 아래의 문법과 의미는 [제안]이다.

### 4.1 두 가지 형태

**(가) 끝점 안의 `if`.** 끝점이 spec 식이므로 새 문법 없이 된다. 조건이 거짓일 때의 값도 적는다.

```rust
uses { rng: <= if reseed { 2 * n } else { n } }
```

**(나) `when` 가드.** 조건이 참일 때만 계약을 건다. 거짓이면 **그 항목은 아무것도 주장하지 않는다.**

```rust
uses { rng: <= n when !reseed, rng: >= n + 1 when reseed }
```

`I = [a, b]`일 때 `ℓ: I when c`는 다음 구간이다.

```
lo = if c { a } else { 0 }
hi = if c { b } else { ∞ }
```

`== n`, `>= n`, `<= n`, `[m, n]` 어디에나 붙는다. `when`은 fork의 `no_unwind when c`에 이미 있는
키워드이고, 거짓일 때 아무 보장도 하지 않는 것도 같다.

### 4.2 `allocates_when`과 다르다

| 표기 | `c`가 거짓일 때의 상한 |
|---|---|
| 지금의 `allocates allocates_when(a, c)` | **0** (`if c { a } else { 0 }`) |
| `alloc: <= a when c` | **∞** (주장 없음) |

`allocates_when(a, c)`는 `alloc: <= if c { a } else { 0 }`로 옮겨야 한다. `when`으로 옮기면 계약이
약해진다. 하한에서는 "0 이상"이 곧 주장 없음이므로 두 형태가 같다.

### 4.3 같은 라벨을 여러 번 적기

같은 라벨의 항목들은 **모두 성립해야 하는 계약**이다(교집합).

```
lo = max(loᵢ),  hi = min(hiᵢ)
```

그래서 무조건 계약에 조건부 계약을 덧붙이거나, 경우를 나눠 적을 수 있다.

```rust
fn refill(d: &mut Drbg)
    uses {
        rng: <= 4,                        // 언제나
        rng: == 1 when old(d).fresh(),    // 경우별로 더 강하게
        rng: [2, 4] when !old(d).fresh(),
    }
```

- 교집합이 비면(`lo > hi`) 3절의 진입 시점 검사에서 오류가 난다. 조건이 겹치면서 서로 모순되는
  항목을 여기서 잡는다.
- 어느 조건에도 걸리지 않는 경우의 상한은 ∞다. 빠뜨린 경우가 조용히 0이 되지 않는다.
- `vstd::cnt`의 표시도 한 라벨에 여러 개면 교집합으로 읽으므로 규칙이 같다.

### 4.4 조건이 읽을 수 있는 값

조건 `c`는 끝점과 같이 진입 시점의 매개변수만 읽는다. 호출자는 실제 인자를 대입한 `c`로 구간을 얻는다.

"성공했으면 한 번 이상 보냈다"(`sys: >= 1 when r.is_ok()`)처럼 **반환값에 의존하는 조건**은 포함하지
않았다. `call_allocations(f, args)`에는 반환값이 없으므로 행 변수와 호출 비용 항의 모양까지
바뀐다. [미정]

## 5. 인자 grade: `#[grade(..)]` (B-count) [확정]

```rust
fn map<A, B, F: Fn(A) -> B>(l: List<A>, #[grade(== l.len())] f: F) -> List<B>
    uses { alloc: == 0, dealloc: == 0 | l.len() * f.uses() }
```

- 함수 값인 **exec 인자**에만 붙는다. spec/proof 인자는 암묵적으로 0이다.
- 세는 것은 참조가 아니라 **호출**이다. 다른 함수에 넘기면 그 함수의 grade만큼 센다. grade 없는
  매개변수로 넘기면 `[0, ∞]`이다.
- 안에서는 인자마다 국소 라벨 `ℓ_f`를 만들고, `f`를 부를 때마다 `ℓ_f: [1, 1]`을 낸다. 함수 끝에서
  grade와 비교하고 행에서 지운다. 그래서 효과 행의 규칙만으로 검사된다.
- `ℓ_f`는 `f`를 부른 횟수이고 `f.uses()`는 `f`가 낸 효과다. 둘은 따로 적는다.
- 구간 설탕과 `when`을 그대로 쓴다: `#[grade(<= 1 when cached)]`.
- `f`를 담은 클로저가 스코프 밖으로 나가면 남은 상한 크레딧을 함께 포장한다(존재 타입). 나간 뒤의
  하한은 0이다.

**B-metric은 자리만 예약한다.** 차분 프라이버시의 민감도(`sens: [0, 1]`)는 횟수가 아니라 거리의
비율이라 토큰으로 옮길 수 없고, 별도의 관계적 논리가 필요하다. `#[grade(이름: I)]` 꼴을 이 용도로
남겨 두고 1단계에서는 오류로 거부한다. [이름 있는 꼴을 쓰는 것은 제안]

## 6. 정식형은 spec builtin [확정]

grade와 행의 정식형은 spec builtin이고, 5절의 속성은 파싱 단계에서 정식형으로 풀리는 설탕이다.

| builtin | 뜻 |
|---|---|
| `f.grade()` | 이 함수가 `f`를 부르는 횟수 |
| `f.arg_grade(i)` | `f`가 자기 `i`번째 인자를 부르는 횟수(2차 grade) |
| `f.arg(i)` | `f`의 `i`번째 인자. 더 깊은 중첩용: `f.arg(0).arg_grade(1)` |
| `f.uses()` | `f`의 잠복 행 |

```rust
// 공격자 adv는 한 번 불리고, 받은 오라클을 q번 이하로 부른다
fn game<A>(#[grade(== 1)] adv: A, q: nat) -> bool
    where A: FnOnce(#[grade(<= q)] &dyn Fn(Msg) -> Tag) -> bool
    uses { | adv.uses() }
```

- 내보내기와 백엔드는 정식형 원자(`x.grade()`와 구간의 비교)만 읽는다. 논리합 같은 다른 술어는
  추론에 쓰지 않는다.
- 중첩이 깊으면 `graded_trait` 별칭으로 이름을 붙인다. 이것도 설탕이다.

## 7. trait의 행 [확정]

선언과 impl이 모두 행을 가질 수 있고, **impl의 행 ⊑ 선언의 행**이어야 한다.

```rust
trait Source { fn next(&mut self) -> u64 uses { rng: [1, 4] }; }
impl Source for S { fn next(&mut self) -> u64 uses { rng: == 2 } { .. } }   // [2, 2] ⊑ [1, 4]
```

- 상한은 `impl.hi <= decl.hi`, 하한은 `decl.lo <= impl.lo`다. 하한은 방향이 반대다.
- 조건부 항목은 4절의 규칙으로 구간 하나로 만든 뒤 비교한다.
- fork는 상한을 이미 이렇게 검사한다(`vir/src/ast_to_sst_func.rs`의 `alloc_entry_check`). 본문이 한 번도
  반환하지 않아도 두 공리가 모순되지 않도록 진입 시점에 검사하며, 하한도 같아야 한다.
- 구체 impl을 모르는 호출은 선언의 행을 쓴다.

## 8. 의미론: 크레딧과 영수증 [확정]

행의 뜻은 Verus의 tracked 자원으로 정한다. 새 효과 체계의 건전성을 따로 증명하지 않기 위해서다.

| 계약 | 토큰 | 함수의 모양 |
|---|---|---|
| 상한 `hi` | 연산마다 **크레딧**을 하나 소비 | `hi`개를 받는다. ∞이면 받지 않는다 |
| 하한 `lo` | 연산마다 **영수증**을 하나 생성 | `lo`개 이상을 돌려준다 |
| `MaxPlus` 상한 | 빌림 토큰 `&Bound` | 소비하지 않고 빌린다 |

영수증은 연산만 만들 수 있고, 버리면 자기 사후조건이 실패한다. 그래서 버릴 수 있는(affine) tracked
값으로도 하한이 성립한다.

```rust
fn f(x: X) uses { rng: [m, n] when c }
// 뜻
fn f(x: X, Tracked(cr): Tracked<Credit>) -> (rc: Tracked<Receipt>)
    requires c ==> cr.count(rng) >= n     // c가 거짓이면 상한 없는 크레딧을 쓴다
    ensures  c ==> rc@.count(rng) >= m
```

- 토큰은 `tokenized_state_machine!`의 `count` 전략으로 만들 수 있다. 더하고 나눌 수 있는 `nat`
  토큰이다(`source/docs/state_machines/src/strategy-count.md`).
- 전역 라벨의 구현에 토큰이 꼭 필요하지는 않다. fork의 ghost 카운터가 상한에 대해 같은 일을 한다.
  토큰은 스코프를 나가는 클로저와 2단계의 동시성(atomic invariant 안의 토큰)에 필요하다.

## 9. 이미 있는 것과의 관계

| 있는 것 | 이 설계에서 |
|---|---|
| `allocates a` | `uses { alloc: <= a }` |
| `deallocates d` | `uses { dealloc: <= d }` |
| `allocates_when(a, c)` | `alloc: <= if c { a } else { 0 }` (4.2절) |
| `#[verifier::fip]` | `dealloc: == 0`. fip의 다른 검사는 그대로 둔다 |
| `call_allocations(f, args)` | `f.uses()`의 `alloc` 성분을 `args`에 적용한 것의 상한 |
| `allocated()`, `deallocated()` | 라벨별 카운터(루프 불변식용)로 일반화 |
| `T: Tr with { fn m(..) allocates e; }` | 같은 자리에 `uses`를 쓴다 |
| `vstd::cnt::counts(label, lo, hi)` | `label: [lo, hi]` |
| `counts_at_most`, `counts_at_least` | `<= hi`, `>= lo` |
| `-V emit-cnt`의 `row.closed` | 라벨마다 `{lo, hi}`. 하한 자리가 이미 있다 |
| `-V emit-cnt`의 `params[].grade` | 자리만 있고 언제나 `null`이다. `f.grade()`로 채운다 |

- `1단계_형식규칙_초안.md` 4.3절은 `allocates a`를 `alloc: == a`로 적었지만, fork의 `allocates a`는
  상한이므로 `<= a`가 맞다.
- **`vstd::cnt`는 Verus가 검증하지 않는다.** 표시는 모두 `true`이고 외부의 `verus-cnt`가 검사한다. `uses`는
  Verus가 검증하는 절이므로, 검증하지 못하는 라벨을 `uses`에 적으면 조용히 받지 말고 거부해야 한다.
- 내보내기 형식은 지금 2.7이다. 2.x에서는 선택 필드만 더할 수 있다. `hi`가 조건부로 ∞인 구간은
  지금의 `Interval`로 적을 수 없으므로, 조건부 항목 목록을 선택 필드로 더한다. 기존 필드에는 약화한
  구간을 넣어, 새 필드를 모르는 소비자도 틀린 결론을 내지 않게 한다. [제안]

## 10. 구현 전에 볼 것

### 10.1 건전성에 걸리는 것

문서를 쓰면서 코드와 대조해 찾은 것이다. 셋 다 그대로 구현하면 거짓 계약이 검증된다.

1. **지금의 카운터에 `count >= lo`만 더하면 안 된다.** 카운터는 실제 횟수가 아니라 피호출자의
   **상한**을 더한다(`vir/src/ast_to_sst.rs`의 `alloc_count_after_call`).

   ```rust
   fn g() allocates 1 { }                      // 실제로는 0번
   fn f() uses { alloc: >= 1 } { g(); }        // 카운터는 1이므로 거짓인데 통과한다
   ```

   `V1_VIR_교환형식_스키마.md` 0절의 "`count >= lo` 검사 하나를 추가하면 된다"는 틀렸다. 두 길이 있다.
   - 피호출자의 `lo`를 더하는 **하한 카운터를 따로 둔다**. 기존 상한 증명이 바뀌지 않는다. [제안]
   - 카운터 하나에 `lo <= k <= hi`인 임의의 `k`를 더한다. 불변식은 하나로 되지만, 카운터가 상한과
     같다는 불변식을 쓴 기존 증명이 깨진다.

   암묵적 drop의 하한도 따로 정해야 한다. `String`(많아야 1)이나 `Rc`(마지막 참조일 때만
   해제)의 하한은 0이다.
2. **`call_allocations(f, args)`를 하한에 쓰면 안 된다.** 이 항은 `f`의 상한과 같다고 공리화되어 있다.
   하한용 항을 따로 두고, impl의 공리는 `lo_call == impl.lo`, 선언의 공리는 `lo_call >= decl.lo`로 한다.
3. **`f.grade()`를 보통의 `requires`로 내리면 안 된다.** 초안 12.2절은 `requires adv.grade() == [1, 1]`로
   적었지만, `f.grade()`는 이 함수가 **지켜야 하는** 횟수다. `requires`로 내리면 본문이 그것을 가정해
   버리고 아무도 검사하지 않는다. `requires` 자리에 적게 하더라도 떼어 내서 본문에 대해 검사해야 한다.
   `f.arg_grade(i)`와 `f.uses()`에 대한 조건은 넘겨받는 값의 성질이므로 진짜 `requires`가 맞다.

### 10.2 정해야 하는 것 [미정]

| 문제 | 추천 |
|---|---|
| `uses`에 적지 않은 라벨의 뜻. 초안은 0, fork와 내보내기 형식은 `[0, ∞]` | `[0, ∞]`. 라벨을 새로 만들어도 기존 계약의 뜻이 바뀌지 않는다 |
| `n \| f.uses()`에서 Rust 식 파서가 `\|`를 비트 OR로 읽는다 | 끝점과 조건은 `\|`보다 강하게 묶이는 식까지만 읽고, 비트 OR에는 괄호를 요구한다 |
| `⊑`는 Rust 토큰이 아니고, `[0, q]`는 배열 식이며 ∞를 담지 못한다 | 정식형용 spec 타입(`lo: nat, hi: Option<nat>`)과 `within` 같은 메서드 |
| `uses`를 예약어로 만들면 같은 이름의 변수와 `f.uses()`에 영향을 준다 | 절 자리에서만 키워드로 읽는다 |
| `allocates`와 `uses { alloc: .. }`를 함께 적은 경우 | 오류. 한쪽만 쓰게 한다 |
| 반환값에 의존하는 조건(4.4절) | 1단계에서 뺀다 |
| 속성의 모양. 초안에 `#[grade(f: == 1)]`과 `#[grade(== 1)]`이 섞여 있다 | 뒤의 것. 이름 있는 꼴은 B-metric용으로 남긴다 |

### 10.3 1단계에서 뺀 것 [확정]

- 반복마다 다른 효과의 합 `Σᵢ ρ(i)`. 균일한 상한을 먼저 만들어야 한다.
- 기호끼리의 곱의 자동 증명. 사용자가 보조 lemma를 준다(`nonlinear_arith`).
- 동시성, 시간 창, 리셋이 있는 횟수. 리셋은 ghost 상태로 다룬다.

### 10.4 손대게 될 곳

| 무엇 | 어디 |
|---|---|
| 절과 속성의 파싱 | `dependencies/syn/src/verus.rs`, `dependencies/syn/src/token.rs` |
| 설탕 풀기, `f.NAME(..)` | `source/builtin_macros/src/syntax.rs`(`handle_call_bound_methods`) |
| builtin | `source/builtin/src/lib.rs` |
| 카운터와 검사 | `source/vir/src/ast_to_sst.rs`, `source/vir/src/ast_to_sst_func.rs` |
| 클로저와 함수 값의 공리 | `source/vir/src/ast_simplify.rs`, `source/vir/src/prelude.rs` |
| 내보내기 | `source/vir/src/cnt_export.rs` |
| 다른 저장소 | verusfmt(`fip` 브랜치), verus-analyzer, `verus-cnt-backend` |

라벨을 새로 만들 때는 그 연산이 VIR에서 보이는지 먼저 확인한다. 예를 들어 Verus는 `Rc::clone`을 항등식으로
바꾸므로 VIR에 남지 않아서, `-V emit-cnt`는 clone 옆에 표시(`vstd::cnt::clone_event`)를 넣는다.

먼저 넣을 회귀 시험은 10.1절의 세 가지, 4.2절의 차이(`when`이 거짓일 때 상한이 0이 아님), 4.3절의 모순되는
항목, 7절의 하한 방향이다.

## 11. 근거 문서

[`call-count-contracts/`](call-count-contracts/README.md)에 사본이 있다. 그 README에 읽는 순서와, 그대로 따르면 안 되는
곳을 적었다.

- [`호출횟수_추적_사례_조사.md`](call-count-contracts/호출횟수_추적_사례_조사.md) 7절: 방안 비교와 확정
- [`1단계_형식규칙_초안.md`](call-count-contracts/1단계_형식규칙_초안.md): 판정 규칙, 토큰 번역, 건전성 정리의 진술(아직 증명하지 않음)
- [`V1_VIR_교환형식_스키마.md`](call-count-contracts/V1_VIR_교환형식_스키마.md): `-V emit-cnt`의 형식
- [`비평_8절_VIR_백엔드.md`](call-count-contracts/비평_8절_VIR_백엔드.md): 위 문서들이 인용하는 "비평 문서" 8절

조건부 계약(4절)과 10.1절은 이 문서에서 처음 적은 것이라 위 문서들에는 없다.
