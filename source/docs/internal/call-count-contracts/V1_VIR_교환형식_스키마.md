# V1: VIR 교환 형식 스키마 초안 (`verus-cnt-exchange` 1.0)

> 기준: `newsniper-org/verus` 브랜치 `fip-refactor` @ `3ce6eb7e7` (읽기만 했고 저장소는 바꾸지 않음).
> 상위 문서: `1단계_형식규칙_초안.md`(λ^cnt), `호출횟수_추적_사례_조사.md` 7절.
> 목적: Verus fork가 내보내고 **특화 백엔드**(TCB 밖, 추론 전용)가 읽는 고정 형식. 백엔드 결과는 다시 Verus 주석으로 돌아가 Verus가 검사합니다.

---

## 0. fork 현황에서 확인한 것 (스키마 설계의 전제)

fork는 이미 λ^cnt의 상당 부분을 **SMT 쪽에서** 구현하고 있습니다. 스키마는 이것을 그대로 옮기는 데서 출발합니다.

| fork의 VIR 요소 | 위치 | λ^cnt 대응 |
|---|---|---|
| `FunctionX.allocates: Option<Expr>` | `ast.rs` ~2005 | `alloc` 라벨 상한 (`None` = ∞) |
| `FunctionX.allocates_cond: Option<Expr>` | ~2009 | "할당할 수 있는가" bool (`allocates_when(a, c)` 의 `c`) |
| `FunctionX.deallocations: Option<Expr>` | | `dealloc` 라벨 상한 |
| `FunctionX.deallocates: Option<Expr>` | ~2018 | "해제할 수 있는가" bool |
| `FunctionAttrsX.fip` | ~1808 | `dealloc : [0,0]` |
| `FunctionAttrsX.fip_strict` | ~1811 | 상수 스택(MIR 단계에서 검사) → `stack` 라벨 플래그 |
| `allocator_runtime`, `encapsulates_alloc` | ~1816, 1821 | 연산의 원천(op_ℓ) 또는 "본문 미검사 + 고정 비용" |
| `BuiltinSpecFun::{ClosureAlloc, ClosureAllocates, ClosureDealloc, ClosureDeallocations}` | ~1073 | `call_allocations(f, args)` 등 = **행 변수 적용** (함수형 인자의 잠복 효과) |
| `BuiltinSpecFun::{Allocated, Deallocated}` | ~1069 | 누적 카운터 `allocated()`, `deallocated()` |
| `ExprX::ChargeDeallocations(Expr)` | ~1456 | 암묵적 drop의 해제 비용(resolution inference가 삽입) |
| `NonSpecClosure { allocates, deallocations, fip, .. }` | ~1286 | 클로저의 잠복 행 |
| `ast_to_sst_func.rs` ~1068: ghost 카운터 + 반환 시 `count <= bound` | | **C 의미론의 상한 부분이 이미 ghost 카운터로 구현되어 있음** |

**중요한 관찰.** 상한 검사는 fork에 이미 있습니다. 함수마다 ghost 카운터를 두고 정상 반환 시 `count ≤ bound` 를 검사하는데, 이것은 크레딧 토큰 번역과 같은 의미입니다. 그래서 λ^cnt의 **하한은 같은 지점에 `count ≥ lo` 검사 하나를 추가하는 것**으로 구현할 수 있습니다. 영수증 토큰은 국소 라벨, 포장(∃), 2단계 동시성에서만 필요합니다. 1단계 구현에서 토큰 번역을 처음부터 만들 필요가 없다는 뜻입니다.

---

## 1. 내보내는 지점

- **시점**: resolution inference가 `ChargeDeallocations` 를 삽입한 뒤, 모드 검사가 끝나고 SST로 내려가기 전의 VIR(크레이트 단위).
- **조건**: `-V alloc-check` 가 켜진 실행에서만 생성합니다. 새 플래그 `-V emit-cnt=<path>` 를 제안합니다(이름은 가안).
- **원칙**: 내보내기는 검증 결과에 영향을 주지 않는 읽기 전용 패스입니다.
- **모드 소거**: spec/proof 코드는 내보내지 않습니다. ghost 블록은 본문 트리에서 빠집니다(λ^cnt의 "ghost는 grade 0").

---

## 2. 최상위 구조

JSON을 기준으로 정의합니다(직렬화는 serde). 필드 순서는 의미가 없고, 배열 순서는 의미가 있습니다.

```jsonc
{
  "format": "verus-cnt-exchange",
  "version": "1.0",
  "producer": { "verus_commit": "3ce6eb7e7", "rustc": "1.100.0", "flags": ["alloc-check"] },
  "crate": "my_crate",
  "labels":    [ /* §3 */ ],
  "functions": [ /* §4 */ ],
  "closures":  [ /* §7 */ ],
  "drop_types":[ /* §8 */ ]
}
```

**버전 규칙**: minor를 올리면 필드만 추가되고, 읽는 쪽은 모르는 필드를 무시합니다. 의미가 바뀌면 major를 올립니다. `.vir` 형식이 바뀌어도 이 형식은 바뀌지 않아야 합니다(비평 문서 8.3절 1번).

---

## 3. 라벨 선언

```jsonc
{ "name": "alloc",   "algebra": "Nat",     "kind": "additive", "lower": "allowed",   "scope": "global" }
{ "name": "dealloc", "algebra": "Nat",     "kind": "additive", "lower": "allowed",   "scope": "global" }
{ "name": "stack",   "algebra": "MaxPlus", "kind": "max",      "lower": "forbidden", "scope": "global",
  "v1_note": "fip_strict 플래그만 전달, 값은 없음 (MIR에서 검사)" }
```

- `kind` 는 행 변수 분리(초안 11.2절)와 직결됩니다. `additive` 라벨의 행 변수와 `max` 라벨의 행 변수는 섞이지 않습니다.
- `scope: "local"` 은 B-count 국소 라벨용으로 예약합니다. v1에서는 생성하지 않습니다(§6).
- 라벨 목록이 열려 있으므로 `rng`, `rc` 같은 두 번째 카운터를 추가해도 형식이 바뀌지 않습니다.

---

## 4. 함수 레코드

```jsonc
{
  "id": "my_crate::list::map",              // VIR Fun 경로의 정규 문자열
  "kind": "static" | "trait_method_decl" | "trait_method_impl" | "foreign",
  "trait_method": "my_crate::Tr::m" | null,  // impl이면 대응 선언의 id (선언도 별도 레코드로 내보냄)
  "mode": "exec",                            // exec만 내보냄
  "attrs": {
    "fip": false, "fip_strict": false,
    "allocator_runtime": false, "encapsulates_alloc": false,
    "alloc_checked_crate": true, "alloc_unmodeled_bounds": false, "trusted_only": false,
    "external_body": false
  },
  "params": [ /* §4.1 */ ],
  "row": { /* §5 */ },
  "may": { "alloc": TERM | null, "dealloc": TERM | null },   // allocates_cond / deallocates
  "terminates": true,          // decreases 있음, 또는 exec_allows_no_decreases_clause 아님
  "unwind": { "kind": "may" | "no_unwind" | "no_unwind_when", "cond": TERM | null },
  "body": BODY | null          // §6, external_body·trusted·allocator_runtime 이면 null
}
```

### 4.1 매개변수

```jsonc
{ "name": "f", "index": 1, "mode": "exec",
  "typ": "impl Fn(A) -> B",        // 사람이 읽는 문자열, 의미 판단에 쓰지 않음
  "callable": true,                // FnDef/클로저/Fn 트레이트 바운드
  "grade": INTERVAL | null }       // B-count: 이 인자를 몇 번 호출하는가 (§4.2)
```

ghost(spec/proof) 매개변수도 목록에는 넣습니다. 구간식(TERM)에서 이름으로 참조되기 때문입니다. `grade` 는 항상 `null` 입니다.

### 4.2 `grade` 의 출처

확정된 정규형은 spec 내장 함수(`f.grade()`, `f.arg_grade(i)`, `f.arg(i)`, `f.uses()`)입니다(초안 12절). fork에는 아직 이 내장 함수가 없으므로, v1의 채움 규칙은 다음과 같습니다.

| fork 상태 | `grade` 값 |
|---|---|
| 현재 (내장 함수 없음) | `null`. 백엔드는 호출 횟수를 추론 대상으로 둠 |
| 내장 함수 구현 후 | `requires` 중 정규형 원자 `f.grade() == I`, `f.grade() ⊑ I` 만 추출. 정규형이 아닌 술어는 무시(검사는 Verus가 함) |

---

## 5. 행(row)

```jsonc
"row": {
  "closed": {
    "alloc":   { "lo": TERM, "hi": TERM | "inf" },
    "dealloc": { "lo": TERM, "hi": TERM | "inf" },
    "stack":   { "lo": 0,    "hi": "const" | "inf" }     // v1: fip_strict → "const"
  },
  "open_additive": [ { "var": ROWVAR, "coeff": { "lo": TERM, "hi": TERM | "inf" } } ],
  "open_max":      [ { "var": ROWVAR, "coeff_nonzero": true } ],
  "residual": TERM | null      // 선형 분해가 안 된 상한식 원본 (아래 규칙 3)
}
```

**현재 VIR에서 채우는 규칙**

1. `alloc.hi` 는 `allocates` 식입니다(없으면 `"inf"`). `allocates_when(a, c)` 는 `ite(c, a, 0)` 입니다. `dealloc.hi` 는 `deallocations` 이고, `fip` 이면 `0` 입니다.
2. `lo` 는 v1에서 항상 `0` 입니다. 하한 문법(`>= n`, `== n`)이 fork에 들어오면 채웁니다.
3. 상한식이 `c₀ + Σ cᵢ · call_allocations(fᵢ, argsᵢ)` 꼴(`cᵢ` 는 상수이거나 기호가 하나인 식)이면, 각 항을 `open_additive` 의 원소로 분해합니다(`var = rowvar(fᵢ, argsᵢ)`, `coeff = [0, cᵢ]`). 분해되지 않으면 `closed.alloc.hi` 에 식 전체를 넣고 `residual` 에도 원본을 남깁니다. 백엔드는 `residual` 이 있으면 그 함수를 "검사 전용"(추론에 쓰지 않음)으로 취급합니다.
4. `deallocations` 의 `call_deallocations(f, args)` 도 같은 방식으로 분해합니다.

### 5.1 행 변수 `ROWVAR`

```jsonc
{ "param": "f", "args": [TERM, ...] }      // call_allocations(f, args) 의 f와 args
```

λ^cnt의 `α_f` 는 인자에 의존하지 않지만, fork의 `call_allocations(f, args)` 는 호출 인자에 따라 비용이 달라질 수 있습니다. 그래서 행 변수를 **인자에 적용된 형태**로 둡니다. 백엔드는 같은 `param` 에 인자만 다른 적용을 같은 족(family)의 다른 원소로 다룹니다. 이것은 λ^cnt보다 일반적이므로 초안에 반영할 차이로 남깁니다(§10).

---

## 6. 본문 트리 `BODY`

백엔드가 may/must 분석(CFG 위 최장·최단 경로)과 재사용 짝짓기를 할 수 있을 만큼만 남긴 구조입니다. 값 계산과 spec은 모두 버립니다.

```jsonc
BODY ::=
  { "seq":  [BODY, ...] }
| { "if":   { "cond": TERM | "opaque", "then": BODY, "else": BODY | null } }
| { "match":{ "arms": [ { "guard": TERM | "opaque", "body": BODY } ] } }
| { "loop": { "source": "for" | "while" | "loop",
              "decreases": true, "iters": INTERVAL | null,
              "inv_mentions_counter": true,        // 불변식에 allocated()/deallocated() 가 있는가
              "body": BODY } }
| { "call": CALL }
| { "charge": { "label": "dealloc", "amount": TERM,
                "origin": "implicit_drop" | "assign_drop" | "temp_drop" } }   // ChargeDeallocations
| { "closure": "closure-id" }               // 클로저 생성(효과 없음), §7 참조
| { "return": null }
| { "break": "label" | null } | { "continue": "label" | null }
| { "skip": null }                          // 효과 없는 나머지 전부
```

```jsonc
CALL ::= {
  "callee": { "fun": "path" } | { "param": "f" } | { "local": "g" } | { "trait": "path", "self_ty": "…" },
  "args": [ ARG, ... ],
  "site": { "file": "src/lib.rs", "line": 12, "col": 9 },
  "is_alloc_source": false        // 호출 대상이 allocator_runtime/encapsulates 이면 true
}
ARG ::= { "term": TERM } | { "graded": "f" } | { "opaque": null }
```

- `{ "graded": "f" }` 는 호출 가능한 매개변수·지역 변수를 그대로 넘기는 경우입니다. 초안 [T-Pass] 규칙의 입력입니다.
- `iters` 는 v1에서 `for` 의 범위가 TERM으로 표현될 때만 채우고, 나머지는 `null` 입니다(백엔드는 상한을 ∞, 하한을 0으로 봄).
- 연산의 원천은 별도 노드로 두지 않습니다. `is_alloc_source` 호출과 `charge` 가 `op_ℓ` 에 해당합니다.

---

## 7. 클로저 레코드

```jsonc
{
  "id": "my_crate::f@src/lib.rs:12:9",     // fork의 기존 키 (fn path, closure span) 와 같은 정보
  "params": [ ... ],                         // §4.1과 같음
  "captures": [ { "name": "g", "by": "ref" | "mut" | "move", "callable": true } ],
  "row": { ... },                            // NonSpecClosure.allocates / deallocations / fip
  "drop_no_dealloc": true,                   // rustc needs_drop 결과
  "copy": false,
  "body": BODY
}
```

`captures` 의 `callable: true` 항목은 국소 라벨 탈출(초안 11.1절, 존재 포장)의 판단 근거입니다. v1에서는 포장 노드를 만들지 않고, 백엔드가 "탈출 가능" 여부만 판단할 수 있게 합니다.

---

## 8. drop 정보

```jsonc
{ "datatype": "my_crate::Tree", "drop_glue": ["Box<Tree>", "T"], "drop_deallocations": TERM | null }
```

`DatatypeX.drop_glue` 와 vstd의 타입별 공리에서 옵니다. 암묵적 drop이 이미 `charge` 노드로 본문에 들어가 있으므로, 이 표는 재사용 짝짓기(해제되는 셀의 모양)를 계산할 때만 씁니다.

---

## 9. 구간식 `TERM`

백엔드가 직접 다루는 선형 단편과, 그 밖의 것을 담는 불투명 노드로 나눕니다.

```jsonc
TERM ::=
  { "int": "3" }                                    // 임의 정밀도, 문자열
| { "var": "n" }                                    // 매개변수(진입 시점 값)
| { "add": [TERM, ...] } | { "sub": [TERM, TERM] }
| { "mul": [TERM, TERM] }                           // 한쪽이 상수가 아니면 비선형 표시만 하고 그대로 둠
| { "ite": [BTERM, TERM, TERM] }
| { "len": TERM }                                   // Seq/Vec view 길이 (가장 흔한 크기)
| { "call_allocations":   { "param": "f", "args": [TERM] } }
| { "call_deallocations": { "param": "f", "args": [TERM] } }
| { "app": { "fun": "path", "args": [TERM] } }      // 기타 spec 함수: 미해석 함수로 취급
| { "opaque": { "id": 17, "free_vars": ["x", "y"], "site": { "file": "src/lib.rs", "line": 30, "col": 5 } } }

BTERM ::= { "bool": true } | { "not": BTERM } | { "and": [..] } | { "or": [..] }
        | { "le": [TERM, TERM] } | { "lt": [..] } | { "eq": [..] }
        | { "call_allocates": {..} } | { "call_deallocates": {..} } | { "opaque": {..} }
```

- 본문(`body`) 안의 항에서 `var` 는 본문 내내 진입 시점 값을 유지하는 매개변수(`mut` 도 `&mut` 도 아닌 것)만 가리킵니다. 그 밖의 변수(지역 변수, `mut`·`&mut` 매개변수, 매개변수를 가리는 지역 변수)를 읽는 항은 `opaque` 로 냅니다(2026-12-03, `old(x)` 는 진입 시점 값이라 `var`). 그래서 본문의 두 곳에 나온 같은 항은 같은 값이고, 백엔드는 조건을 경우로 나눌 때 이것에 기댑니다. 루프 안의 `opaque` 는 반복마다 다시 계산되므로 예외입니다.

- `opaque` 는 VIR 식을 내보내지 않고, 그 식이 의존하는 변수와 소스 위치만 남깁니다(사람이 읽을 텍스트는 넣지 않음. 디버깅은 `site` 로 소스를 찾아 봄). 백엔드는 이를 미해석 상수(자유 변수에 대한 함수)로 취급합니다. 백엔드는 TCB 밖에 있으므로 이 손실은 건전성 문제가 아닙니다.
- `app` 과 `opaque` 의 구분 기준: 인자가 모두 TERM으로 표현되면 `app`, 아니면 `opaque` 입니다.

---

## 10. λ^cnt 초안과의 대응과 차이

| λ^cnt | 교환 형식 | 비고 |
|---|---|---|
| 라벨·대수·종류 | `labels[]` | 동일 |
| 구간 `[a,b]` | `{lo, hi}` | `hi: "inf"` |
| 닫힌 행 | `row.closed` | |
| 덧셈형 행 변수와 계수 | `row.open_additive` | **차이**: 행 변수가 인자에 적용된 형태(§5.1). 초안 2절에 "인자 지표 행 변수 족"을 추가해야 함 |
| 최대형 행 변수 | `row.open_max` | v1에서는 사실상 비어 있음(스택은 플래그) |
| B-count grade | `params[].grade` | 정규형 내장 함수가 들어오기 전에는 `null` |
| [T-Pass] | `ARG.graded` | |
| 국소 라벨, 포장(∃) | `labels[].scope = "local"`, `captures` | v1은 예약만 |
| 하한 | `lo` | v1은 0. 구현은 기존 ghost 카운터에 `≥` 검사 추가(§0) |
| `terminates`, `unwind` | 함수 레코드 | 하한을 "모든 종료 실행"으로 읽을 수 있는지 판단(초안 12.1) |

---

## 11. V1 완료 기준(제안)

1. **왕복**: fork의 `examples/` 와 `rust_verify_test` 중 `-V alloc-check` 를 쓰는 입력 전체에서 내보내기 → 읽기 → 다시 내보내기가 바이트 단위로 같음.
2. **안정성**: 같은 입력을 두 번 내보낸 결과가 같음(맵 순서와 id의 결정성).
3. **검사 일치(약한 기준)**: 백엔드의 검사 모드가 `residual` 없는 함수에서 상한을 다시 계산하고, Verus가 통과시킨 함수에서 모순을 내지 않음. 불일치는 백엔드 버그로 보고 Verus 쪽 결과를 기준으로 삼음.

---

## 12. 구현 계획 (fork 쪽, 제안)

- `source/vir/src/cnt_export.rs`: 위 구조의 serde 타입과 VIR → 교환 형식 변환. VIR 순회는 기존 `ast_visitor` 를 재사용합니다.
- `rust_verify` 에 `-V emit-cnt=<path>` 플래그를 둡니다. 검증 경로에는 영향을 주지 않습니다.
- `rust_verify_test/tests/cnt_export.rs`: 작은 예제들에 대한 스냅샷 시험과 왕복 시험.
- 저장소 규칙(`CLAUDE.md`)을 따릅니다: `fip-refactor` 에서 작업 브랜치를 따고, 전체 시험 묶음(`tools/cloud/test-chunks.sh`)을 통과시키고, 커밋 trailer는 `Assisted-by` 를 씁니다.

## 13. 열린 질문

1. 행 변수의 인자 의존(§5.1)을 λ^cnt에 정식으로 넣을지, 아니면 교환 형식에서 "인자를 무시한 상한"으로 근사할지.
2. 트레이트 메서드: 선언의 상한과 impl의 상한을 둘 다 내보낼지, impl만 내보내고 `trait_method` 로 연결할지(현재 초안은 후자).
3. `opaque` 의 `text` 를 넣을지. 디버깅에는 유용하지만 형식의 안정성(같은 입력에서 같은 출력)을 해칠 수 있습니다. pretty-printer가 바뀌면 출력도 바뀌기 때문입니다.


---

## 14. 결정 반영 (2026-12-02)

1. **행 변수 = 인자 지표 족.** §5.1의 `{param, args}` 형태를 정식으로 채택합니다. λ^cnt 쪽 반영은 `1단계_형식규칙_초안.md` 13절.
2. **트레이트 메서드는 선언과 impl을 모두 내보냅니다.** 선언 레코드(`kind: "trait_method_decl"`)는 트레이트가 정한 행(상한)을 갖고 `body: null` 입니다. impl 레코드는 `trait_method` 로 선언 id를 가리키고 자기 행과 본문을 갖습니다. 백엔드는 "impl 행 ⊑ 선언 행"을 검사·추론 제약으로 씁니다(fork의 `call_allocates <= trait bound` FnDef 공리와 같은 관계). 선언에 상한이 없으면 선언 행은 `hi: "inf"` 입니다.
3. **`opaque` 에 텍스트를 넣지 않습니다.** 대신 `site`(파일·줄·열)를 둡니다. 출력이 pretty-printer 변경에 흔들리지 않고, 사람이 볼 때는 위치로 소스를 찾으면 됩니다. 13절 열린 질문 1–3은 모두 닫힘.

---

## 15. fork 구현과의 차이 (2026-12-02, 브랜치 `claude/project-thread-stpzgu`)

구현: `source/vir/src/cnt_export.rs` (serde 타입 = 이 형식의 정의), `-V emit-cnt=<path>` (`-V alloc-check` 필요), 시험 `source/rust_verify_test/tests/cnt_export.rs`. 구현하면서 위 초안과 달라진 점:

| 초안 | 구현 | 이유 |
|---|---|---|
| `hi: "inf"` | `hi: null` | serde에서 단순 |
| TERM / BTERM 분리 | 하나의 `Term` (bool 연산 포함). `ge`/`gt` 는 `le`/`lt` 로 뒤집어 정규화 | 정규형 하나 |
| `ARG` 의 `opaque` | `{"term": {"opaque": ..}}` 로 통일 (`graded` 또는 `term`) | |
| `if.else` | `els` | Rust 예약어 |
| `loop.label` 은 null 가능 | 항상 문자열(사용자 이름, 없으면 `#<id>`) | |
| `charge.amount` | null 가능: `Assign.charge_drop` (덮어쓰기 drop)은 VIR에 양이 없음 | |
| `charge.origin` 셋 | `implicit_drop` / `assign_drop` 둘 (`ChargeDeallocations` 는 출처를 구분하지 않음) | |
| 함수 레코드 | `site` 추가 | |
| (없음) | 최상위 `external_functions`: 내보낸 본문이 호출하는 다른 크레이트(vstd, std spec) 함수의 행, 본문 없음 | 백엔드가 `Box::new` 등의 상한을 알아야 함 |
| `captures[].by` | 없음 (`name`, `callable` 만) | VIR에서 바로 얻을 수 없음 |
| 변수 이름 | VIR `VarIdent` 의 이름 부분만 (그림자 변수 구분 없음) | v1 한계 |
| `iters` | 항상 null | v1 한계 |

확인된 동작: 클로저 매개변수 호출은 `exec_nonstatic_call` 을 통해 `callee: {"param": "f"}` 로 나오고, `1 + 2 * call_allocations(f, (&x,))` 는 `closed.alloc.hi = 1`, `open_additive = [{label: alloc, var: {param: f, args: [..]}, coeff: [0, 2]}]` 로 분해됩니다. 튜플 인자 `(&x,)` 는 `args: [{"var": "x"}]` 로 나옵니다(spec 코드에서 공유 참조는 참조 대상과 같으므로, d829db2b3 다음 커밋에서 개선).

### 15.1 V1 완료 기준 확인 (2026-12-02)

- 시험 하네스에 `VERUS_CNT_CORPUS=<dir>` 를 두었습니다. `-V alloc-check` 를 쓰는 모든 시험이 export를 `<dir>` 에 쓰고, 그 export가 왕복(읽기 → 다시 쓰기)에서 바이트 단위로 같은지 검사합니다.
- **기준 1(왕복):** alloc-check 시험 9개 파일, 445개 시험을 이 방식으로 돌렸습니다. 처음에는 trait method impl이 있는 크레이트에서 exporter가 panic했습니다(`unwind_spec_or_default`). 선언의 unwind spec을 쓰도록 고친 뒤에는 시험이 모두 통과했고, export 290개가 모두 왕복에서 같았습니다.
- **기준 2(안정성):** 같은 시험을 두 번 돌린 결과 290개 파일이 모두 같았습니다.
- **기준 3(검사 일치):** 백엔드 검사 모드가 있어야 하므로 V2에서 다룹니다.

## 16. 형식 1.1과 1.2 (2026-12-03)

새 필드는 모두 선택 항목입니다(serde `default`, 비어 있으면 쓰지 않음). 그래서 1.0 export도 그대로 읽힙니다.

**1.1** (fork PR #4)
- `app` 항: `typ_args`(타입 인자 글자열; 클로저 타입은 식별자로 적음), `bound`(`{lo, hi}`; vstd 공리로 얻은 값의 범위).
- `FunctionRec`: `typ_params`, `requires`(진입 시 참인 항).
- `CallRec`: `typ_args`, `resolved_typ_args`, `app_bounds`(피호출 함수 상한 안의 spec 적용을 이 호출의 타입 인자로 바꾼 bound; `{fun, typ_args, bound}`).
- `LoopRec.iters`: 정수 범위 `for` 의 반복 수.
- 최상위 `spec_functions`: `{id, params, body}`.

**1.2** (V2b, RC dup/drop)
- `labels` 에 `rc_dup`, `rc_drop`, `arc_dup`, `arc_drop`(모두 `Nat`, 덧셈형, 하한 허용)이 더해집니다.
- `ClosedRow.other`: `{label: Interval}`. alloc/dealloc 외 label의 구간이고, 함수가 상한을 두지 않은 label은 빠집니다. 빠진 label은 검사기가 `[0, ∞]` 로 봅니다(0이 아님). 외부 함수 중 이 맵을 받는 것은 표지가 있는 것과 `Rc`/`Arc` 의 `clone` impl뿐입니다.
- 선언 파일(`cnt-decls-1`, export와 별개의 백엔드 입력): `{version, declarations: [{id, typ_args?, row: {label: Interval}, why}]}`. `typ_args` 는 인스턴스 대안의 목록(각각 타입 인자별 패턴, `*` 는 아무 글자열)이고 없으면 모든 인스턴스입니다. 함수 기록에 그 label이 없을 때만 쓰이고, 신뢰되며, 판정의 `trusted` 에 `id: why` 로 나옵니다. alloc/dealloc은 둘 수 없습니다.
- 항 `call_count {label, row}`: alloc/dealloc 외 label의 행 변수 카운터. alloc/dealloc은 계속 `call_allocations`/`call_deallocations` 를 씁니다.
- 충전 `origin`: `clone`(Rc/Arc clone 1회). RC drop 충전은 `implicit_drop`/`assign_drop` 으로 나가고, 양이 타입만으로 정해지지 않으면 `app vstd::cnt::drop_rc_drops`(또는 `drop_arc_drops`)에 `bound` 를 붙입니다.

## 17. 형식 2.0 (2026-12-04, 고정)

fork PR #6. 1.x export는 읽지 않습니다(major가 다름).
- `FunctionRec.rust_path`: rustc 정의 경로(impl 순번이 아니라 Self 타입과 trait로 정해짐). 알 수 없거나 export 안에서 겹치면 빠집니다.
- `row.closed`: `{label: Interval}`. `alloc`, `dealloc` 은 늘 있고(상한 없음은 `hi` 없음), 다른 label은 함수가 상한을 둘 때만 있으며 없으면 `[0, ∞]` 입니다. `row.stack`(`{hi}`)은 `closed` 밖으로 옮겼습니다.
- 항: `call_count {label, row}`(1.x의 `call_allocations`, `call_deallocations`, `call_count`), `call_bound {label, row}`(1.x의 `call_allocates`, `call_deallocates`).
- 고정 규칙: 2.x에서는 선택 필드, label, `origin` 값 추가만 합니다. 소비자는 모르는 필드는 무시하고 모르는 label은 검사하지 않습니다. 항이나 몸체에 새 변형이 생기면 3.0입니다(모르는 변형을 무시하면 건전하지 않으므로).

### 17.1 형식 2.1 (2026-12-04)

선택 필드 두 개만 더했습니다(2.0 소비자는 무시해도 건전합니다. 상한을 덜 쓸 뿐입니다).
- `FunctionRec.method_bounds: [MethodBound]`: bound 명세 `T: Tr with { fn m(..) allocates e; }` 는 requires `forall|self_, ..| call_allocations(<T>::m, (self_, ..)) <= e` 로 풀립니다. 그 상한을 몸체의 모든 `<T>::m` 호출에 씁니다.
- `CallRec.call_bounds: [MethodBound]`: vstd broadcast 공리 가운데 requires가 없고 `call_count(g, (params)) ==/<= e` 를 보장하는 것(예: `axiom_fbip_clone`: `T: FbipClone ⇒ call_allocations(<T as Clone>::clone, (a,)) == 0`)을 이 호출의 타입 인자에서 그 공리의 trait bound가 성립할 때 싣습니다. bound는 `trait_holds` 와, 함수 자신의 bound를 상위 trait로 닫은 것(`T: FipClone` 이면 `T: FbipClone`)으로 판단합니다.
- `MethodBound = {fun, typ_args, label, params, hi}`: `forall params. call_<label>(fun::<typ_args>, (params,)) <= hi`. `params` 는 호출 인자 순서이고, 소비자는 호출 인자를 대입해 `[0, hi]` 를 씁니다.

### 17.2 형식 2.2 (2026-12-04)

- `generic_spec_functions: [{id, typ_params, params, body}]`: 타입 매개변수를 쓰는 spec 정의(예: `vec_reserve_cost<T, A>`). 소비자는 적용의 타입 인자로 몸체 안 적용들의 `typ_args` 에서 타입 매개변수를 바꾼 뒤 씁니다(경로의 뒤쪽 구획 `crate::T` 는 바꾸지 않음). 2.1 소비자는 무시해도 건전합니다.
- 값이 `nat`, 부호 없는 정수, `char` 인 spec 적용에는 `bound.lo = 0` 을 붙입니다.

### 17.3 형식 2.3 (2026-12-04)

- `CallRec.closure`: 지역 함수 값 호출(`callee.local`)에서, 그 지역 변수가 `mut` 가 아니고 클로저 식으로 초기화됐으면 그 클로저의 `id`. 소비자는 그 클로저의 행을 쓸 수 있습니다.
- (필드 변화 없음) `LoopRec.iters` 를 `for` 범위 밖에서도 채웁니다: 정수 `decreases d` 하나인 루프는 완료 반복 ≤ 진입 시 `d`(조건에 비용이 있으면 +1). 기존 의미(완료 반복 수의 상한, 끝 부분 반복은 따로)를 그대로 따르므로 2.2 소비자에게도 건전합니다.

### 17.4 형식 2.4 (2026-12-05)

- `LoopRec.exit_bounds: [{label, lo?, hi?}]`: 루프가 빠져나가는 모든 지점에서 카운터(`allocated()`, `deallocated()`, 함수 진입부터 센 값)가 놓이는 범위. 루프의 `invariant` 와 `ensures` 절(`invariant_except_break` 제외)에서 `c <= t`, `c < t`, `c == t`, `c >= t`, `c > t` 꼴 conjunct를 읽습니다(Verus가 모든 출구에서 검사함). `t` 가 지역 변수 하나면 다른 conjunct의 그 변수 범위로 바꿉니다(`deallocated() <= i`, `i <= n` → `<= n`). `for` 루프가 감싼 invariant 블록 `{ let x = ..; inv }` 은 `inv` 가 `x` 를 쓰지 않을 때 읽습니다. 그 밖의 지역 변수는 opaque가 됩니다.
  - 소비자 규칙(백엔드): 함수 몸체의 최상위 순서열(중첩 순서열과 가드가 참인 팔 하나짜리 match는 펼침)에 있고 `return` 이 없는 루프에서만, 그 루프까지 쓴 비용을 출구 범위로 바꿉니다. 분기 안의 루프나 `return` 이 있는 루프에는 쓰지 않습니다. 2.3 소비자는 무시해도 건전합니다.
- (필드 변화 없음, 의미 추가) `CallRec.app_bounds` 에 인자 없는 boolean spec 적용 `g::<..>()` 이 들어갈 수 있습니다. 공리가 참으로 보이면 `bound = [1, 1]`, 거짓이면 `[0, 0]` 입니다(예: `T: FipOrd` 에서 `ord_is_fbip::<T>()`). 소비자는 이 값을 조건 판단에 씁니다. 2.3 소비자에게는 정수 범위로만 보이므로 건전합니다.
- (필드 변화 없음) 공리 사실의 범위를 넓혔습니다: 인자가 장소 읽기(`ReadPlace(Local(i))`)인 공리, 인자가 여럿인 공리(`hash_lookup_cost`), 적용의 타입 인자로 맞추기(`&*self` 의 참조 한 겹 문제 해소), `external_trait_extension` 의 `TSpec` impl로 `T: Tr` 확인(`trait TSpec: Tr`), `seq_contains_*`·`seq_ne/eq_deallocations` 를 `seq_clone_*` 처럼 0으로.

### 17.5 형식 2.5 (2026-12-05)

- `Arm.taken: Term?`: 이 팔이 실행되는 조건(이 팔의 패턴과 가드가 맞고 앞 팔들은 맞지 않음). 팔들이 drop flag나 variant 사실을 서로 다르게 남길 때만 붙습니다. 앞 `n-1` 팔은 새 opaque 조건 `A_i`(`free_vars: ["match_arm"]`)를 쓰고, `i` 번째 팔은 `¬A_1 ∧ … ∧ ¬A_{i-1} ∧ A_i`, 마지막 팔은 `¬A_1 ∧ … ∧ ¬A_{n-1}` 입니다(첫 매치 의미).
  - 소비자 규칙: 현재 경우가 `taken` 을 참으로 정하면 그 팔만, 거짓으로 정하면 그 팔을 빼고 계산합니다. 2.4 소비자는 무시해도 건전합니다(모든 팔의 합집합).
- `CallRec.arg_closures: [String?]`: 인자마다(하나라도 있을 때만) 그 인자가 클로저 식이거나 클로저를 늘 담은 지역 변수면 클로저 id, 함수 항목이면 `fn:` 과 함수 id.
  - 소비자 규칙: callee 범위 안의 `call_<label>(f, args)`(f가 그 매개변수)를 클로저·함수 행의 범위로 바꿉니다(매개변수 := args). 상한 계산에서는 양의 계수 자리에 상한, 음의 계수 자리에 하한을 넣고, 하한 계산에서는 반대입니다. `call_<label>` 꼴(호출이 밝힌 bound)은 상한입니다. 조건 안이나 상수 아닌 곱에 있으면 바꾸지 않습니다. 2.4 소비자는 무시해도 건전합니다.
- (필드 변화 없음, 의미 변화) drop charge의 조건에 들어가는 drop flag(`resolution_inference` 의 `drop_flag` 지역 변수)를 더 이상 opaque로 내보내지 않고, 그 지점의 값을 경로 조건의 boolean 식으로 내보냅니다. `if` 뒤에는 `ite(c, then 값, else 값)`(boolean으로 단순화), `match` 뒤에는 `taken` 으로 고른 값, 루프가 바꾸는 flag는 루프 안과 뒤에서 알 수 없음(opaque), 단락 연산자(`&&`, `||`, `==>`)의 둘째 피연산자 안의 갱신도 알 수 없음으로 둡니다. 한쪽 경우만 아는 값은 다른 경우에 새 opaque 조건(`free_vars: ["unknown"]`)이 됩니다.
- (필드 변화 없음, 의미 변화) `IsVariant(e, Dt::V)` 를 `app { fun: "is_variant", args: [e], typ_args: ["Dt::V"] }` 로 내보냅니다(두 variant 데이터형의 둘째 variant는 첫째의 부정). 지역 변수에 대한 `match` 의 각 팔에서는 패턴이 정하는 variant(앞의 가드 없는 팔이 통째로 가져간 variant는 제외)를 참·거짓으로 바꿔 넣고, `match` 뒤에는 flag처럼 `taken` 으로 합칩니다. 그 지역 변수에 대입하거나 가변 대여하면 잊고, 클로저가 언급하는 지역 변수는 추적하지 않습니다.
- (필드 변화 없음) 함수의 `requires` 에 `!drop_may_deallocate::<T>()` 가 있으면 `drop_deallocations::<T>` 의 범위를 [0, 0] 으로 둡니다(vstd `axiom_drop_deallocations_no_dealloc`, 이미 있는 공리).
- 백엔드(필드 변화 없음): 조건 판단에서 `and`/`or` 를 3값으로 계산하고(모든 피연산자를 경우 나누기에 등록), 정의가 있는 boolean spec 적용(정의에 opaque가 없을 때)을 펼칩니다. `requires` 의 conjunct도 펼친 형태를 함께 가정합니다(`is_none(o)` 에서 `is_some(o)` 가 거짓).

### 17.6 형식 2.6 (2026-12-06)

- `RowVar.typ_args: [String]`(비어 있으면 생략): `param` 이 `fn:<id>` 인 행 변수, 곧 함수 값이 아니라 함수 이름으로 센 counter(`call_allocations(T::max, (a, b))`)의 타입 인자.
  - 소비자 규칙: 그 counter는 현재 호출의 `call_bounds` / 함수의 `method_bounds` 중 같은 함수·타입 인자·label 의 bound가 있으면 그것으로, 없으면 그 함수 자신의 행으로(타입 인자와 인자를 넣어) 묶습니다. trait 메서드 선언(`trait_method_decl`)의 행은 쓰지 않습니다. 2.5 소비자는 그런 counter를 상한 없음으로 두므로 건전합니다.
- `MethodBound.fun = "param:<x>"`: 함수 타입 매개변수 `x` 에 대한 requires `forall|ys| call_<label>(x, (ys,)) <= e`(또는 `== e`, `!x.allocates(ys)`/`!x.deallocates(ys)` 는 `e = 0`). 소비자는 `x` 를 부르는 모든 호출의 counter를 `e`(인자 대입 후 상수일 때)로 묶습니다.
- `CallRec.call_bounds` 에 operator marker bound 추가: 호출한 trait 메서드가 현재 함수의 marker(`T: FbipPartialEq`, `T: FipOrd`, ..)로 덮이면 alloc(`Fbip` 이상)·dealloc(`Fip`) 상한 0 의 bound(`params: a0..`). 이름으로 센 함수(`fn:`)의 bound도 같은 자리에 들어갑니다.
- `Exchange.lin_axioms: [LinAxiomRec]`(비어 있으면 생략): `requires` 없는 vstd broadcast 공리 가운데 ensures conjunct가 비교(`==`, `<=`, `<`, `>=`, `>`, 양쪽 다 상수 아님)이고, 한쪽이 공리의 매개변수를 한 번씩 받는 spec 적용(trigger)인 것. trigger의 타입 인자는 공리의 타입 매개변수 그대로이고, trigger 함수의 타입 bound가 공리의 것과 같아야 합니다(적용이 well-formed면 공리가 성립). trigger 함수가 export의 항에 나올 때만 냅니다.
  - `LinAxiomRec { id, typ_params, params, trigger, fact }`. 예: `axiom_spec_capacity`: `trigger = spec_vec_capacity(v)`, `fact = len(view(v)) <= spec_vec_capacity(v)`; `axiom_spec_len`: `spec_vec_len(v) == len(view(v))`.
  - 소비자 규칙: trigger와 같은 함수·인자 수의 적용 atom마다 매개변수 := 인자, 타입 매개변수 := 타입 인자로 `fact` 를 인스턴스화해 사실로 씁니다. 2.5 소비자는 무시해도 건전합니다.
- (필드 변화 없음, 의미 변화) `&mut` 매개변수 `x` 의 진입 시 참조 대상:
  - `requires` 와 bound(둘 다 진입 상태에서 평가: `ast_to_sst_func.rs` "bound evaluated in the pre-state")의 `*x`, `*old(x)`, 그 공유 참조는 `var x` 입니다. `&mut` 참조 자체(`MutRef` 타입의 변수)는 opaque 입니다.
  - 본문에서 평가 순서상 `x` 를 처음 언급하는 식이 `&mut *x`(two-phase 포함)이거나 `x` 자체(이동이나 암묵 재대여)이고 루프·클로저 밖이면, 그 식은 `var x` 입니다(그 시점의 참조 대상은 진입값). `if` 의 두 가지는 각자, 블록은 `x` 를 처음 언급하는 문장만 봅니다. 그 밖의 언급은 이전처럼 opaque.
  - 그래서 callee 행의 `old(vec)` 와 caller의 requires가 같은 항이 됩니다(`push_spare`: `requires len(view(v)) < cap(v)`, `v.push(1)` 의 `vec_reserve_cost(v, 1)`).
- (필드 변화 없음, 의미 변화) `match` 식 항은 마지막 팔부터 `ite(A_i, 팔 i, …)` 로 내보냅니다(`A_i` 는 새 opaque 조건, 패턴 변수는 opaque). `#[trigger]` 표시는 항에서 투명합니다. 지역 클로저는 `let f = |..| ..;` 가 임시 변수를 거쳐 초기화된 경우(`WithExpr({tmp = closure;}, tmp)`)도 인식합니다.
- (필드 변화 없음) 인자 없는 정수 spec 적용의 값 공리(`size_of::<()>() == 0`, 연쇄 등식 `a == b == c`, `#![trigger]` 안의 ensures)도 bound로 냅니다. operator marker가 있으면 vstd의 수열 합(`seq_ne_allocates`, `seq_eq_allocates`, 그리고 기존의 `seq_clone_*` 등)이 0 입니다(`lemma_seq_ne_allocates_zero`).
- 백엔드(필드 변화 없음):
  - `requires` 와 현재 경우가 정한 비교에서 선형 사실 `l >= 0` 을 만들고, 비교 조건과 최종 상한·하한 비교를 그 사실(하나 또는 둘의 합)과 공리 인스턴스로 판정합니다.
  - 조건 안에 counter가 있는 `ite` 는 조건을 남긴 채 가지를 묶고, `Eq`/`Le`/`Lt` 는 양쪽의 상수 범위로도 판정합니다.

### 17.7 형식 2.7 (2026-12-06)

- `FunctionRec.inputs_exist: bool`(거짓이면 생략): 각 매개변수 타입에 값이 있음을 보였고, 타입 매개변수에 bound가 없음(타입 인자가 있음). 보이지 못하면 거짓.
- `FunctionRec.returns: bool`(거짓이면 생략): `requires` 를 만족하는 입력(반환 타입에 값이 있는 호출)마다 정상 반환하는 실행이 있음. Verus의 callee 모델 안에서 판단하며, exporter의 `compute_returns`(최대 고정점)가 계산합니다. 조건은 다음과 같습니다.
  - 함수가 종료합니다(`exec_allows_no_decreases_clause`·`assume_termination` 이 함수와 그 안의 루프에 없음). `await`, 함수 값 호출, 해석되지 않은 trait 메서드 호출이 없습니다.
  - 부르는 함수가 모두 그 호출의 반환 타입에서 반환합니다. 이름으로 넘긴 함수 항목도 같습니다.
  - drop이 부를 수 있는 `Drop::drop` 이 모두 export되어 있고 반환합니다. drop을 거친 순환은 허용하지 않습니다.
  - std가 사용자 코드를 부르지 않습니다. 곧 다음이 모두 없습니다.
    - 사용자 allocator
    - 화이트리스트 밖의 std 타입을 std 것이 아닌 타입 인자로 drop하는 경우(`BufWriter<W>` 등)
    - `ghost`/`tracked` 필드(실행 때에도 있음)의 drop
    - std 것이 아닌 타입 인자로 부르는 vstd 신뢰 명세 함수(`Vec::<T>::clone` 은 `T::clone` 을 부름)
  - 신뢰 함수는 vstd 것만, 각 `ensures` conjunct가 출력을 언급할 때만 반환한다고 봅니다.
  - `ManuallyDrop`·`MaybeUninit`·`PhantomData`·`NonNull` 은 drop glue가 없어 타입 인자를 drop하지 않습니다. 순회하면서 크기가 계속 커지는 타입(비정규 타입)은 알 수 없음으로 둡니다.
- `FunctionRec.ensures: [Term]`, `FunctionRec.ret: String?`: 반환값 `ret` 을 언급하는 `ensures` conjunct(진입값과 `ret` 위의 항)와 반환값 이름.
  - 제외하는 conjunct: `&mut` 매개변수·counter·opaque 항·call count·call bound를 언급하는 것.
  - 제외하는 함수: 반환값이 `&mut` 참조인 함수, `async` 함수.
- `CallRec.arg_apps: [ArgApp]`, `ArgApp { index, fun, typ_args, value }`: 인자 `index` 에 대해 `fun::<typ_args>(args[index]) == value`(호출자의 항). 지금은 `format_args!` 가 만든 `Arguments` 의 `fmt_allocates` 만 냅니다.
  - `Arguments::from_str` 이면 0입니다.
  - `Arguments::new(template, &args)` 이면 Verus가 `ast_to_sst.rs` `fmt_arguments_allocates_assume` 에서 가정하는 값 `Σ count_i · fmt_arg_allocates(args[i])` 입니다. 템플릿 해석은 Verus와 같은 `alloc_check::is_fmt_arguments_new`·`fmt_template_counts` 를 씁니다.
  - 각 `new_*` 의 값은 impl이 밝힌 상수, 아니면 `call_allocations(<T as Tr>::fmt, ..)` 입니다.
  - 소비자 규칙: callee의 bound를 호출자의 항으로 바꾼 뒤, 인자 항이 정확히 같은 적용만 `value` 로 바꿉니다. 2.6 소비자는 무시해도 건전합니다.
- `CallRec.result: Term?`: `let x = f(..);`(루프·클로저·ghost 밖, `x` 는 불변이고 값으로 묶임) 다음에 `x` 를 처음 언급하는 것이 모든 경로에서 `&mut x` 이면, 호출의 반환값을 새 opaque `r` 로 두고 그 대여의 항도 `r` 로 합니다(`let mut v = Vec::new(); v.push(1)`).
  - 소비자 규칙: 호출 뒤 같은 순차 블록 안에서 callee의 `ensures`(인자와 `r` 대입)를 사실로 씁니다. 그 사실을 쓴 refutation은 사실 없이 다시 검사해, 그때도 refuted일 때만 냅니다.
- `call_bounds` 에 trait 메서드 impl의 FnDef 공리가 추가됐습니다(`call_allocations(m::<τ>, args) == max(0, allocates)`, dealloc은 `deallocations`, `fip` 이면 0). 조건은 다음과 같습니다.
  - 정확히 한 impl이 적용됩니다. 그 impl의 bound는 `bounds_hold` 로 보입니다.
  - 그 trait의 다른 impl(함수가 없거나, export되지 않았거나, bound가 성립하지 않는 것 포함)은 어느 것도 타입 인자에 맞을 수 없습니다. projection이 있거나 묶이지 않은 매개변수가 있으면 맞을 수 있다고 봅니다.
  - 다음 경우에는 내지 않습니다: `alloc_unmodeled_bounds`, Verus가 모르는 trait의 bound, `&mut` 매개변수.
  - 매칭(`match_typ`)에서 impl의 타입 매개변수는 묶인 값으로 바꾼 뒤 비교합니다. projection 안의 같은 이름 매개변수를 호출자의 것으로 보지 않습니다.
- (필드 변화 없음) `for` 루프 invariant가 desugar의 `let`(peek 결과) 아래에 있어도 탈출 bound로 냅니다.
  - 조건: 범위 `start..end` 의 start가 0 이하 상수이고 end가 바뀌지 않으며, break가 desugar의 것 하나뿐이고 return이 없습니다.
  - 이때 peek 변수를 `end` 로 바꿉니다.
- 백엔드:
  - **refutation gate:** `refuted` 는 정상 반환하는 실행이 있을 때만 냅니다(`no_run`). 필요한 조건은 다음과 같습니다.
    - `requires` 없음, `inputs_exist`, `terminates`, `returns`
    - 부르는 함수(넘긴 클로저와 함수 포함)가 모두 반환함. trait 메서드 호출은 해석된 impl만 인정합니다.
    - callee의 `ensures` 사실에 기대지 않음
  - 2.6 백엔드는 `terminates` 만 보고 refuted를 냈으므로, 반환하지 않는 함수의 bound도 refuted로 판정할 수 있었습니다. 새 필드는 선택 필드라 2.6 소비자도 2.7 export를 읽을 수 있지만, refuted를 믿으려면 2.7 백엔드를 써야 합니다.
