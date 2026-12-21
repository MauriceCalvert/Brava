# 27. Featherweight Brava

Featherweight Brava is the smallest language into which all of
sequential Brava translates. Proving its soundness — type safety,
exactly-once resource release, determinism, that `mutable` changes
nothing but speed, and that an accepted program raises no logic panic
— proves Brava's. This chapter records the core, the
translation into it, the theorems it is meant to carry and the plan for
establishing them.

The core is a design, not yet a normative part of the specification:
the spec chapters in `docs/spec/` remain the definition of Brava. The
aim is that once the reference interpreter exists (§8) the core and
its translation become the definitive meaning, so that a feature whose
translation cannot be written down has no defined meaning.


## 1. The problem: guarantees without a model

Brava's claims — no undefined behaviour, every `Releasable` released
exactly once, pure code reproducible without mocks, `mutable` an
optimisation rather than a semantic — are stated across a dozen
chapters, rule by rule. Rules stated separately can contradict each
other without anyone noticing; the integration of the October 2026
decisions found several such contradictions in the spec itself (the
`mutable` parameter rules, the prelude, insertion order against
substitutability). A claim like "deleting `mutable` changes only
speed" cannot be checked rule by rule at all: it is a property of the
whole language.

The established answer is a small core calculus with a stated
semantics, into which the full language is translated — Featherweight
Java for Java's type system, λJS and its successors for JavaScript,
RustBelt's λRust for Rust's ownership. The full language is then
exactly as sound as the core plus the translation.


## 2. Scope

**Covered:** one task's sequential execution — values, groups, unions,
`@T`, collections, functions, `mutable` loans, panic and `try`, `with`
and `Releasable` ownership, `require`/`ensure`, layouts decoding and
encoding a `List(Byte)` (ordinary code under
R-16-LAYOUT-11, so they translate like any other function), and calls
to gateways and `is separate` slots as opaque steps.

**Excluded, deliberately:**

- **Concurrency** (§13 of the spec): channels, `select`, tasks, kill.
  It is added later as a layer; the core supplies the lemma that layer
  needs (T4: values carry no mutable state, so a sent value shares
  nothing).
- **Gateway internals:** `Hardware.Raw` and layouts over raw bits,
  `Hardware` types, foreign code. The core sees a gateway call as one
  step (§7).
- **Compile-time-only machinery:** contracts, overloading, generics,
  visibility, packages and the manifest. Monomorphisation and name
  resolution happen before translation, so the core has none of them.
  Position types (`Position(xs)`, spec §2.13) are the
  exception: they stay in the core (§3), because a position's validity is
  about a value, not a name, and keeping the type lets evaluation check it.
- **Performance:** in-place update, sharing, reference counts, parallel
  queries (which are invisible by §9.6 of the spec). The core gives
  meaning; a refinement theorem (T5) shows the implementation matches.

**Design rule:** if a feature can be translated into existing core
constructs, it is not in the core. Every construct earns its place by
being untranslatable.


## 3. Values and types

Every core value is immutable; none contains a location that can
change.

| Value | What it is | Notes |
|---|---|---|
| Integer | An exact mathematical integer | Ranges are checks at binding, not kinds of value (§2.1) |
| Decimal | An exact rational with a fixed number of decimal places | `delta` types |
| Float | An IEEE binary32 (`digits` 1..7) or binary64 value, stored as binary64 bits with its format: finite, not NaN, never `-0.0` | Normalised at binding (one zero); the declared `a..b` is a check at binding, like a range; each operation is rounded once to its operands' format (R-02-FLOAT-STRICT), the formats are not mixed |
| Boolean | `TRUE` or `FALSE` | |
| Literal | An enumeration literal | Carries its declaration position (`'ordinal`) |
| String | A finite sequence of Unicode code points | Always valid; no encoding in the core. The surface `String` is `List(CodePoint)`, `CodePoint` an enumeration (spec §3.6), in the core the range `0..0x10FFFF except 0xD800..0xDFFF` |
| Record | A group or class value: named fields with values | Classes differ only in visibility, which the core lacks |
| Tagged value | A union member: tag plus payload | One tag per value, fixed at injection |
| Optional | `NONE`, or present with a value | `@T`; no identity, so sharing is invisible |
| List | A finite sequence of values | Insertion order |
| Set, Map | Finite collections of `Comparable` keys | Iterate in ascending key order |
| Function | A top-level function plus the values it captured | See §4, "nested functions" |
| Iterator | Source description plus position | Advanced by loan (§6.4.1 of the spec) |
| Handle | An opaque `Releasable` token | The only value with an owner |

There is no pointer, address or mutable cell. `@T` is an optional
value, not a reference in the machine sense; the implementation's
sharing and reference counts are invisible.

The types admit exactly those values: named ranges (nominal — two
ranges with equal bounds are different types, R-02-COUNT-8; a range
carries its declared range ancestors, and a value widens implicitly
only along that chain, R-02-SUBTYPE_ASSIGN-1), `Integral`
(all integers, bound but never stored), `delta` and `digits` types
(nominal the same way along their own chains, R-02-SUBTYPE_ASSIGN-5),
`Boolean` and enumerations, `String`, groups and classes, unions of
disjoint members, `@T`, `List(T)`, `Set(T)`, `Map(K, V)`, function types
`function(T…) return R` with their effects (whether `impure`, and the
`panics none | any | A | B` clause, R-11-FNTYPE-1), `Iterator(T)`, `Position(xs)` (the integers
`1..count` of the list bound to `xs`), and `Releasable` types
(handles and the records or collections containing them). After
monomorphisation every type is concrete.

Set and Map ascend by key rather than keeping insertion order: with
insertion order two equal sets could be told apart (`s.first()`
differed), which breaks substitution and therefore T3's usefulness for
memoisation and proof.


## 4. Core constructs and the translation

**Expressions** compute a value or panic; they never change anything:
literal and variable; primitive operation (exact arithmetic,
comparison, Boolean logic, collection primitives); record
construction and field read; injection into a union; call of a
top-level function, or of a function value naming the effects of the
value's static type (R-11-FNTYPE-3); gateway call.

The core has no string type: a `String` is the `List(CodePoint)` it is
(R-03-STRING-1, R-03-STRING-4), its literal the list of its code points
(`Val.list` of `Val.int`, typed `List(CodePoint)` when every element is a
valid code point, `codePointLit`), so concatenation, `count`, `<` (the
lexicographic list order, `cmpList`, R-17-LIST-9), subscript and `iterOf`
are the list primitives. Only `text` and `textCp` (a number's or a code
point's text) build one, in `stringTy`.

**Statements** are the only things that change a frame's bindings or
transfer control:

| Statement | Meaning |
|---|---|
| `x: T = e` | Declare and bind, with range check |
| `x = e` | Rebind an existing local, with range check |
| `call f(mutable x, …)` | Loan: copy in, run, copy the final value back into `x` |
| `if` / `case` | Choose a branch; `case` narrows a union, `@T` or enumeration |
| `while` | Loop; `exit` and `next` as structured jumps |
| `return e` | Check `ensure`, leave the function with a value |
| `panic e` | Begin unwinding with a value |
| `try … when … end try` | Catch a panic from the body, by the §15.3 class rules |
| `with h: T = e … end with` | Own a handle for the block; release it on every exit |
| `move x` | Transfer ownership of a handle out of a binding |
| `release h` | Consume a handle |

Six expression forms and eleven statement forms are the whole core.
`require` and `assert` are `if not … panic`; `ensure` is part of
`return`. `move` and `release` are core-only spellings: in Brava a
move is passing a `with` binding to a constructor in transit
(R-15-WITH-3) or returning a `with mutable` binding (R-15-WITH-4), and
a release is the end of a `with` block or the handle's own release
operation.

Everything else is defined by translation. Each row is a proof
obligation of its own kind: the translation must preserve meaning.

| Brava feature | Becomes |
|---|---|
| `for x in s` | Hidden `with mutable` iterator, `while`, loaned `next` (R-10-LOOP-4) |
| Range `for` with `step` | `while` from `'first` up, or from `'last` down for a negative step |
| Nested function | Closure conversion: a top-level function taking an environment record of the captured values |
| Yield function | Iterator whose state is locals plus a resume point (lazy) |
| Query chain | Iterator values composed left to right |
| `if x?` | `case` on `@T` |
| Copy with changes `Name(from old, f = …)` | Full record construction |
| `s[i] = x`, collection operations | Rebinding with primitive collection operations |
| Named arguments | Positional calls (there are no parameter defaults, R-11-NODEFAULT-1) |
| Destructuring | A record return plus field reads |
| Derived `==` and `<` | `==`: the core's structural equality (R-04-CONTRACT-5); `<`: generated functions over the `Comparable(...)` fields (below) or `equality_key` / `order_key` |
| f-strings | Format calls joined with `&` |
| `round`, `fixed`, `slice`, `Query.at` | Primitive or library functions |
| Layout `decode` / `encode` over `List(Byte)` | Generated functions over list primitives, with the padding and trailing-byte checks (§17.32) |
| Package constants | Values computed by the same core, at compile time |
| Contracts, generics, overloading | Resolved before translation |
| `Position(xs)`, `xs'range`, `Position(xs)'try(n)` | The core type `Position(xs)`; iteration from `first_position` by `next`; the core primitive `try` on positions returning `@` |

**Derived orders.** `group G is Comparable(f1, …, fn)` orders lexicographically
by the listed fields in the listed order (R-04-CONTRACT-6). The translation
does two things with it:

- `<` `<=` `>` `>=` on `G` become calls of generated core functions `lt'G`
  and `le'G`: `lt'G(a, b)` returns at the first listed field where `a` and
  `b` differ, comparing each field by its own order (a nested derived group
  by its own `lt'`); `le'G(a, b)` is `not lt'G(b, a)`. `a > b` is
  `not le'G(a, b)`, so the operands keep their evaluation order.
- A Set element or Map key is ordered by the core itself, not by a
  function. The core's order (`cmpVal`) covers records:
  lexicographic over the fields in their stored order. The translation lays
  out `G`'s core record with `f1, …, fn` first, in that order, and the
  other fields after them. Field order is not otherwise observable in the core
  (fields are read by name), and R-04-CONTRACT-6 already makes the
  declaration order irrelevant to comparison. A key's order must agree with
  `==` (R-07-COLL-KEY-1, R-06-HASH-6), which for structural equality means
  the list covers every field; when it does, the record order is exactly the
  derived order. The checker already rejects a key whose list leaves out a
  field that `==` compares (`E_KEY_INCONSISTENT`). The translator also
  refuses a key whose list leaves out any field at all, which the checker's
  `Equatable(list)` form would otherwise allow.

The alternative was collection primitives that take a comparison function.
`insert` and `contains` would then call user code from inside a primitive.
A primitive would no longer be one total step (§5), and fuel, panics and the
owner table would have to pass through it. Every theorem's primitive case
would grow a call case. Extending `cmpVal` keeps `Eval` total and the
primitives unchanged. The only proof change is that `cmpVal` is defined for
two values of an ordered record type, by structural recursion on the fields
(`cmpVal_isSome`).

**Nested functions.** The original design lifted nested functions to
top-level functions taking their captures as extra parameters, with
function values carrying no data. That works only where every call site
is known: a nested function passed to a generic callee (the `cost`
argument of an `astar` search, R-11-NEST-2) is called by that callee
with its declared arguments alone, and it cannot supply the captures.
The core therefore uses closure conversion: a function value is a
top-level function paired with an immutable record of what it captured.
Because nested functions are downward-only and their captures are
read-only (§11.6 of the spec), the record is an ordinary value; a
captured `with` binding is a borrow that cannot outlive the frame that
owns the handle.


## 5. Evaluation

The machine state has three parts: the call stack (frames holding the
remaining statements, local bindings, active `with` blocks innermost
last, and `try` handlers); the owner table (for each live handle, which
binding, record or collection owns it); and the outcome once reached (a
returned value, or an escaping panic with its value). Every step
changes the state, finishes with a value, or begins a panic. There is
no fourth possibility — that is what "no undefined behaviour" means
formally.

- **Expressions** use exact arithmetic on integers and decimals (a
  decimal quotient is `round(a / b, to = T, mode = m)`, R-09-DIV-6) and
  IEEE binary arithmetic on floats (binary32 for `digits` 1..7,
  binary64 for 8..15, R-02-FLOAT-1; each operation rounded once to its
  operands' format). A power `a ** n` with an exponent known at compile
  time (R-00-REALPOW-1) is exact on integers and decimals (a decimal
  power of `p` places has `p·n`) and on floats the exact power rounded
  once; `Check` types it by its operand's kind (`powKind`: an integer,
  a decimal of `p·n` places, a float of the operand's format), so T1–T7
  cover it. A float power `x ** k` with an `Integral` exponent known
  only at run time (`powI`) is the exact power `x^k` rounded once
  (`x^-k = 1 / x^k` for a negative `k`); `Check` types it as a float of
  the base's format, and the proof layer proves its domain `x <> 0.0 or
  k > 0` (R-17-MATH-4) and bounds it by the join of the powers over a
  non-negative exponent interval of width at most 16 (`apowHull`, sound
  by `ExprSound.powI_sound`); any other exponent leaves it unbounded, so
  the float ceiling rejects a use (R-02-FLOAT-CEILING). A float power
  `x ** y` with an exponent of the base's type (`powR`, `Math.power`
  with a real exponent) is the exact power `x^y` rounded once to the
  format; that value is in general transcendental, and the core's exact
  rational arithmetic has no correctly rounded `exp`/`log`, so the
  evaluator takes it from the platform's `pow`/`powf` (`Eval.fltPowR`,
  through Lean's opaque `Float.pow`, which adds no axiom) and fixes
  exactly what IEEE 754 fixes, `x ** ±0.0 = 1.0`. `Check` types it as a
  float of the base's format (`powRKind`); the proof layer proves its
  domain `x > 0.0 or (x >= 0.0 and y > 0.0)` (R-17-MATH-4) from both
  operands' keys and bounds the result `1.0` for an exponent known to be
  `±0.0` (`ExprSound.powR_sound`); any other exponent leaves it
  unbounded, so the float ceiling rejects a use. An operation outside its domain
  (a zero divisor, an index out of range, a float result outside its
  type) begins a panic; nothing else can.
- **Binding and rebinding** check the declared range (`RangeOverflow`)
  and normalise `-0.0` to `+0.0`.
- **A call** binds arguments to parameters, checks `require`, runs the
  body. A `mutable` binding passed to an ordinary parameter is read: the
  callee sees its current value and borrows it read-only, never
  retaining it past the call (R-00-MUTABLE-21, a static check). A call
  that would exceed the task's stack raises `StackExhausted` in the
  caller before the callee's frame is entered, a catchable resource panic
  (R-15-CAT-8). Since it may occur at any call (R-15-CAT-4), the core
  takes the stack as an input of the run, like the gateway answers: a
  headroom of calls that may be active at once.
- **A loan** copies the variable's value into the callee's parameter. On
  normal return the final value is copied back; on panic nothing is, and
  the variable is unreadable until reassigned (R-00-MUTABLE-20).
- **`return`** checks `ensure` (with `f'result` and `p'old`), releases
  the frame's remaining `with` handles innermost first, and pops the
  frame.
- **`panic`** unwinds: each frame's `with` handles are released
  innermost first and frames are popped until a matching `try`. A
  release is one step that may itself panic: on a normal exit its panic
  propagates (R-15-WITH-13); during unwinding it is recorded in
  `suppressed` (R-15-WITH-14).
- **`with`** records against its binding every handle its value
  contains (a handle, or a `Releasable` record or list); leaving the
  block by any route releases each once, in field and element order,
  unless the owner was moved. A value is released by its release units
  (`Val.relUnits`): a handle by one oracle step; a record whose type
  declares a `release` function (`Fn.releases`, R-15-WITH-7) by a call
  of that function on the record's field values — a real call, with a
  frame, `StackExhausted` past the stack headroom (R-15-CAT-8) and the
  body's own panics and payloads (`callRelease`); any other value
  component by component (R-15-WITH-10, R-15-WITH-12). A release
  function's body that panics releases its consumed parameters still
  live during that panic's unwind (R-15-WITH-20). **`move`** transfers an
  owner-table entry and makes the source dead.
- **A gateway call** takes one step and yields a value of its declared
  type, or the uncatchable `ForeignFault`, which ends the program
  (R-15-CAT-7).

Given the values gateway calls return, every step has exactly one
successor.

**Panics and proof.** The core defines what a logic panic
(`RangeOverflow`, `IndexOutOfRange`, `AssertError`, …) *does*, as
an ordinary outcome. Brava separately requires logic panics to be
proven absent, or the program is rejected (§15.6). The two
are layered: the core is the dynamic semantics, the proof obligation is
a static check on top of it, and no `try` in an accepted program ever
needs to catch a logic panic. T7 (§8) states that the static check is
sound against the dynamic semantics: what it accepts, the evaluation
rules never take to a logic panic.


## 6. Checking rules

A core program is accepted only if it passes three checks.

1. **Typing.** Every binding has a declared type; a wider value binds to
   a narrower type only through a range check; a value of a named range
   binds to that range and to its declared ancestors only (R-02-COUNT-8,
   R-02-SUBTYPE_ASSIGN-1 … -3), while `Integral` — an arithmetic
   intermediate, `count`, an anonymous range — binds to every integer
   type (R-02-COUNT-16, R-02-SUBTYPE_ASSIGN-4), so an explicit
   conversion `S(x)` is the binding of an integer intermediate; `case` covers every
   member of a union, literal of an enumeration and both states of
   `@T`, narrowing the scrutinee in each branch; the handlers of a `try`
   cover every catchable panic its body can raise — the user payloads of
   its `panic` statements and, through the call graph, of its callees,
   plus the resource groups its calls and allocations can raise, and for
   a call through a function value the set its type declares (`panics
   any` an open set) — with `when others` covering them all (R-15-TRY-3,
   R-15-TRY-8). A payload is caught by the name of its record type: a
   `panic` of a record construction names that record, and any other
   `panic` names its payload's static record type (`Stmt.panic e
   (some R)`, which `Check` accepts only when `e` has type `R`, and
   whose evaluation checks that the payload is a record `R`, a stuck
   state T1 proves unreachable). So the effect analysis still reads the
   program text alone and `Core.Effects.stmt_fx` needs no typing
   premise. A payload whose `panic` names no record type is covered by
   `when others` only. Function values and calls match their signatures: a function
   type fits another with the same parameter and result types and
   effects that fit — pure fits impure, a smaller panic set a larger,
   every set `panics any` (R-11-FNTYPE-2). A closure is created only at a
   function type its function's effects fit (`E_FUNCTION_EFFECTS`), the
   effects being inferred over the call graph (R-00-PURITY-5: impure when
   a gateway or a release may be reached; the panic set from `panic`
   statements, calls and allocations) and checked closed under it, and a
   call through a function value names effects the value's type fits.
2. **Loans.** A `mutable` binding is never captured, stored or sent, and
   is not returned except as a `with mutable` binding moved out; it is
   loaned, read through an ordinary parameter, or rebound. The same
   variable is never loaned twice in one call. A variable loaned within a
   `try` body is unreadable after the `try` until reassigned. A position
   binding (`Position(xs)`) is unreadable after any rebinding, loan or
   move of `xs` other than an element update, until reassigned
   (R-02-POS-6) — the same per-path dead-binding analysis. A position is
   only the whole type of a binding, parameter or result (R-02-POS-7).
3. **Ownership** (handles only). Every handle has exactly one owner: a
   `with` binding, a field of a `Releasable` record, an element of a
   `Releasable` collection, or a value in transit. An owner may be
   borrowed (an ordinary parameter, or a capture by a nested function,
   neither keeping it past the call) or moved once. A declared
   `release` function (`checkReleaseFn`, mirroring the compiler's
   `E_RELEASABLE_LEAK` / `E_RELEASABLE_MOVED`) takes the record's fields
   as parameters; each parameter whose type carries a handle is an owner
   its body must release or move exactly once on every path
   (R-15-WITH-8), its parameter types hold no position or function
   value, it has no result, `require`, `ensure` or loan, and only a
   release invokes it (R-15-WITH-18): no call, statement call, closure
   or `main` names it. Those four are all the owners (R-15-WITH-3): a
   union member or an optional holding a handle is a leak
   (`E_RELEASABLE_LEAK`), so `Check` reads a handle inside one only as an
   argument and no construction moves an owner into one. A `Set` of a
   `Releasable` element is rejected (a set
   orders its elements, R-07-COLL-4, and a handle has no order), so no
   `insert` moves a handle into a set. The `try` rule counts, for every `with` and
   `release`, the oracle step's two groups and the release functions'
   panic sets (`relRaises`). Where control paths
   join, each binding is moved on all paths or on none. Nothing is read
   after `release`.

The ownership check is a per-path count of owners, the same kind of
analysis as definite assignment. No general borrow checker is
involved: only handles have owners.


## 7. The gateway step

In the core a gateway call is a single step whose result the program
cannot predict but whose type it can trust: a value of the declared
type, a `Result` the gateway chose, or a handle registered in the owner
table — or the end of the program with `ForeignFault`. The theorems
hold relative to the trust premise stated in the spec (§16,
R-16-TRUST-1). The language helps gateway authors meet it: layouts
decode to checked types (§16.11), `Raw` and `Hardware` types cannot
leave a gateway, and the `ensure` of an `is external` function is
checked on return. But a gateway is where proof stops and review
begins.

An `is separate` slot is likewise one opaque step with the slot's
signature, panic set and `ensure`. The slot's `ensure` is proved when
the provider is compiled (R-12-IMPL-7, R-11-ENSURE-6), so the consumer
may assume it.


## 8. The theorems and the plan

| # | Theorem | In plain words | Proof method |
|---|---|---|---|
| T1 | Type safety | An accepted program never reaches an undefined state: each step continues, returns a value of the right type, or panics | Progress and preservation (Wright and Felleisen) |
| T2 | Exactly-once release | On every run that ends — normally, by caught panic, or by escaping panic — every handle is released exactly once, and none is used after release | Invariant on the owner table, preserved by each step |
| T3 | Determinism | Given the values gateway calls return, a program's outcome is fixed | Each step has one successor |
| T4 | No shared mutable state | A value contains no mutable location, and no handle unless its type says so; sending a handle-free value shares nothing | Induction over value structure |
| T5 | `mutable` changes only speed | Rewriting every loan of a handle-free value as an ordinary parameter returned and rebound, and deleting every other `mutable`, gives the same outcome (R-00-MUTABLE-17); a loan of a handle carrier stays a loan | Refinement of the in-place implementation against copy-in/copy-out |
| T6 | Compile time equals run time | A package constant has the value the same expression would have at run time | Both are the same core evaluation (§12.9.2) |
| T7 | No logic panics | A program the proof layer accepts never begins a logic panic (§15.6, R-15-CAT-6): every run ends normally, by a resource panic or user payload, by `ForeignFault`, or not at all | Soundness of the proof analysis against the evaluation rules: each abstract step over-approximates the concrete one (abstract interpretation) |

T1 is the core of "no undefined behaviour"; T2 is resource safety (no
leaked files or devices, no double close); T3 is reproducibility, and
why pure code needs no mocking; T4 is the lemma the concurrency layer
rests on; T5 licenses in-place update; T6 licenses compile-time
evaluation; T7 is what makes rejecting unproven programs (`E_UNPROVEN`) a guarantee rather than a heuristic. All seven
theorems assume one gateway trust premise (§7, R-16-TRUST-1): a gateway
answers a value of its declared, handle-free result type within that
type's bounds, a fresh handle for a handle result, or `ForeignFault`. They
hold for every stack headroom (§5): T3 compares two runs with the same
headroom, T5's rewrite keeps each call one call and so raises
`StackExhausted` at the same call, and T6 compares the compiler's
evaluation with a run-time evaluation of the same headroom, since with
another headroom a callee may catch `StackExhausted` and end otherwise. T1,
T2 and T7 start from a `main` with no parameters; T7 also requires `main`
to have no `require`, since nothing proves a precondition of the program's
entry point. T7 as stated in the table is T7 together with T1: a proven
program under the trust premise is never stuck and never ends in a logic
panic (`Core.t1_t7` in the Lean core). The trust premise is a property of
the oracle, and every gateway answer is adversarial input: the
guard `Core.guardOracle p o` filters any oracle `o` with decision procedures
(`okB`: shape, bounds, handle-freeness, `MAX_LENGTH`; a fresh handle only for a
handle result; a release raise only for `StackExhausted` and
`AllocationFailure`) and turns every other answer into `ForeignFault`.
`guardOracle_sound` proves the premise of the guarded oracle for every `o`, so
`t1_t7_guarded`, `t2_guarded`, `t3_guarded` and `t5_guarded` hold of every
oracle; the CLI (`featherweight run`) and the random suite answer through the
guard. `okB` is sound and not complete: it accepts the types a foreign call
answers as data (ranges, `Integral`, decimals, floats, booleans, enumerations,
records, unions, options, lists, sets, maps) and refuses closures, iterators,
positions, handles and recursive groups, whose values a foreign call cannot
construct; such an answer is a `ForeignFault`, never a wrong value. T5 is stated for runs that
end: a run of the original program that ends normally, by a panic or by
`ForeignFault` ends the same way after the rewrite, given enough fuel,
with the same owner table and gateway log (`Core.Deloan.t5`). A run of
the original that does not end is not related to the rewritten one: the
converse direction, which would make divergence the same too, is not
claimed. T7 is proved for the
analysis whose power R-00-VERIFY-7 fixes; until that analysis is fully
specified, it is proved construct by construct for the interval
analysis the core already has (exact integers, declared ranges,
narrowing by `if` and `case`, loop invariants, and presence: `x?` is
the core's `x <> NONE`, and on the path where it holds the analysis
knows `x` present, `AVal.present`, R-08-CHECK-1/-3). A subscript by a
position is discharged by typing, not by the analysis (R-00-VERIFY-4). The core keeps `Position(xs)` as a type whose values are
integers: evaluation checks every position against the current value of
`xs` when it is bound, so a stale or foreign position is a stuck state
and T1 covers the staleness rule; T7 for a typed subscript then follows
from T1 — the list has not changed length since the position was
produced, so the index still lies in `1..count(xs)`. The Lean core
implements all three: the binding check in `Eval`, the staleness and
confinement rules in `Check`, the typed-subscript discharge in `Proof`.

A call through a function value is an ordinary typed call (R-11-FNARG-2),
and a function type carries effects only, no `require` (R-11-FNTYPE-1 …
R-11-FNTYPE-4). So the obligations of the callee's contract move to where
the value is created, as R-11-FNTYPE-2 checks effects there: creating
`closure f env` binds the captured record to `f`'s environment parameter
(R-00-VERIFY-4, obligation 1) and proves `f`'s `require` for every
argument of its parameter types, from their declared ranges alone
(obligation 4; a `require` the ranges imply passes, any other is
`E_UNPROVEN` at the creation); a call through the value binds its
arguments to the function type's parameter types and assumes the result
type's declared range (R-00-VERIFY-5), with no `require` to prove. A
function value cannot cross a gateway, since it names a function of the
program. T7 covers such calls: the proof follows the
closures a run holds by their static type (`CloTy` in the Lean core,
kept for every binding and expression value as positions are), so the
callee a run reaches is one the program created at the call's type.

The effects work the same way (R-11-FNTYPE-1 … R-11-FNTYPE-4). A call
through a function value names the effects of the value's static type,
and evaluation checks that the closure's function fits them, a stuck
state: T1 proves it unreachable, since a value of a function type is a
closure created at a type its function's effects fit (`WT` carries the
fact, kept along `fits`, which only widens effects). The analysis reads
the program text alone, so its soundness is a fact of every run, by a
fuel induction over the evaluation that relies only on the effect table
being closed: a call of a function ends in a panic its effects admit — a
logic or fatal one, an ambient resource group (`StackExhausted`,
`AllocationFailure`), a listed group, or a payload record named in the
set — and a call of a pure function takes no oracle step, its gateway
log unchanged (`Core.Effects.callFn_fx`, `Core.Effects.stmt_fx` for
every statement, a `try` included). A call through a value of a type
`T` the program created at `T` ends in a panic `T` declares, an ambient
group or an uncatchable one, and through a pure `T` takes no oracle step
(`Core.Effects.callValue_sound`). The premise is the trust premise for
release steps (§7): a release panics with an ambient group only.

The trip-count rule of R-10-INVARIANT-1 is part of the analysis
(R-00-VERIFY-7). The core has no `for`: the translation of `for i in
a..b [step k]` is the counted loop `if a <= b { i = a; while TRUE { body;
if b - k < i exit; i = i + k } }`, and for a negative step, which counts
down from `b` (R-10-STEP-2), `if a <= b { i = b; while TRUE { body; if
i < a + k exit; i = i - k } }`; `i` is assigned nowhere else. The
translation of `for x in c` over a List, Set or Map is counted the same
way: the collection (a parameter that is not `mutable` itself, anything
else through a copy `src`), the hidden iterator, and a hidden counter
`k` from 1 whose test `if count(src) - 1 < k exit` leaves after
exactly `count(src)` iterations; the iterator yields an element on each
of them, so its `NONE` arm is unreachable, a panic rather than an `exit`
(a body with a `next` of the loop, which would skip the counter, keeps
the uncounted form). The proof layer recognises the counted shape,
without a new core construct. Counting in the loop's direction, it
bounds the iterations past the exit test by `J`, from the counter's entry
range and the largest exit bound, so the update runs at most `n = J + 1`
times. An update `acc = acc + e` or `acc = acc - e` that is its
variable's only assignment, at the top of the body or of the element arm
of a counted `for` over a collection, then leaves `acc`, at every loop
head, in `init + J * (E ∪ 0)`, with `init` its entry range and `E` the
range of the increment where the update runs: the loop head is narrowed
to that range (`tripHead`). When the body has no `exit` of the loop
before the test (nested loops' own exits aside), the loop is left by its
test only, after at least `m` updates, `m` from the smallest exit bound
and the largest entry value of the counter, and every exit is narrowed
to `init + u * E` over `m <= u <= n` (`tripLeave`): R-10-INVARIANT-1's
`init + m * lo` or `init + n * lo`, and `init + n * hi` or `init + m *
hi`. So `for i in 1..10` adding `1` ends at exactly `10..10`, and with
an `exit when` in its body at `0..10` (the core's own path narrowing may
know more of the iteration the test leaves after). For a collection the
counts are the specified ones alone (R-00-VERIFY-7): the enclosing
function's `require count(c) <= N` and `>= M` (R-11-REQUIRE-6) when `c`
is a parameter, else `MAX_LENGTH` and 0 (`forEachSpec`, `specLen`).
What else the analysis knows of `count(c)` at the loop, a local
literal's length or a path condition, does not shorten the count, so a
tally over a literal `List` of three elements is not proven to stay
small by its length. The exit bound is the specified range joined with
the analysis's (`tripWiden`), so it holds even for a `mutable`
collection changed before the loop, which the translation copies and
so counts by `MAX_LENGTH`. The soundness is relational, the counter and each
accumulator moving by one step per completed iteration, so T7 proves it
by an induction over the iterations on the run itself (`TripInvAt`,
`trip_iter`, `trip_exit`), not by the interval analysis; that the loop
is left only by its test is a fact of the run too (`NoExit.lean`).
An update in a branch of an `if`, its variable assigned nowhere else in
the body, adds an increment or 0 per pass: at the
top of a branch, or, recursively, inside an `if` at the top of a branch
(`condTop`, `CondUpd.top` / `CondUpd.nest`, `cond_step` by induction on
the nesting); its least count is 0. An arm of the optional `case` a
narrowing `if x?` translates to (`[some b => T, none => E]`, or
`[none => T, some b => E]`) is such a branch too
(`TwoWay`, `twoWay_run`): the `case` runs exactly one arm, the binder
fresh and dropped with the arm's scope. A `for i in T'range` is the counted
range `T'first..T'last`, a `for i in r` over a `Range(T)` value the
counted range `r'first..r'last` with both bounds values of `T` bound
once before the loop, and a bound `T(e)` is evaluated once into a
variable of `T` (`forRange`, `rangeValueIter`, Go translation only), so
the trip count is the range rule's. A source of a bounded type
(`BoundedList(T, N)` and the other bounded types, R-17-BOUNDED-2) that is
not a fixed parameter is counted by its capacity: the translation puts,
after the count test, `if N - 1 < k panic` and the counted test
`N - 1 < k` (`boundedForm`), and `forEachSpec` specifies that bound as
itself. The panic never runs, since a bounded value holds at most `N`
elements (each growth is proven to fit, R-17-BOUNDED-3); the soundness
of the count is the ordinary rule's over a literal exit bound, so no new
lemma is needed (`tripWiden_mem` covers the specified range). A generator
or `Iterable` source is not counted (spec note under
R-10-INVARIANT-1): R-07-COLL-6 bounds collections and strings, not what a
generator yields.

**Floats in the Lean core**. A `digits N a..b`
value is IEEE binary32 for `N` 1..7 and binary64 for 8..15
(R-02-FLOAT-1), stored as binary64 bits with its format. The core's
float arithmetic is its own: `Featherweight/Ieee.lean` defines `+`,
`-`, `*`, `/` on the bits as one round-to-nearest-even rounding of the
exact rational result to the operands' format (R-02-FLOAT-ROUNDING,
R-02-FLOAT-STRICT), transparently, so facts about it are theorems
(`IeeeSound`: rounding is monotone, exact values are monotone in the
IEEE order of the bits). It agrees bit for bit with the hardware's
`double` and `float` on random operands (`featherweight ieee`). The
proof layer knows a float by an interval of keys (the IEEE order on
the bits): the result of an operation lies between the rounded
results at the corners of its operands' intervals, comparisons narrow
float variables, a binding is proven when the interval is finite and
inside the type's bounds, and the float ceiling (R-02-FLOAT-CEILING)
rejects an operation whose interval may reach ±∞ in its format. All of
it is sound against `Eval` and part of T7.

**Relational facts in the proof layer**. Each binding
is known by its own interval, which alone bounds nothing of `a.ns +
b.ns` under `require a.ns + b.ns <= SPAN` or of `j - i` under `i <=
j`, so the analysis also carries facts `f <= 0` over linear forms of
variables and field paths (`RelDom`, `Proof.AFState`: bindings `b` and
facts `f`). A linear expression is bounded by each fact and each sum of
two facts, the residual by the atoms' intervals (`relItv_sound`), and
that bound is `evalExpr`'s on the linear fragment (`RelEval.lin_eval`,
`relItv_eval`). Facts come from a function's `require` at its entry
and a loop's invariants at every head (`reqFacts`), from an `if`
condition in each branch, a `while` condition in the body and its
negation after a loop left by its condition alone (`condFacts`, `loopLeave`),
and from a declaration or an assignment of a linear expression
(`eqFacts`: `x = e`). A fact is kept only when each atom is known to hold
a number (`numAV`), so it relates integers or decimal units of one
scale. Facts survive a declaration and the end of a block; an
assignment drops those over the assigned name (`kill`); an `if` one
branch of which alone falls through keeps that branch's facts over the
`if`'s variables (`Flow.condJoin`, the `exit when` pattern). Every
other join (two falling branches, a loop left by an `exit`, `case`
arms, handlers, loans, `with`) and `outer` keeps none, because a fact
must hold on every path that reaches the point. The facts are consulted
by every primitive application of an expression a statement evaluates
(`aexpr` meets the integer result with `relMeetC` over `PCx.fs`, so a
sum nested in a conversion, a record literal or a call argument is
bounded, `DurationCount(a.ns + b.ns)`), by the top-level value of a
declaration, assignment or return (`relMeet`), and by an `if` branch,
which is not taken when its facts contradict each other
(`refineF`, `infeasible`: a path condition over a sum makes the path
infeasible). A loop's invariants on entry are checked against the
facts in scope there (`provenF`: the invariant taken false contradicts
them), so `invariant k >= first` holds right after
`k = first`; an invariant after an iteration is checked against the
facts of the state the iteration ends in, kept over the loop's
variables (`provenF` on `AFState.outerF`). An assignment
`x = x + c` or `x = x - c` of a number shifts the facts over the bare `x`
(`shiftFacts`: the old `x` is the new `x - c`) instead of dropping them,
so `k >= first` survives `k = k + 1`. A callee's `require` at a call is
checked against the caller's facts (`proveRequiresAt`): its
facts taken false over the callee's frame are renamed to the caller's
variables through each argument that is a caller variable `y` (an
argument `y` or a loan of `y`; `argRen`) — the parameter itself when its
type is numeric (binding a number returns it) and its `count` when it is
a list or a string (binding keeps the length) — and refuted with the
caller's facts in the caller's box (`reqAt_sound`); facts over any other
callee atom are dropped. Conditions evaluated where no facts are in
scope consult none: `ensure`, a loop's condition at its head, loan
arguments. Soundness: `RelDom.FHolds s.f env` beside
`SInv` in every statement proof and beside `EInv` in every expression
proof (`ExprOK`), kept at each producer (`condFacts_sound`,
`reqFacts_sound`, `fholds_kill`, `fholds_eq`, `fholds_keepIn`,
`fholds_grow`, `fholds_shift`) and used by
`relMeet_conc`, `refineF_of` and `provenF_sound` (`exists_agree`: a frame always has an
agreeing valuation in the box). The Go prover (`prove/rel.go`) produces
and consults the same facts. An atom is a variable, a field path of
one, or the length `count(p)` of either (`RelDom.countF`: its value
is the length of the list, set, map or string `p` holds, its interval
the abstract length; `count(b.xs)` is the atom `(b, [xs, countF])`),
and a product by a literal on either side is
linear. A product `p * q` of two such atoms read from no key is
itself an atom (`RelDom.mulA`): the path `px ++ mulF :: y :: py`
of `(x, px)` times `(y, py)`, which no field path is (`atomOf` takes no field
named `mulF`). A valuation reads it as the product of its factors
(`RelEval.MulAgree`, a conjunct of `PathAgree`; `withCalls` and `withMuls`
build such valuations), its box is `top`, a fact over it is kept when both
factors are known numbers (`numA`), it is mentioned by either factor's
variable (`mentionsA`, so `kill` drops it at an assignment to either), and it
never renames (`renAtom`). So `require d.ns * n <= SPAN` bounds the body's
`DurationCount(d.ns * n)` (Clock `Duration "*"`); the evaluated product of two
numbers is the product of their numbers, decimal units included
(`RelEval.lin_eval'`, `evalPrim_mul2`). A subscript `xs[k]` of a variable or field path is in range
when the facts in scope give `1 <= k` and `k - count(xs) <= 0`
(`relSubscript`, proven by `relSubscript_valid`; a `k <= count(xs)`
condition, an `i > count(cs)` exit taken the other way), and the right
operand of `and` (`or`) is analysed with the facts of the left one true
(false), so `k <= count(xs) and xs[k] == c` is proven. An assignment
`xs = append(xs, v)` of a list keeps the facts that read `xs` only
through `count(xs)`, each with `count(xs) - 1` in its place
(`growFacts`, proven by `fholds_grow`). At a loop head, what the body
assigns is havocked to its declared range, except a list the body only
grows: one whose every assignment in the body is `xs = append(xs, v)`,
that the body never lends and that is no map owner (`growSafe`). Such a list keeps the lower bound of its entry length
at every head (`loopHead0`, `AVal.grow`), so `cs[k]` after a loop that
appends to `cs` under an `if` is in range when `k <= count(cs)` held on
entry. Soundness is the grow-only frame (`FrameGrow.lean`: `GrowAt`,
every statement keeps such a list as it was, dead, or a list at least
as long; `covers_growHead`), threaded through `loopOK_succ` beside
`Frame`. A declaration or assignment
`x = f(y1, …, yn)` of a call whose result type is numeric adds the
callee's `ensure` facts (`callFacts`, R-11-ENSURE-1): the
facts of each `ensure` taken true, over `result` and over each parameter
whose argument is a caller variable and which the callee's body neither
assigns nor lends (its number, or its `count`), renamed to `x` and to
the argument variables (`ensRen`); an argument `x` itself drops them.
The call returned, so each `ensure` evaluated to `true` in the callee's
frame at the return, where `result` holds `x`'s value and such a
parameter still holds its argument's (`CallFacts.callFacts_sound`, from
the evaluation alone: `bp_vals`, `frameAt`, `ens_loop`, `condF_ok`).
The facts stay linear over these atoms. A pure call has one value per
frame (`PureCall.pure_det`): a call whose callee, transitively, makes no
gateway step, calls no function value and touches no owner table
(`pureE`, `pureSet`) returns the same value in any two states with the
same bindings, whatever their owner tables, gateway histories, oracles,
headroom and fuel; a call's result likewise depends on its arguments
alone (`PureCall.call_det`). A call `f(y1, …, yn)` of a function of
`pureSet` whose result type is numeric, on variable arguments, is
therefore an atom of the facts (`callAtom`):
`(f, [callF, y1, …, yn])` in `linOf`. A valuation agrees with a frame on
it (`CallAgree`, a conjunct of `PathAgree`) when it reads the number such
a call returns on the frame's values of the `yi` (`CallVal`); `call_det`
makes that number unique, so every frame has an agreeing valuation
(`exists_agree`, through `withCalls`), and `lin_eval` reads an evaluated
call through the atom. The atom depends on its arguments: assigning one
drops its facts (`mentionsA`), and a scope keeps them only while it
binds every argument (`atomIn`). Its box is `top`; its bounds come from
the facts (a guard `f(y) < c`, a `require`). A Boolean call of a function
of `pureSet` on variable arguments is likewise an atom of the conditions
(`callAtomB`): it reads 1 when the call returns `TRUE` and 0 when it
returns `FALSE` (`atomNum`, the number `CallVal` reads), so a condition
`f(y)` taken true gives the facts `f(y) = 1` (`condF`, `condF_ok`). A
call atom renames through a call's renaming argument by argument
(`renAtom`, `renArg`): a parameter whose type binds a value unchanged
(`Ty.confId`: every scalar but a float, whose binding normalises `-0.0`,
and a record of such types; `conform_id`) holds the caller variable's
value, so the callee's call atom reads what the caller's reads
(`renArgs_vals`). A callee's `require` over a call atom is therefore
discharged by a caller's guard over the same call on the argument
variables (`reqAt1_sound`), and a call atom in an `ensure` reaches the
binding `x = f(…)` (`ens_facts_hold`). A length at a field path of a
parameter, `(p, fs ++ [countF])`, renames to the argument's when the
parameter's type holds a list or string at `fs` (`Ty.atPath`): binding a
record binds it field by field (`conf_path`, `conformFields_lookup`),
and binding a list or string keeps its length (`conf_len`), so a callee's
`require count(b.items) > 0` is discharged by the caller's guard over
`count(c.items)`. An equality `l == r` taken true
gives `l - r <= 0` and `r - l <= 0` (`condF`, `eval_eqT`): value equality
is structural, and a comparison of decimals of two scales is stuck
(`numKindsDiffer`), so equal operands read equal numbers. An equality is
proven by splitting its negation (`eqSplit`): `l < r` and `r < l` each
contradict the facts, and two different numbers of one kind are ordered
one way or the other (`num_ne`). At `return e` of a result type whose
binding keeps the number (`Ty.numRen`), with `e` linear over number atoms
not mentioning `result`, the facts `result = e` hold where the `ensure`
is evaluated (`retFacts`, `RetLin`, `retLin_ret`: `agree_tail` reads the
frame without `result`, `conform_numRen_id`), so a function returning
`count(q.items)` proves `ensure count'result == count(q.items)`. A function whose body is the single `return c`, with `c` a
linear form of the call-free predicate fragment over its parameters
(`predOk`) not mentioning `result`, gives its call atom the facts
`f(…) = c` renamed to the arguments beside its `ensure` (`bodyFacts`): the body ran in the frame of the parameters and
cannot return early (`frag_nr`), so `c` read the returned number there
(`callFn_run`, `retBody_run2`, `bodyFacts_hold`). A numeric field path of
a parameter whose type binds a value unchanged renames to the same path
of the argument (`renAtom`, `Ty.confId`): the caller's variable holds the
same value. A call's own value is met with its atom's `ensure` and body
facts and the facts in scope, as sums of two of them all (`selfEns`,
`callFs`, `epost_relMeet_call`), so `total_microseconds(period)` under
`period > ZERO_DURATION` is a divisor known not to be 0. The callee's
`ensure` over a variable is a fact at a binding `x = f(…)` (`callFacts`,
over `x`); a Boolean or record result's body, a call on a non-variable argument (a literal), a
call into another package (its body is not in the program, so it is not
in `pureSet`), a product of two variables (interval multiplication) and a
loop body (its invariants and condition) are bounded as before; a few
Core bodies need more and are open work.

A record value is known field by field (`AVal.record`): a field read is
what the record's abstraction knows of that field (`peval` on `.field`),
and a path condition over a number field of a record variable narrows
that field (`narrowTo`; fields are immutable, R-07-IMMUT-1, so the field
holds the same value wherever the record does). A contract or a branch
condition stated through a Boolean predicate (`require is_reading(i)`,
R-11-REQUIRE-1) is read as the predicate's condition with the argument
variables for its parameters (`expandC`), where a
condition is assumed or proven: a function's `require` at entry and an
invariant (`acheckAll`), an `if` branch (`refineF`), an `ensure` at a
return (`proveEnsures`), a callee's `require` at a call (`reqAt1`) and a
callee's `ensure` assumed of its result (`callResult`). A predicate is a
function whose body is the single statement `return c`, with a `Boolean`
result, no `require`, parameters of types whose binding returns the
argument unchanged (ranges, `Integral`, decimals, `Boolean`, records of
those; R-02-CONV-2), and `c` built from literals, the parameters, field
reads, `+ - *`, negation, comparisons, `not`, `and` and `or`. Such a
call that yields `b` has bound each parameter to its argument's value and
evaluated `c` to `b` there, and `c` reads only the parameters, so the
renamed condition evaluates to `b` in the caller's frame
(`PredSound.expandC_run`: `conform_id`, `bp_lookup`, `call_body`,
`frag_ok`, `frag_nr`). The reading applies at every operand of `not`,
`and` and `or` as well: `refine` reads a Boolean
combination operand by operand and the evaluation of a combination splits
into its operands' evaluations, so each operand's reading needs only its
own (`PredSound.refineX_sound`, `provenX_sound`, `assumeAllX_sound`). A
predicate whose body calls and a call with an argument that is not a
variable are read by their declared result alone (R-00-VERIFY-5). The call itself is still
analysed as a call, so its argument bindings stay obligations.

**What the Lean core covers.** The theorems are proven for the core the
Lean model implements. The three respects in which it was narrower than
§2–§6 are closed: handle-valued maps (the map steps below
and `mapClear`), loans of handle-carrying values and
iterators over values; the paragraphs that follow describe each
as it was staged and where it now stands. What is not yet covered is the
Translation (§7): most of the corpus still stops at `E_CORE_UNSUPPORTED`
(in a recent sample, 71% of the run-mode units) and a Brava construct the translator does not emit has no theorem.

- Handle-valued maps: in the core a construction (a record, `append`,
  or a `with` of another owner) moves the owners it names (R-15-WITH-3,
  R-15-WITH-4), a parameter of a `Releasable` type is borrowed, and a
  field or element holding a handle is read only as an argument
  (borrowed). A `Map(K, V)` whose `V` carries a handle is not a core
  form beyond the literal `[]`: `insert` over a present key releases the
  old value, a release step (an
  oracle call, possibly a declared `release` function) inside an
  expression, while the core's `insert` is a pure primitive; `Check`
  rejects moving a handle into a map and the translation rejects the
  form (`E_CORE_UNSUPPORTED`). The
  core's steps at one key are `Stmt.mapRelease m k` (an owner
  nobody borrows from, whose keys carry no handle, removes the entry at
  `k` and releases its value, R-15-WITH-8, R-15-WITH-13) and
  `Stmt.mapTake x m k body` (the taken value or `NONE` is owned by
  `x` for the body and released on exit, R-15-WITH-30, R-17-MAP-10).
  A source `with x: V = take(…) … when NONE` binds the optional to a
  hidden owner for `Stmt.withMatch`. This step also consumes an owning
  `Result` produced by a factory. The wrapper is dead in both arms.
  The successful payload becomes the scoped owner, and a Result error
  is read-only in the failure arm (R-15-WITH-33). The map steps are
  accepted by `Check` and
  proven for T1–T7 (`stmt1_mapRelease`, `stmt_mapRelease`,
  `stmt1_mapTake`, `stmt_mapTake`). The put step `Stmt.mapPut m k x`
  (`put(m, k, x)` of a `Releasable` value, R-15-WITH-10, R-17-MAP-2)
  binds the key to the key type exactly as any binding does (an
  out-of-range key raises `RangeOverflow` before anything moves, a float
  key is canonicalised), moves `x` in, and over a present key replaces
  the value in place and releases the old one after (R-15-WITH-13). It
  is accepted by `Check` (a live owner `x` of exactly the value type,
  `m` an owner of a map with ordered, handle-free keys, neither lending
  to an iteration; `x` is dead afterwards) and proven for T1–T7
  (`stmt1_mapPut` via `TInvN.mapSplit`/`TInvN.mapMerge`, `stmt_mapPut`
  with the key's `bindTo` obligation, T5 in `T5Stmt.lean` for a map
  owner that is neither lent nor a parameter). `m = clear(m)` of a map owner (a `with`
  owner, or a lent `mutable` parameter, R-15-WITH-28) is the step
  `Stmt.mapClear m`: the map is emptied, then every value it held is
  released in ascending key order (R-15-WITH-8, R-15-WITH-12), a panic
  propagating once all are released (R-15-WITH-13); `m` stays a live
  owner of the empty map, so a lent parameter hands it back to the
  caller. `Check` accepts it on a map owner nobody borrows from
  (`checkMapClear`) and T1–T7 cover it (`stmt1_mapClear` in
  `T1MapClear.lean`, the split of `T1Map` with the whole value as the
  removed one; `stmt_mapClear` in `MapT7.lean`; T5 in `T5Stmt.lean`).
  The older form `Gen.clearThen` (`release m` then a fresh `with` owner
  of an empty map) stays accepted for an owner of the same frame. The merge step `Stmt.mapMerge a b f` (`a = merge(a, b,
  resolve = f)` of handle-valued maps, R-17-MAP-4) merges `b`'s entries
  into `a` in ascending key order: a key only in `b` moves its value
  in; a shared key takes `f(key, value_in_a, value_in_b)`, the two values
  borrowed for the call, and both inputs are then released (`a`'s
  first, R-15-WITH-8, R-15-WITH-13); each entry leaves `b` as it is
  merged, so a panic leaves the unmerged values owned by `b`, which is
  dead after a normal end (R-15-WITH-3). It needs its own step because a
  per-key desugaring has no target (no core loop may change a map owner,
  `ownersUntouched`, and no expression reads a key of a handle map).
  `Check` accepts it (`checkMapMerge`: `a` as `put`'s map owner, `b` a
  distinct live owner of the same map type, neither lending to an
  iteration; `f` a function of three non-`mutable`, position-free
  parameters `(key, value, value)` returning a value, not a `release`).
  The resolver's result is a freshly owned value: the function check
  already guarantees that a call's owner table grows by exactly the
  returned handles (`CPost1`), so a resolver that returns a borrowed
  input is rejected, and its result holds handles only if it constructs
  them. T1 is proven (`T1MapMerge.lean`: `TInvN.grow`, `TInvN.mapShrink`,
  `mergeOne_t1`, `mergeAll_t1`, `stmt1_mapMerge`), as are Frame,
  FitsRun, NoExit, Effects, WT, T3 and T6. T7 is proven (`MergeT7.lean`:
  `mergeOne_t7`, `mergeAll_t7`, `resolveOK7_call`, `stmt_mapMerge`): the
  analysis havocs both map owners and drops the facts, and proves the
  resolver's `require` for every argument of its parameter types
  (`stInit`, as where a function becomes a value), because it does not
  track the entries the resolver is called on; a merge whose resolver
  has a `require` not provable from the declared ranges alone is
  reported unproven. T5 is proven: `OkS`/`okSB` admit a merge whose two
  map owners are neither lent nor parameters (`mapPut`'s conditions), and
  both runs take the same steps (`ss_mergeAll`). The one remaining gap
  of handle-valued maps is the translation, which emits none of these
  steps (see the classes paragraph below).
  Unions, optionals and sets holding a handle are rejections of §6, not
  gaps.
- Loans of handle-carrying values: a core loan (`mutable` argument,
  R-00-MUTABLE-9) lends a value without a handle (`Check.checkArgs`
  requires `noHandle` of every lent variable), so the callee's changes
  flow back by value and no ownership crosses the call. A `with mutable`
  owner of a `Releasable` value (R-15-WITH-16, R-15-WITH-24) lent to a
  `mutable` parameter, which may put, remove or release entries of the
  lent map and hands its handles back to the lender on return
  (R-00-MUTABLE-20 on a panic), is not a core form: it needs a loan rule
  in `Check` that keeps the callee from releasing the whole lent value
  and the owner accounting of T1/T2 for handles crossing the call in both
  directions. Its closure has four parts. `Eval`: on a
  panic of the callee, `callFn` releases the handles its `mutable`
  parameters still own during the unwind (`releaseUnwind`, R-15-WITH-14)
  before `loanCall` marks the lent variables dead (R-00-MUTABLE-20); on a
  normal end the final values come back as now. `Check`: a lent variable
  carrying a handle is a live `with mutable` owner nobody borrows from;
  the callee's `mutable` parameter is an owner that is never released,
  moved or rebound as a whole, only changed by the map steps. Proofs: the
  owner invariant (`TInvB`/`TInvN`) admits a frame whose `mutable`
  parameters own the handles of the lender's value for the call, in
  T1Cases4/T1Call (the loan case), T1T2, StmtLoan (T7), Effects, Frame,
  FitsRun, NoExit and T3/T6; T5's `Clean` keeps such loans out
  (`CleanCheck.loanTyB`) unless `Deloan` returns the value with its
  handles. Translator: `with mutable` owners, the loans, and
  `m = put(m, k, h)`, `m = remove(m, k)`, `m[k] = h` as the map steps. Status: the
  `Eval` part is done and proven (stage 1): `callFn` runs its frame under
  `unwindMut`, which on a panic releases the handles its `mutable`
  parameters still own (`lentUnits`, `releaseUnwind`): a bound
  parameter's current value, a parameter not bound yet (a panic while
  binding an earlier one) its argument, so every lent handle is released
  exactly once; `fnPanics`
  adds `relRaises` for such a function. Frame, FitsRun, NoExit, Effects,
  WT, T3, T5NC and T6 cover the unwind; the typed proofs (CallProof,
  T1Call, T5) use `paramRole`/`LoanTy`, which still reject a lent handle,
  so there the unwind is the run itself (`unwindMut_of_none`). The
  `Check` side is staged behind `lendHandles` (off): with it on,
  `paramRole` gives a lent handle-carrying `mutable` parameter the role
  `withOwner`, its entry copy `p'old` is dead, and `FnCx.lentParam` keeps
  `release`, `move` and `put(m, k, p)` off it (it is never released,
  moved or rebound as a whole); the flag is turned on once T1Call
  (`callInner_okN` from `lentH ++ L`), `CallOK1`, `callOK1_succ` and
  `stmt1_loanCall` use the `ParamsΓL` facts. `paramRole_okL` (T1Call) states `paramRole`'s role as `roleOfL` whatever the flag says, and `checkFn_specL` (`FnCheckedL`) states what `checkFn` establishes over `ParamsΓL` whatever the flag says (`paramsΓL_of_forIn`; `paramsΓL_lookup'`, `paramsΓL_nde`, `paramsΓL_mut`, `paramsΓL_owner`: the frame's owners are exactly its lent parameters). `checkFnAny` requires a lent parameter's type to release its records by their declared `release` (`relTyOk`, `GlobalOK1.relLent`), so the unwind units of the lent parameters are well formed (`lentUnitsOf_ok`). `ResIn.mutPlain` admits a lent `mutable` parameter as an owner with `FnCx.lentParam` (a moved owner is no lent parameter, `check_moveRet_lent`), and `ensure_transferL` states `ensure`'s view over `ParamsΓL`. `callInner_okLent` (T1Call) proves the inside of a call over `checkFn_specL` from `lentH ++ L ~ s.live`, the arguments not lent holding handles of `L`, whatever the flag says. `callInner_okLent` concludes `CPost1IL`: `CPost1I` and, on a panic at any exit (binding the parameters, `require`, the body, the result's range check, `ensure`), the lent units of the panic state fit for their release step (`UnitOK`) in a consistent owner table (`OwnInv`), exactly `callFn_wrap1`'s `hin`; it takes the lent arguments conformed (`hcA`). The lent parameters' values are typed and conformed at every point of the body by `lentUnits_okAt`: `Ext` keeps a lent parameter's role `withOwner`, and `BindOK` gives an owner's value its type and `Conformed`; `bp1` and `checks_ok1` state the same of their panics. `CallOK1` takes the caller's live set split as `lentH ++ L`, the arguments not lent holding handles of `L` and the lent ones conformed, and `callOK1_succ` proves it through `callFn_wrap1` (`hse` by `lentUnitsOf_ok` over the arguments, `ihR` the release step at the call's fuel, `hin` by `callInner_okLent`); `T1Loan` states the copy-back of several loans: `TInvR` is the owner invariant without `OwnInv` (the intermediate accountings of a copy-back have live sets no run has), `TInvR.loanBackL` keeps it over the copy-back of distinct `with mutable` lenders when `old ++ live' ~ finals ++ live` (`loanBackEnv`, `loanOldH`), and `Hoare.forInL` is the loop rule indexed by the elements still to come. `CPost1`/`CPost1I` state a lent final `Conformed` at its parameter's type (`finals_ok1`, from `BindOK.conf` of the `withOwner` parameter), so its copy-back cannot panic. `checkLoanCall` admits, behind `lendHandles`, a live `withOwner` lender nobody borrows from (`checkLoanRole`; `checkLoanRole_ok` states it as `LoanRole` whatever the flag says, `checkLoanCall_spec1` carries it in `ArgOK1`). A call that lends handles lends only handle carriers and takes handle-free value arguments: every `mutable` parameter of the callee carries a handle and no other parameter does. This is the strict reading taken unattended and is an operator-review item (a call mixing handle loans with plain loans or handle-borrowing value arguments is rejected while it stands). `TInvR.kill`/`TInvR.release` (T1Loan) state the kill of an owner over the relaxed invariant, the step of the panic arm of a loan of handles, which marks the lent owners dead at intermediate accountings. `checkLoanCall` gives a lender of handles exactly its parameter's type (`vi.ty = p.ty`, carried in `ArgOK1`): the copy-back conforms the final value at the lender's type, and a final conformed at a wider type that fits both ways could fail that range check after some lenders were copied back, with the handles of the rest in flight. `stmt1_loanCall` (T1Cases4) is proven over the general `CallOK1` whatever `lendHandles` says: without a handle-carrying `mutable` parameter it takes `CallOK1.n` as before; with one, every lender is a `with mutable` owner (`LoanRole`, `hsh`), the caller's live set splits as `lentH ++ L'` with `L'` the owner table once the lenders are killed (`ownedOf_killEnv`, `lentH_loans`), the copy-back is `TInvR.loanBackL` through `Hoare.forInL` (`conformed_hoare`: it never panics) and the panic arm is `TInvR.markDeadL` (`ownedOf_markDead`), each closed by `TInvR.toB` and `killPositions`. A lender counts as a touched owner (`ownersTouched` lists the lent names), so a loop or `try` body lends no owner of the outer environment (`ownersUntouched`). `CheckFacts.checkLoanRole_off`/`checkLoanCall_lent` state a lent binding as `plain`, or a `with` owner of handles with `lendHandles` on, whatever the flag says; `checkBlock_loaned_role` states a name a block lends as `plain` or an owner the block touches (`checkBlock_loaned_plain` takes the owner case away). `CallOK1.n` takes `fn.params.any (·.isMutable) = false`, which every expression call knows (R-00-MUTABLE-9); `CallOK1.nH` keeps the handle-free-loan form for `stmt1_loanCall`. `lendHandles` is on: `Check` admits a lent handle-carrying `mutable` parameter and a loan of a `with mutable` owner. `checkFn_spec` (`ParamsΓ`) states a checked function without a lent parameter; `callInner_okN` takes that as a hypothesis, and the call rule over lent parameters is `callInner_okLent`. T7's call rule covers lent parameters: `callInner_ok`/`endPhase_ok` (CallProof) take `FnCheckedL` (`checkFn_specL`), `bp_step`/`bp_all` bind a parameter over `pushQL` (a lent parameter an owner, its entry copy dead; only position lists must be no owner), and `callFn_wrap` runs `stackMut`/`unwindMut` with lent handles (`releaseUnwind_postG`, `relStep_quiet`: the released units keep the panic's class), so `proveFn` proves a function with a lent parameter like any other. StmtLoan's `LoanOK` takes a lender of a typed role (`plain` or `withOwner`). Gen's `lend_file` lends a `with` owner's handle (statistics line "lending a `with` owner's handle"), and Examples' `LendEx` guards accept and prove the loan and reject a callee releasing it, a loan in a loop and a call mixing handle and plain loans. The translator emits a `with mutable` owner as the core's `with` and its loans to `mutable` parameters, and the Go checker enforces the same strict loan rules (`rule_loan_handles.go`: exact lender type, only handle carriers lent with handle-free value arguments, no outer owner lent from a `try` body). The Go checker admits a loan of an outer owner from a loop body (the chapter 15 builder `open_all` is the language's own example, R-15-WITH-16); the core's `ownersUntouched` loop rule does not cover it yet, so the core's `LendEx` loop guard and the loop rule are owed that extension. T5 covers these loans as kept loans: `rwS` takes `keepNames p`, the names of the functions whose `mutable` parameters carry handles (`keeps`, decided on the function `findFn` finds), and leaves their `loanCall` a loan; `plainFn` keeps those parameters `mutable` and `muts` of such a function is empty (its loan copy is never called). A by-value form cannot carry such a loan: on a panic of the callee `unwindMut` releases the lent handles, so the rewritten run must release them too. `T5Keep` proves the kept call (`call_succK`): both runs pass the same parameters, `stackMut` and `unwindMut` release the same units (`lentUnitsOf_deloan`, `lentUnitsOf_rev`: the lent parameters carry names no copied-back loan lends, so both frames hold the same values; the release steps are related unit by unit by `sx_step`, now stated for every frame relation), and the result and finals are equal (`inner_keep`, `sx_endPhase_keep`); `ss_loanCallK` proves the kept loan (the same arguments, `cargsK_succ`, then the copy-back `cbBody` or the kill, alike in both runs). `loanedNames` lists only the variables of copied-back loans, so `Inv.lent`/`LoanTy` constrain only those; `Clean` admits a `mutable` parameter of a kept function that no copied-back loan lends (`OkFn`), asks that a kept loan lend no parameter a loan copy returns (`OkS`), and lets a kept function run the map put step on its parameters (`TypedName` types only the parameters of functions whose loans are copied back). T5 therefore states that the rewrite removes every loan of a handle-free value and every other `mutable` (`deloan_clean`); `CleanCheck` decides the relaxed premises (`paramOKB` takes the function). Gen's `lend_file` programs are clean and checked against the rewrite (statistics line "lending a `with` owner's handle … clean and checked against the T5 rewrite"). The translator emits the map steps on a lent map or a `with` owner (`m = put(m, k, h)`, `m[k] = h`, `m = remove(m, k)`, `m = clear(m)`, `take`, `merge`): the six fixtures of R-15-WITH-24 and -27 to -30 translate and agree in `core_sweep.py`. Stage 2
  (lender side) is proven in `T1Loan`: `TInvB.loanBack`/`TInvN.loanBack`
  show the copy-back into a live `with mutable` owner nobody borrows from
  keeps the invariant at the same `L` when the live set changed by exactly
  what the callee released and acquired
  (`v.handles ++ live' ~ v'.handles ++ live`; `ownedOf_swap`). The
  callee frame is proven in `T1Loan` too: `TInvB.pushLent` binds the lent
  `mutable` parameter as the owner (`withOwner`) of the lent handles and
  its entry copy `p'old` dead (the callee may release lent entries, so
  `Check` is to keep `p'old` of a lent handle unreadable; the copy is no
  holder), the frame's outside set shrinking by the lent handles.
  `T1Call.bp1` binds such parameters: over `ParamsΓL` (the parameter
  view with lent parameters, `roleOfL`/`pushQL`; `ParamsΓ.toL` without
  one) it starts at `lentH ps vs ++ L` and ends at `L`, a lent parameter
  bound by `pushLent`. `CPost1` (T1Expr) states the owner table of a
  call with loans: the lent handles (`lentH`) leave the caller and the
  handles of the returned value and of the final values come back
  (`lentH ++ live' ~ handleOf res ++ finals.handles ++ live`, on a panic
  `lentH ++ live' ~ live`), exactly `loanBack`'s premise; `CPost1N` is
  the form without loans (`CPost1.toN`, `CPost1N.toL`, `CallOK1.n`).
  The end of the callee's body is proven in `T1Call`: the handles owned
  there are exactly those the lent parameters hold in the end state
  (`ownedOf_end`, from `ownedOf_ext`: bindings the body pushed are no
  owners and frame bindings keep name and role; `ownedOf_paramsL`:
  `lentOwned`), whatever map steps the body made, since the owner table
  reads the current value. `endPhase_ok1` concludes `CPost1I`: its
  `hlive` premise is `handleOf res ++ lentOwned s3.env params ++ L`, the
  finals read are exactly `lentOwned` (`finals_lent`, `lentOwned_filter`)
  and an `ensure` panic's unwind units are `lentOwned` too
  (`lentUnitsOf_boundM`: every `mutable` parameter bound).
  `callInner_okN` concludes `CPost1I` directly (`callInner_ok1` is it).
  The `return` case and the body-panic case of `callInner_okN` use
  `lentOwned`/`lentUnitsOf` as they are: a `return`'s moved environment
  `pre ++ envA` holds the lent parameters as `envA` does
  (`lentOwned_append_of`: `pre` binds no parameter name), and at a body
  panic every parameter is still bound (the parameter names stay in the
  extended view, `TInvN.inEnv`), so its lent units are `lentOwned`
  (`lentUnitsOf_boundM`). `callInner_okN` takes no `hmh`: it reads
  from `Check`'s parameter view that no parameter is lent
  (`ParamsΓ.lent_false`, since `paramRole` rejects a lent handle), which
  gives the binding and `require` panic cases and `bp1`'s start
  (`lentH = []`); `callInner_okL` states the call over a frame start `L`
  with `lentH ++ L ~ s.live` (`CPost1I.perm`); open is `CallOK1`'s `hmh` and, once `paramRole` admits
  the loan, `ParamsΓL` from `Check` inside `callInner_okN` with `bp1` starting at `lentH ++ L`; open also is the
  panic path through `unwindMut` in `callFn_wrap1`, whose release step
  is proven (`lentUnwind_ok1`: from a panicking state whose lent units
  are fit, `releaseUnwind` releases exactly their handles and re-raises
  a panic); those units' handles are `lentOwned` for a bound frame
  (`lentUnitsOf_bound`) and `lentH` for a panic while binding the first
  parameter (`lentUnitsOf_unbound`), both via `relUnits_handles`;
  the loan-aware inner postcondition is stated (`CPost1I`, over the
  frame's start `L` with `lentH ++ L ~ s.live`; `CPost1I.live_ok` gives
  `CPost1`'s owner table from it). `CPost1I` (stated before
  `endPhase_ok1`) carries `CPost1`'s `ResPos` clause and, on a panic, what
  the unwind reads: `s'.live ~ (lentUnitsOf s'.env (params.zip vs)).handles ++ L`;
  `callInner_okN` concludes it (`CPost1I.toN` gives `CallOK1`'s `CPost1N` back). The
  environment at the panic is known: every expression completion keeps
  the frame (`eval_env`, so `EPost1` needs no environment clause), and
  `checks_ok1` states `s'.env = s.env` for a panic in `require`/`ensure`;
  a panic inside `bp1` releases exactly the lent arguments: `bp1`'s
  error case states `(lentUnitsOf s.env (ps.zip vs)).handles = lentH ps vs`
  (a bound parameter's current value carries its argument's handles, an
  unbound one is read from its argument; `lentUnitsOf_unbound`), so
  `callInner_okN`'s binding panic meets `CPost1I` with `lentH ++ L`;
  `callFn_wrap1` concludes `CPost1` from `CPost1I` over `L` (step 3e(2)):
  its panic path releases the lent units through `lentUnwind_ok1`, from
  `UnitOK` of those units and `OwnInv` of the panic state (the callers'
  part, asked only of a function with a lent parameter) and the release
  step's `StepLive`. A call with no stack headroom raises
  `StackExhausted` before any parameter is bound, and `callFn` first
  runs `stackMut`: for a function with a `mutable` parameter carrying a
  handle it releases the lent arguments' units (`lentUnitsOf` of an
  empty frame, whose handles are `lentH`) during that unwind, before
  `loanCall` marks the lent variables dead, so each lent handle is
  released exactly once on every panic. `stackMut_ok1` proves it
  (`releaseUnwind_liveG`), and `callFn_wrap1` asks `UnitOK` of those
  units and `OwnInv` of the call state (`hse`) for a function with a
  lent parameter at no headroom; ExprSound, FitsRun, NoExit, Effects, WT,
  T3, T5NC and T6 (`SimT.stackMut'`, `topStep`: from the compiler's
  empty owner table a good run released nothing) cover it. Open:
  `bp1` to start at `lentH ++ L` with `ParamsΓL` from `Check`; then the loan case of `stmt1_loanCall` (`TInvN.loanBack`; its panic arm's
  `for x in loans do setVal x none` is `TInvR.markDeadL` (T1Loan): marking the lent owners dead one by one (`killEnv`) ends in
  `TInvR` over `markDead Γ loans`, given that the end live set is the owner table of the dead lenders), stage 3 (`Check` acceptance, `paramRole`
  still rejects a lent handle; the CallProof/T1Call/T5/T7 cases) and
  stage 4 (the translator).
- Iterators over values only: three primitives build an iterator of a
  list, set or map (`iterOf`; a set or map in ascending order,
  R-07-COLL-4, a map by its key-value entries, R-17-MAP-9; a string is
  the `List(CodePoint)` it is, R-03-STRING-1), yield the element it is at or `NONE` (`iterNext`) and
  move it on (`iterAdvance`), so `for x in xs` over a List, Set, Map or
  String is a core program (R-10-LOOP-4) and T1–T7 cover it. An iterator holds the list of what it yields, and binding one
  to `Iterator(T)` checks those elements against `T`, as binding a list
  checks its elements; so the proof layer knows an iterator by the
  interval of its elements (from its collection's contents, or from `T`
  for a parameter, a `String`'s being values of `CodePoint`), proves that
  check, and proves the binding of a range element (T7). The translation advances the
  hidden iterator by a loan, as R-10-LOOP-4 does: a generated
  `next'N(mutable it, mutable item)` whose body is `item = iterNext(it)`,
  `it = iterAdvance(it)` (a core loan is a statement, so the element
  comes back through a second lent variable). `Check`'s loop rule is
  R-00-MUTABLE-20 exactly: a loan outside every `try` leaves its
  variable live when the call returns, and a panic of the call leaves
  the loop; a variable lent inside a `try` in the body is
  dead at the loop's head exactly when it may be dead at a loop-back
  (the body's end or a `next`), and after the loop when it may be dead
  at the head or at an `exit` (`loopHead`, `loopExit`: a fixpoint over
  the body along `Check`'s own rules, checked at every loop-back and
  `exit`). Iterating a `Releasable` collection borrows its elements
  (R-10-LOOP-4, R-15-WITH-10, R-15-WITH-17: the lender keeps
  ownership): `Check` declares `decl it := iterOf(src)` over a live
  owner or a borrowed parameter as a borrower of `src` (`declBorrow`),
  rebinds it only by `it = iterAdvance(it)` (`assignBorrow`), lends it
  to borrowed parameters, and while a live borrower lends from `src`
  rejects releasing, moving or passing `src` in transit. T1/T2's owner
  accounting (`TInvB`) admits it: a borrower's handles lie outside the
  frame or in its source's current value, and its source lies deeper in
  `Check`'s environment, so leaving a scope never strands a borrow.
  `case iterNext(it)` over a live borrower `it` of `src` reads its
  scrutinee in argument position and binds its element as a borrower of
  `src` (`caseBorrow`): lent to borrowed parameters, never released,
  moved or copied, and `src` stays unreleased while it borrows. Such a
  binder is not itself an iterator (`binderRoleOk`): `Eval` declares a
  `case` binder untyped. Every other `case` scrutinee carries no handle.
  The element of a borrower iterator exists only as that `case` binder:
  R-10-LOOP-4 introduces it as the loop's element and R-15-WITH-17 lets
  a borrow be passed on only as a further borrow, so the core form of
  `for g in xs` over a `Releasable` list is
  `while true: case iterNext(it) (NONE => exit, g => body); it =
  iterAdvance(it)` (`Examples.forBorrow`). T2, T5 and T7 hold for it as for
every accepted program: the `Deloan` rewrite leaves a borrower untouched
(it is never lent `mutable`), so a borrowing loop is clean and its
rewrite releases the same handles, and the proof layer proves it
(`Examples.forBorrowProg`; `featherweight` counts the generated
borrowing programs proven and checked against the T5 rewrite). `Check` rejects every other
  binding of `iterNext(it)` (a declaration, a `with`, an assignment) and
  a `mutable` loan of a borrower iterator (the general loop's `next'N`),
  which would bind the element in a `plain` binding.

**Classes and `Releasable` classes.** A class translates to a core
record of its fields (private ones included), in declaration order; its
functions and constructors are core functions (a constructor is the
function the parser desugars it into, ending in its construction). A class
declared `Releasable` gets one more field, `rel__h : handle C`, filled at
each construction from the generated gateway `C'acquire`, which the run
oracle answers with a fresh handle; so the class's release obligation is a
handle's, and ownership, transit, exactly-once release and T2 are the
core's own, unchanged. The class's declared `release(x: C)` (R-15-WITH-7)
is the record's release function (`Fn.releases`): its parameters are the
record's fields, `x.f` reads the parameter `f`, `release(x.f)` releases
it, and it releases `rel__h` first (that release step has no action of its
own; the run oracle answers it with a return). `with x: C = e`
(R-15-WITH-1) is the core's `with`, over a construction (the handle owned
by an enclosing `with` that the construction moves in, R-15-WITH-3), a
call of a user function returning the class, a constructor taking
`Releasable` arguments (inlined at the call: each such argument is an
owner moved in, R-07-TEMPLATE-3), or a `List` literal of owners (built by
`append` in transit, R-15-WITH-10); `return` of a construction, of such a
call or of a `with` binding is `move` then `return` (R-15-WITH-4);
`release(x)` of a `with` binding is the core's `release`. The translation
covers these positions; every other position of a `Releasable` value is
`E_CORE_UNSUPPORTED`. The translator emits no borrowing loop over a
`Releasable` collection. A `with [mutable] m: Map(K, C) = Map()` of a
`Releasable` value type is the core's `with` owner of the empty map; a
`mutable` parameter of such a map is a lent owner, and `put_one(mutable m,
…)` is a loan of it; `m = put(m, k, h)` and `m[k] = h` of a `with`
owner `h` are `mapPut`, `m = remove(m, k)` is `mapRelease`, `m = clear(m)`
is `mapClear`, and `with r = merge(m, o, resolve = f)` is `mapMerge m o f`
followed by `r` taking `m` (a `with` whose initialiser is the owner `m`,
R-15-WITH-4). `with t: C = take(mutable m, k) … when NONE` uses
`mapTake` to populate a hidden optional owner and `withMatch` to move
the present value into `t`. An owning `Result` returned by a factory
uses the same `withMatch` step, with a read-only error binding in its
failure arm. A `with` panic handler and mutation of a lent `List` of
owners remain separate Core gaps.

**`try`.** `try … when panic(e)` translates to the core's `try`: a
handler without a `case` is one `others` arm, a `case e is` handler one
arm per `when` (a catalogue group, a payload group by its record name, or
`others`), each binding `e`. A terminal case on the original payload can
follow preceding handler statements, which run in the selected arm. A named
user-group arm reads its payload through a checked optional record. Dispatch
uses the original panic's nominal name. The record view checks the value
against the declared fields and their bounds, and its type cannot carry a
handle or position. The translated arm unwraps a valid view and raises
`ForeignFault` if a malformed Core payload supplies the name without the
corresponding value. `info?` is true for any caught panic (R-15-INFO-1).
An explicit user raise carries its enclosing source function and source line
on the raised event. A handler reading `info.source`, `info.line`, or
`e?` binds a checked event view after dispatch. The saved slot determines
`e?`, including zero-valued word payloads and the reserved address of a
wide payload. Panics during payload construction propagate their own event.
A catalogue raise supplies the empty source and line zero, and its message pointer makes its saved slot present. Re-raising a caught event, first-class `PanicInfo`, and its clock,
stack and suppressed fields remain outside the run translation.
The core catches only resource-class groups and user payloads
(R-15-TRY-1, R-15-TRY-4); the compiled program also catches a logic panic, so the three fixtures that assert it are known deviations
in the corpus sweep.

**Program output.** A program's standard output is the log of its
output gateway calls: the translation turns `Io.print_line(s)`, `s` a
`String`, into a step of the gateway `Io.print_line` (declared by the
translated program), and every gateway step is logged in `St.gwLog`, so
output needs no statement and no state of its own and T1–T7 hold of it
as of any gateway step. `featherweight run` evaluates with `runOracle`
(each `Io.print_line` answers `true`, every other gateway
`ForeignFault`) and prints the logged lines; the corpus sweep compares
them with the fixture's `#@expect-stdout` lines on every run that
returned, unless the translation dropped output (a `say`; the program
then declares the gateway `Io.output_incomplete`). A panicked run's
stdout also holds what the panic sink writes (R-15-FLOOR-3), which is
outside the core, so its output is not compared. `Io.print_line` of a
value of another type, and the other `Io` operations, are not
translated.

**Code points.** A core range carries the closed intervals it excludes
(`Ty.range … except`, R-02-EXCEPT-1), and binding a value in one raises
`RangeOverflow` like a value outside the bounds. So `CodePoint` is the
range `CodePoint 0..0x10FFFF except 0xD800..0xDFFF` (`codePointTy`,
R-02-CODE-2), a run-time `CodePoint'code(n)` is that binding
(R-02-CODE-3), and a glyph subset (`type Digit is "0".."9" except "5"`)
is a range with holes that widens to `CodePoint` (R-02-SUBSET-1). Names
(`Tab as 0x9`) and glyphs (`"A"`) are compile-time spellings of a
number, which the translation resolves like every other constant
(R-02-CODE-1, R-02-GLYPH-*); their static rules (`E_GLYPH`,
`E_GLYPH_NOT_MEMBER`, `E_EXCEPT`) reject source text, which no core
term expresses. The proof layer proves a binding to a range with holes
when the value's interval misses every hole, and knows a string's
element as a value of `codePointTy` (a Lean `Char` is a Unicode scalar
value), so a loop binding a string's code points to `CodePoint` is
proven. `'ordinal`, `succ` and `pred` over a range with holes
(R-02-EXCEPT-2) are not translated.

`try` exhaustiveness (R-15-TRY-3) is in `Check` (`tryCovers`, §6 rule 1),
over the effect analysis whose soundness `Core.Effects.stmt_fx` proves.

**Not claimed by the core:** termination (loops may run forever),
absence of resource panics and user payloads (both are defined
outcomes), and anything inside gateways.

**Constructs outside the run-mode core.** The run-mode translation
(`llvm_compiler/core`, `Translate`) emits a core term for a construct
exactly when the core has a sound meaning for it; every other construct
is rejected with `E_CORE_UNSUPPORTED` and its message names the
construct. The defined outcome of a rejection is that the program runs
compiled, unchanged, and carries no Lean-side outcome: bounded analysis
(R-00-VERIFY-1), never an unsound translation. The rejections are
grouped by reason:

- *Recursive types.* A class whose field has its own type (a linked node)
  and a recursive union are translated as the `named` core type a
  recursive group has (`core/classes.go`, `unionTy`): the reference back
  is the open `named` reference, closed at the type. (`core/loan_test.go`
  runs both in the Lean core.)
- *A closure value.* A nested function that reads a variable of its
  enclosing function and is passed as a function value would need an
  environment record (R-11-NEST-2); calls of such a function and
  lambda-lifted captures are translated, the value form is rejected
  (`funcvalue.go`).
- *Effects under re-execution.* A yield function is translated by
  re-execution (R-11-YIELD-1, R-11-YIELD-12); one whose body reaches a
  gateway would repeat its effects at each element, so it is rejected
  (`an impure yield function`), as is a yield call that is fed to
  another yield function.
- *Two's-complement operations.* `Bits` operations on a type with
  negative values (R-17-BITS-3) have no exact-integer meaning in the
  core; the non-negative forms are translated as generated arithmetic
  helpers (`bit_and`, `bit_or`, `bit_xor`, `shift_left`, `shift_right`,
  `multiply_high`, `multiply_low`, `leading_zeros`).
- *Not correctly rounded.* A float power with an exponent of the base's
  type (R-17-MATH-12) is computed by the platform's `pow`, which the core
  does not model as correctly rounded; the integer-exponent forms
  (`pow`, `powI`) are translated.
- *Float intrinsics.* The `Math` package's `llvm_sqrt`, `llvm_fabs`,
  `llvm_floor` and the other `brava.math_*` intrinsics, and the
  `brava.bitcast_*` pair, bind to hardware or kernel operations for which
  the core's `Prim` catalogue has no primitive; a call of one (directly or
  through a `Math` body that reaches one) is rejected. Each intrinsic is a
  candidate primitive of its own (a core `Prim` plus its evaluation and
  proof rule), added when a program needs its outcome in the core; the
  integer, decimal and `fltPow` arithmetic remain translated.
- *Query steps and their element-bound arguments.* A Query function over a
  built-in collection (`xs.where(score >= 90)`, `xs.min()`, `select`,
  `order_by`, `all`, `take_while`, `reverse`, `to_set`) is the call of the
  Core package's function over the collection (`libraryDecl`). An argument
  that reads the element (`it`, a bare field name, R-09-QUERY-2) is no value
  but a function of the element, which the checker leaves untyped
  (`check/pipeline_elem.go`): it is translated as the closure of a generated
  function over the element (`core/dsl.go`, with `it` and the field names
  typed from the parameter's element type). A closure's environment is a
  literal record (R-11-NEST-2), so an argument that also reads variables of
  its own function is not a value: the callee instance is specialised to it,
  without that parameter and with the variables as leading parameters, and
  each call of the parameter in its body is a call of the generated function
  `fn(variables, element)`. Calls with two capturing arguments remain
  outside that specialization. A chain over a concrete List can bind its
  element with `from(e)` and store a List snapshot of total filter and
  select steps. These steps read the element or its group fields and
  compare checked integers. A stored Iterable participates when its
  stable binding already holds a concrete List. Deferred sources and
  callbacks that can raise or have effects still require cursor support.
- *Integer-to-real conversions.* The core has no primitive that converts a
  run-time integer to a float or a decimal, so arithmetic that mixes a run-time
  integer with a real (`2 * speed` with a run-time integer, a decimal times a
  run-time integer), a conversion to a real type of a run-time integer or of
  a differently formatted value, and a conversion between two float types of
  one format that are not subtypes of each other are rejected, as is
  `Math.round(x, Math.TowardZero)` of a decimal or a real to an integer (the
  rounding to a `delta` type is translated, `roundCall`); literals,
  values of one format and widened decimals are translated. A real power
  with an exponent of the base's type is not correctly rounded in the core and
  is rejected (R-17-MATH-12). Each is a candidate primitive, added with its
  proof rules when a program needs it. Pinned by
  `cmd/bravac/emit_core_pins_test.go`.
- *Runtime-resident classes and overload by checker choice.* A class the unit does
  not declare (the panic machinery's `SinkHandle` returned by `register`), a
  `Releasable` class with no declared `release` (the concurrency gateway's
  `TaskScope`), a `Set` or `Map` keyed by a class with no core order, and a call
  the checker resolved to another overload than the one the translation reaches
  by name (`occurs_at`, `padding` of the String operations) are rejected; each
  is pinned in `cmd/bravac/emit_core_pins_test.go`.
- *Contract functions in generic instances.* `describe(v: T: Vehicle)` calls
  the contract's functions (`Vehicles.name(v)`); each instance has a concrete
  class, so the call is the direct call of the function with a body whose first
  parameter is that class (`core/contract_call.go`, as the lowerer's
  `contractImpl`). Run in Lean by `TestEmitCoreContractCallInInstanceRunsInLean`.
  A value whose parameter is declared with the contract type itself
  (`describe(v: Vehicle)`) has no per-call dispatch in the core, and the call
  is rejected. The f-string `<unknown>` units that remain (R-06-HASH-6)
  interpolate the result of a `Set` keyed by a class, so they report the
  construct they cascade from.
- *`mutable` List of Releasable elements.* The core lends a Releasable Map owner to a
  `mutable` parameter (R-15-WITH-16) but has no owner for a List of handles, so a function with
  a `mutable List(R)` parameter of a Releasable class `R` is rejected (R-15-WITH-12/
  run_p6_element_release_panics). Pinned by `cmd/bravac/emit_core_pins_test.go`.
- *Run budget.* The Lean interpreter runs a translated unit with a step budget
  (fuel). A unit whose own loop is longer than the budget (R-00-PERF-4/
  run_10m_drop_memory_cap, R-00-PERF-6/run_p8_fstring_loop_memory_cap: ten
  million iterations) translates and checks but ends `outOfFuel`, the
  interpreter's defined outcome for a run that does not finish within its
  budget; the compiled program runs it. Two more units are of this kind (R-00-PERF-3/run_append_alias_after_loop_linear, R-17-LIST-14/run_append_linear_memory_cap: appends in a loop sized to prove linear time).
- *Streams in `for`.* A directly consumed lazy Query stream such as
  `for v in xs.select(it + 1)` can still reach the bounded rejection in
  `cmd/bravac/emit_core_pins_test.go`. A `for` can restart traversal from
  an Iterable binding with a supported cursor or concrete List snapshot.
  Supported `to_list` terminals also provide a concrete collection.
- *Host constants.* The target's `Platform` constants (`PATH_SEPARATOR`,
  `LINE_ENDING`, `ENDIAN`) and the system manifest's limits
  (`SYSTEM_SERVICE_QUANTA_LIMIT`, `DEFAULT_MAX_*`) are values of the host the
  program is built for, not of the program, so the core run rejects them.
- *Enumeration subset types.* `type Workday is Day subset (...)` and the
  `Discrete` operations over it (`val`, `try_val`, `ordinal`) are rejected; the
  full enumeration's operations are translated.
- *Generic calls fixed by flow.* A call such as `count(xs.reverse())` whose type
  argument only the checker's flow of an untyped Query chain fixes is rejected
  with "type arguments are not fixed by its arguments".
- *Interpolated values.* An f-string interpolates a String, a code point, an
  integer, a Boolean, an enumeration, a decimal, a float, and a group,
  collection or sequence by its `Formattable` text (R-17-FORMAT-1..5); class
  value by the `to_string` the unit declares for it; a class with none has
  no default text in the core and is rejected, as is any other type
  (the translation reports the type it cannot format). Pinned by
  `TestEmitCoreRejectsClassFString`.
- *Case choices and text parsing.* A `when` choice is a compile-time value
  (R-10-CASE-7: a literal, a constant or a member), so the checker rejects a
  variable (`E_CASE_CHOICE_NOT_STATIC`) and the translation meets only
  constants, which it reads as their value. For a concrete enumeration,
  `Discrete.parse` and `try_parse` compare against the declared member names
  and return the matching literal. A miss raises `AssertError` in `parse`
  or returns `Err("unrecognised value")` in `try_parse`. For signed
  64-bit ranges, both operations use a generated scan of the optional
  ASCII minus and digits. The scan stops at a prefix outside the bound
  on its side of zero and checks the final value against both bounds.
- *Calls with several answers.* A slot (`is separate` / `is external`) call is one
  gateway step with one answer (§7), so a slot with several results, and a
  `with` binding of several results (the concurrency gateways' `channel`,
  `TaskScope`), have no core form; concurrency is gateway-side and the core
  is single-task. A call that both lends a `mutable` argument and answers a
  value inside an expression has no core form either: the core's loan call is
  a statement with no result (a loan call as a statement is translated).
- *Computed keys.* A `Map` literal with a computed key has the
  `DuplicateKey` panic of R-07-LIT-13 and the core has no primitive for
  it; a literal key is translated.
- *Collection forms with no core primitive.* These are generated functions
  over the core's ordered iterator (`core/library.go`), each a plain scan
  with the library's own result: a subscript store through any chain of
  subscripts (`xss[i][j] = v`, `m[k] = v`, `ms[i][k] = v`) rebuilds each
  level (`update` of a List, `insert` of a Map; `m[k] = v` is `put`). A
  bounded Map checks the result's count before storing it, so replacing
  a key at capacity succeeds and inserting a new key raises `RangeOverflow`
  (R-17-BOUNDED-3). The key-range `slice(c, lo, hi)` of a Set or Map keeps the keys with
  `lo <= k <= hi` (the core order of a `keyOrdered` key is the declared
  one); `for i in xs'range` is the integer loop `1..count(xs)` (with
  `step`); `take(mutable m, k)` of a plain Map binds `get(m, k)` and
  removes the entry; `merge(a, b, resolve = f)` is the scan of `b` that
  puts `f(key, a[key], b[key])` at a key of both; `contains` and
  `index_of` of a List, a String included, or of optionals, compare
  with the core's structural `eq`. A handler's payload variable
  (`when panic(e)`) cannot be read in the core (the binder is bound
  dead, Lean `Catch.known`), so `e?` and `e.field` stay rejected. The
  optional conversion `T'try(x)` is a generated function that compares x
  with T's range and converts the rest: an integer to an integer range, a
  `delta` or a `digits` type (the least and greatest integer T holds, then
  the exact conversion `T(n)`), a Boolean to an integer range, a code point
  to a glyph subset (its bounds and holes), a float to another float of its
  format and a decimal to another decimal of its scale. `C(from old, f = v)`
  of a class is the record with `old`'s value for each field the template
  constructor leaves unassigned, and `a < b` of a class that gives
  `order_key` compares the keys (R-06-HASH-4).
- *Host gateways.* A call of a function declared `is separate` or
  `is external` (arguments, environment, input, a device, a clock) takes its
  answer from outside the program. The core models it as one step of a named
  gateway `Package.function` (declared in the program's `gateways`), whose
  answer is the oracle's: a value of the declared result type, or
  `ForeignFault`. The oracle is the trusted base for the host and is never
  proved: the theorems T1-T7 hold for every oracle (T3 is relative to it), so
  a call of `Clock.now`, `Env.os_env` or `Process.has_process_id` is translated,
  and a run says what the program does for the oracle it is given. The
  `featherweight run` oracle (`Main.runOracle`) answers `true` to
  `Io.print_line`, a fresh handle to a `'acquire` gateway, and `ForeignFault`
  to every other name; the output a run prints is therefore the program's up
  to its first host answer. A gateway with several results (a channel's
  `receive`) has no core form yet.
- *The `Parse` package.* Every `Parser(T)` is one node layout, so the core
  has one record `Parser(Match)` (recursive through its `kids` list and its
  `thunk` field: `Ty.closeRefs` closes the open reference under a function
  type), and a `brava.as_word` conversion between the layouts (`as_match`,
  `as_typed`, `as_source`, `as_built`) is its first argument. A parser bound
  where a `BuiltParser` is expected is wrapped in one (`prebuilt`). The
  machine word that names a closure (`thunk_word`, a lazy node's identity)
  is the one gateway step `Parse.thunk_word`: the oracle's answer, a function
  of the closure value, which assumes nothing beyond its declared range
  (`featherweight run` answers a number derived from the closure).
- *The typed surface of `Parse`.* `ParsedValue` ("one machine word of any
  type") is one recursive-group union per program, `named ParsedValue`,
  with a member for each shape the program moves through a parser: `n` (a
  Boolean, no value), `l` (a List of `ParsedValue`), `m` (a `Match`) and `t1`,
  `t2`, ... one per other `T` (a number, a String, a record). The members
  are registered as the translation meets a `T`; the group is completed when
  the program is written. Each `T` has a generated injection
  (`pv'in'<T>`) and projection (`pv'out'<T>`), the projection an exhaustive
  `case` whose other arms are the unreachable `'ended` panic (the value of a
  parser of `T` is always the member of `T`: a mismatch is the defined panic,
  not a stuck state); a `List(U)` is the `l` member converted element by
  element. `find`, `find_after`, `find_all` and `parse` call Parse's own
  `typed_find`, `typed_find_after`, `typed_find_all` and `typed_parse`
  bodies and convert the result (`first'T`, `all'T`, `result'T`); `map` and
  the function forms of `replace_first` / `replace_all` hand the typed body
  the named function wrapped in a generated closure over `ParsedValue` with an
  empty environment (a closure's environment is a literal record,
  R-11-NEST-2), so the function is a named function of the program, with no
  capture. `member_of(G)` and `boundary_of(G)` (a type argument has no
  run-time value) translate at the call to `glyph_set` /
  `glyph_boundary` over the intervals of G, which the compiler knows. The
  Parser `&` is `sequence_of`. A `Result(T, E)` of a generic function is the
  union of `Ok` and `Err` of its instance, the type arguments substituted
  through the contract's cases.
- *The host's float instructions (`Hardware.*`).* The `Math` intrinsics that are
  the host's own instructions (`llvm_sqrt`, `llvm_fabs`, `llvm_floor`,
  `llvm_ceil`, `llvm_trunc`, `llvm_round`, `llvm_fma`, `llvm_minnum`,
  `llvm_maxnum`, and the bitcasts `f64_to_bits` / `bits_to_f64`) have no core
  primitive: each call is one gateway step `Hardware.<intrinsic>` (for
  example `Hardware.math_sqrt`) declared with the intrinsic's signature. They
  are the premises the table in `Hardware.lean` (`hardwareGateways`) lists, each
  with what its answer is assumed to compute (the correctly rounded root,
  the 64 bits of the float, ...); no Lean axiom is added, because every
  theorem is stated for every oracle and the guard (`guardOracle`)
  refuses an answer outside the declared result type (a NaN, an
  infinity or `-0.0` for a `Real64`, an integer outside `0..2^64-1` for a
  `BitPattern`). `featherweight run` answers by Lean's `Float`, the machine's
  own instruction (`hwAnswer`). A float passed where the other binary format
  is expected (a `Coord` of six digits to the `Real64` parameter of
  `Math.sqrt`) has no core conversion between binary32 and binary64 and is
  reported.
- *Fixed-width Hardware integer operations.* A bodied gateway can use
  the named word operations through generated Core functions. Their
  unsigned words are exact integers reduced modulo `2^width`; signed
  results read the resulting bit pattern by subtracting `2^width` when
  its sign bit is set. Shifts, rotations, and bit positions reduce the
  count modulo `width`. The zero word has `width` leading and trailing
  zeros. Explicit `Hardware.Uint64` conversions bind the exact integer
  in `0..2^64-1` and raise `RangeOverflow` outside that range. For
  `Hardware.Uint64`, the `+`, `-`, and `*` operators call the same Core
  functions as `wrap_add`, `wrap_sub`, and `wrap_mul`.
- *A gateway's own functions (`Gateway.f`).* A gateway declared in the unit has two kinds of
  function. A bodied one is a function of the program named `Gateway.f` and is
  translated as any function. An `is external` binding is one gateway step
  `Gateway.f`, declared with the binding's signature and the
  names of its parameters: the answer is the oracle's, and the binding's
  `ensure` (R-16-EXT-2) is part of the declaration, with `f'result` read as
  `result`. The guard (`guardOracle`) refuses an answer that is not a value of the result type
  and one that breaks the `ensure` (`ensureOk`: each clause evaluated with the arguments and
  the answer bound, a clause that is stuck, panics or is not `true` counts as broken), a
  `ForeignFault` as R-16-EXT-2 states. Every theorem is stated for every oracle, so it holds
  of every answer the guard lets through; the prover assumes nothing about the `ensure`.
  The results of a binding with several are one record `Ret'Gateway.f` of `r1`, `r2`, ...,
  destructured as a user function's.
- *Recursive type groups.* Types that refer to each other through their fields (a class
  `HtmlElement` holding a `List(Node)` of a union whose case holds the class) are one
  group. Every way into the cycle writes the same term: the type built outermost writes the
  group of all members, ordered by name, and each member is `named n group` of that one
  group, so the nominal `fits` of two members compares equal terms wherever the value came
  from (`recBuild`).
- *Narrowing through chains.* `if a? and b? and c ... else E` is a case on `a` whose `some`
  arm is a case on `b` (and so on), `E` at every way out; `elsif x? ...` is an `if` of its own
  inside the `else`; `if not a? or not b? or C <return | panic | exit | next>` is the same
  chain with the body at every way out and the rest of the block in the innermost arm.
- *Catalogue raise (`Stmt.raise g`).* `panic Panic.G()` of a catalogue group `G` with no
  argument (a resource group, or a logic group the source names explicitly) is the core
  statement `raise g`: evaluation throws `panic (runtime g)`, `Fx` lists `g` as the statement's
  panic group, `Check` types it as an abrupt statement, and the proof accepts it for every
  group that is not a logic group (a resource raise is admitted wherever the effect set admits
  the group); a raise of a logic group is `unproven` (R-00-VERIFY-5), the unreachability
  obligation. It is a statement of its own so that the `'ended` record-name convention (which
  names one group, AllocationFailure) is not extended: `panic Panic.AllocationFailure()` of
  `repeat`, `pad_left` and `pad_right` (R-03-OPS_BOUND-1) and the DuplicateKey of a Map
  literal use it.
- *`get` of a collection of optionals.* In run mode, `get` of a `List(@U)` or
  `Map(K, @U)` returns the element's own `@U`. A missing position or key
  and a present NONE both yield NONE (R-08-MAP_OPT-1, -3). The generated `getflat'`
  function checks a List's bounds before indexing. For a Map, the existing core
  lookup temporarily wraps its optional element in another option. A `case`
  unwraps the outer option before returning. `contains_key` still distinguishes
  absence from an entry whose value is NONE. Values added by `prepend` or
  `insert` to a List of optionals are promoted where needed.
- *Operator functions, host constants, qualified enumeration members.* `a + b`, `a - b`, `a * b` on a
  class or group is a call of its operator function (R-01-OP_OVERLOAD-1: the one whose parameters match
  the operands, found in the unit or in a library unit), and `a < b` on a class is `order_key(a) <
  order_key(b)` where the key function lives in a library unit (Clock's Duration). A package constant with
  no initialiser (`Platform.OS`, `Platform.PATH_SEPARATOR`) is the answer of the gateway of its name, so
  the proofs hold for every value the host could supply; `featherweight run` answers the Windows x86-64
  values the corpus was recorded on. `Math.HalfEven` is the enumeration member named through its package.
  A Range bound to a `List(T)` parameter fixes `T` to its element type, and a Range bound to a Set is its
  elements (`rset'`).
- *Signed Bits operations, `round` of a decimal, `fixed`.* A signed range uses the
  smallest two's-complement width that holds both bounds (R-02-ATTR-13).
  `bit_and`, `bit_or` and `bit_xor` reduce the operands modulo the word,
  run the digit loop, and interpret the result's sign bit. `bit_not` is
  `-1 - a`. A signed shift checks the count in `0..T'bits - 1`.
  `shift_right` takes the floor of the quotient. `shift_left` binds the
  exact product to the operand's range before returning it, so an overflow
  raises `RangeOverflow` even when the caller converts to a wider range. `round(x, mode)` of a decimal to an `Integral` is the primitive `Prim.decInt places mode`
  (`u / 10^places` rounded exactly, T1 proved; the proof layer abstracts it by `top`); a mode held in a
  value is a generated function with one arm per member of `Rounding`. `fixed(x, places, mode)` of a
  decimal with a literal `places` is `roundDiv` by one then `text` (no decimal point for 0 places).
  For `digits`, the existing hardware bitcast exposes the finite value's binary representation.
  Core integers scale the exact significand by the requested power of ten, round its quotient by
  the binary denominator in the named mode, and then write and pad the digits.
  Positional integer and delta calls with run-time places or rounding mode use
  the same exact quotient and padding. The delta path recovers the scaled
  integer before choosing a divisor, retaining the full declared precision.
- *Classes sorted by `order_key`; collection constructors left to their context.* `sort` of a List of a
  class with an `order_key` is the generated stable insertion sort, comparing the keys (`fieldLess`).
  A `List(...)` or `Set(...)` the checker types with no element type (the right operand of `==`, an
  argument of a generic slot, an element-typed constructor) takes the element type of its arguments, or
  the type of the other operand or of the parameter it is bound to.
- *Default host answers in `featherweight run`.* Every gateway the oracle does not answer by a fixed rule
  (`Io.print_line`, `Parse.thunk_word`, `Hardware.*`, `'acquire`, release) answers the default value of
  its declared result type (`hostDefault` in Main.lean): `TRUE` for a boolean, the least non-negative number
  of a range, the first member of an enumeration or union, an empty collection, `NONE`, each field of a
  record by the same rule; a type with no such value (a handle, a function) is still a foreign fault.
  `guardOracle` refuses any answer outside the declared type or its `ensure`, so the default is one of
  the answers the theorems quantify over. A fixture whose stdout does not depend on a host answer (a task
  started and joined, a channel opened and written) now matches under `run`. A fixture whose stdout is
  fixed by host behaviour the program does not state (a deadlock between tasks, a task that panics and
  the join that re-raises it, a closed channel's `ChannelClosed`, the order two tasks print in, a refused
  `try_send`, a platform fault) is not reproduced: the oracle cannot run a task body, and a channel
  handle is dropped from its gateway steps, so no answer is a function of the call alone. Those units end
  in the default answers' run, and their expected stdout is the host's.
- *Projected List ordering.* The run translation decorates
  each List element with its projected key, then uses a strict comparison
  during stable insertion sort. Each pass evaluates its keys once. It
  applies chained priorities from last to first, matching the native
  stable passes (R-17-QUERY-13, R-17-QUERY-14). List ordering can consume
  a bounded List or a List field through its snapshot. This model covers
  the ordering operation. Other streamed Query producers still need a
  lazy Core representation.
- *Range values.* A `Range(T)` value (R-09-RANGE-1) is the core record `Range(T)` of two
  fields `lo` and `hi`. For integer and code point ranges the fields are `Integral`
  because an empty range can keep bounds outside `T` (R-09-RANGE-9). `a..b` builds the record; `'first`, `'last`,
  `T'range` and `xs'range` read or build it; `count`, `in`, the text `lo..hi` and the binding to a
  range of another element type or to a List are generated functions (`rcount'`, `rin'`, `rtext'`,
  `rconv'`, `rlist'`). The count past 2^63 - 1 raises `rangeOverflow`; the conversion checks the
  bounds of a non-empty range against the target element type and binds an empty range whatever
  its bounds. `==` is the record equality. Ordinary enumeration ranges use the same record with
  bounded declaration-order ranks. Generated functions map each enumeration member to its rank
  and map the rank back to the member. Endpoints, formatting and collection materialization use
  the reverse mapping. The stored range is evaluated once before iteration. Enumeration subsets
  and Boolean ranges still need translation.
- *Generic slots and the task steps.* A generic `is external` slot is instantiated
  per call: the type arguments come from the call (or from the unit instance of a bare `Task()`),
  the gateway name is deduplicated by signature (`name__2`), and a result of several values is the
  record `Ret'<name>'<hash>` the host answers, destructured by field. A resource-holding
  argument (a releasable) is a plain identifier and is dropped from the gateway step: the owner's
  `with` still releases it. `with a: A, b: B = slot()` is one step with a `boolean` answer and one
  `C'acquire` handle per target. `Task.start` and `Task.detach` are one gateway step each, `f`
  being a named function omitted from the arguments; `Task.join` answers `boolean` or the result
  record; `Task()` is the instance `Task(Unit)`. Generic Releasable classes with an external
  `release` (Sender, Receiver) set `extRelease` per instantiation. Every answer is an oracle answer
  (assumed malicious), so the proofs hold for each.
- *Float format conversion (`Prim.fconv to`).* A float held in the other binary format is
  converted by one primitive: to the format it has or to binary64 the bits are the same (a
  binary32 value is held as the binary64 bits of its value, so a widening is exact,
  R-02-FLOAT-CONV-1); to binary32 the value is rounded once to nearest even (`fltConv`), a NaN
  staying the canonical NaN. The result is a float of the target format with no range, so the
  binding that follows checks the type's range (RangeOverflow). The translation inserts it where
  a float of another format, or of a `digits` type where the library's `Real` is written, is
  passed or bound (`exprAs`), at `T(x)` of a float of another type (the generated function
  `fconv'S'T`, whose return is the range check), at a library function written over `Real` called
  at a `digits` type T (its Real64 result is converted back to T, `libRealResult`), and in
  `T'try(x)` of a float of the other format (compared in the argument's format, then converted).
  The proof abstracts the result by `top`.
- *Map literal with computed or repeated keys.* `Map(k1 = v1, ...)` whose keys are not all
  distinct literals is one generated function `mapLit'n'hash` of its keys and values: an empty
  map, then for each entry `if contains(m, ki) then raise duplicateKey`, `insert`. `m.at(keys)`
  (R-09-IDX-13) is the generated function `mapAt'hash` that appends `m[k]` for each key.
- *Field-path guards.* A guard on an optional field of a local (R-08-CHECK-6) becomes a
  case on the field read. The dotted path, including any intermediate members, is the
  narrowing key. In the `some` arm the path reads the binder as its payload type, including
  when it is formatted, converted, or compared. An `exit when not cur.next?` can guard the
  right-hand side of a subsequent direct assignment to `cur`; the binding ends before the
  statements after that assignment.
- *`with` of several results.* `with a: A, b: B = f()` of a slot (an `is external` function with
  no body returning opaque Releasable classes) is one gateway step whose answer is unused, with
  one `C'acquire` handle per target; the owners nest in target order, so they release in reverse
  (R-15-WITH-31). The generic classes `Sender(T)` / `Receiver(T)` need generic-class
  monomorphisation first.
- *Stepped range loops.* A loop over an ordinary enumeration with a
  nonzero literal step evaluates its bounds once and advances a counter
  in declaration order (R-10-STEP-4). Generated conversions bind each
  counter value as the corresponding enum member. The counter advances
  before the body, so `next` resumes at the next member. A counted integer
  loop performs its end test and increment before taking `next`
  (R-10-NEXT-2).
- *Effects of the lowered `for`.* The unreachable arm of a `for` over a
  collection (the iterator ended before its count) is a `panic` naming the
  record `'ended`. It signals the resource panic `AllocationFailure`
  (the collection could not supply the element), which every call may raise
  (R-15-CAT-4), so it adds no effect to the function: a function that holds a
  `for` fits a closure type that says `panics none` (R-11-FNTYPE-2), as the
  source does. A bare payload `panic` would make the function `panics other`.
- *Collections with no core order.* A Query function over a `List` is
  instantiated at its element type; over a value of a user class that
  implements `Iterable` it reads the list of what the class's `iterator`
  generator yields; over a `Set` or a `Map` with an ordered key it reads
  the elements (the entries, for a `Map`) as the `List` of them in
  ascending key order (R-07-COLL-4), by a generated conversion. Over a `Map`
  or `Set` whose key has no core order it is rejected.
- *Calls that lend a `mutable` argument and answer a value.* The core's
  loan call is a statement that drops the callee's value. A call whose
  value is used and that is the first thing a declaration, a binding or a
  `return` evaluates (`top: Score = dequeue(mutable queue)`, also under a
  member access, a subscript or a left operand) runs through the
  value-returning copy of its callee (`f'loan`, `core/loan.go`): the lent
  parameters are taken by value, each `return e` answers
  `{r: e, m<i>: final value}`, and the call site copies the finals back in
  parameter order. The copy checks `require` at its head and does not check
  `ensure` (a static contract). A call of this kind that follows another
  operand is rejected, since hoisting it would reorder evaluation.
- *The contract type `Iterable(T)`.* A Map bound to
  `Iterable(KeyValue(K, V))` carries the Map snapshot. Each `for` creates
  a fresh ordered iterator over that snapshot and constructs a KeyValue
  record for each entry it visits (R-06-ITER-2, R-07-COLL-4).
  Other producers in contract-typed slots are rejected until Core can
  carry their computation. Collecting the complete sequence would prevent
  a consumer from taking a finite prefix of an unbounded producer. A
  direct `for` over a generator call or a class with a yield method
  requests elements individually. The class receiver is evaluated before
  the first request. Exiting the loop leaves the rest of the generator
  untouched (R-11-YIELD-12).
- *The Parse package.* Its `Parser(T)` is one node layout that the package
  reads as every `Parser(T)` through machine words (`brava.as_word`: `as_match`,
  `as_typed`, `as_source`, the thunk words). The typed core has no
  reinterpretation of a value as another type, so a call of a function of
  the Parse package (and so a program that builds or runs a parser) is
  rejected; pinned by `emit_core_pins_test.go`. A recursive class (such as
  the node tree of that layout) is itself translated as a `named` type, as a
  recursive group is.
- *BoundedPriorityQueue.* The core's `PriorityQueue` instance is
  unbounded; the capacity bound of `enqueue` has no core form, so a
  BoundedPriorityQueue is rejected (pinned by `emit_core_pins_test.go`).

Each rejection is pinned by a Go test (`core/run_reject_test.go` and the
rejecting cases of `core/translate_test.go`); the constructs that are
still unsupported only because their translation is not written yet are
tracked by a sweep of the corpus, not by this list.

**Plan**, Lean first. The core is
written once, in Lean 4, and that one definition is both the reference
interpreter that runs programs and the object the proofs are about, so
the interpreter cannot drift from the proved semantics. It does not
wait for the compiler: core programs are written directly, as terms or
in a small S-expression syntax the Lean program parses. Cheapest checks
first:

1. Write the core in Lean as an executable reference interpreter — one
   function per evaluation rule and per checking rule, each reading
   like the prose above and citing the spec rule IDs it implements.
2. Random testing of the core: generate well-typed core programs and
   check T1–T3 and T7 on every run (no stuck states, every handle
   released once, identical outcomes on repeated runs, no logic panic
   in a program the proof layer accepts). Most design errors surface
   here (Klein et al., "Run Your Research", 2012).
3. Mechanised proof in Lean: T1 and T7, then T2, then T4 and T6
   (short), and T5 last, as a refinement against a model of the
   in-place implementation. Lean is qualification tooling, outside the
   "no C" rule for shipped artefacts.
4. Connect the compiler: once `bravac` follows the current spec, it
   emits core terms; translate the conformance suite into the core and
   compare the interpreter's results with the expected outputs.
5. Differential testing of the compiler against the reference
   interpreter on generated programs; any difference is a compiler or
   specification bug, filed as a defect.
6. Test T5 directly: run the suite with loans rewritten and `mutable`
   deleted, and compare outputs.

Stages 1–3 need only Lean; stages 4–6 need the compiler and fit the
existing conformance suite and defect tracking. **First milestone:**
the Lean core running hand-written core programs, with random testing
of T1, T2 and T7.


## 9. Why a core, and why this one

**Why translation rather than a semantics for every feature.** A
semantics for the full language would have to be written, and proved
sound, for `for`, generators, queries, defaults, f-strings and
every later convenience. Translation pays that cost once, for a handful
of constructs; each convenience then costs one translation rule, tested
by running both forms. It also disciplines the language: a proposed
feature that cannot be translated into the core is a new core construct
and must justify itself as one.

**Why values only.** Every Brava decision of October 2026 that removed
hidden state — exact integers, one zero, ordered keys, iterators
advanced by loan, downward-only nested functions, no package-level
variables, function values with no `method_address` — removed
something the core would otherwise have had to model as a location.
What remains with identity is the `Releasable` handle alone, and it is
tracked by an owner table rather than a heap. That is why T4 is a
short induction instead of a separation-logic argument.

**Why the owner count, not a borrow checker.** Only handles have
owners, and an owner is a binding, a field or an element. A per-path
count of owners — the analysis already used for definite assignment —
is enough for T2. A general borrow checker would buy aliasing control
for data that, in Brava, is immutable and cannot alias observably.

## 10. Checked certificates and translation validation

The two ledger rows that remove the largest trusted components are designed in their own chapters: [chapter 32](32_prover_certificates.md) (the Lean analysis `provenProgram` re-checks every unit's proof-mode term on every compile, so the Go prover is not trusted) and [chapter 33](33_translation_validation.md) (a Lean-proved checker accepts the emitted LLVM IR against the core term, through the OIR). Both reuse T1 to T7 as stated in §8 and add no theorem about the interpreter.
