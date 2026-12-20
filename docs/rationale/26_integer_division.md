# 26. Integer division and remainder

Integer quotient and remainder in Brava are named functions with one
fully specified semantics: `Math.quotient(a, b)` and
`Math.remainder(a, b)`, Euclidean, both panicking `DivisionByZero`
on a zero divisor (§17.4). The `/` operator denotes real division
only — on `digits` and `delta` operands — and applying it to integer
or range operands is a compile error whose message names the
replacement functions (§1.5.2). The spellings `div`, `mod`, and `rem`
are removed keywords: tokenised, rejected, and diagnosed with a
pointer to `Math.quotient` / `Math.remainder` (§1.6).

This chapter explains why the most familiar arithmetic notation in
programming was the one Brava declined to inherit.


## 1. The problem: one symbol, several functions

Integer division carries two hazards that are independent of each
other, and mainstream notation hides both.

**Hazard one: silent truncation.** In the C lineage, `/` denotes two
different mathematical functions — exact division and truncated
division — and the operand types select between them silently. The
symbol looks like school division; the type checker decides whether
it is. `(a + b) / 2` on integers is fine; `count / total * 100` is
zero for every `count < total`, and nothing at the call site warns
the reader. The bug class is old, well documented, and still
routinely shipped, because the hazard is invisible precisely where
it occurs.

**Hazard two: the industry disagrees about negative operands.** When
either operand is negative there are three established conventions,
and the major languages split across them:

| Convention | Quotient rounds | Remainder sign | Found in |
|---|---|---|---|
| Truncating (T) | toward zero | sign of dividend | C99, C++, Go, Rust, Java, C#; Ada `/` + `rem`; Haskell `quot`/`rem` |
| Flooring (F) | toward −∞ | sign of divisor | Python, Ruby; Ada `mod`; Haskell `div`/`mod` |
| Euclidean (E) | so the remainder is non-negative | always `0..|b|-1` | Scheme R6RS `div`/`mod`; **Brava** |

Concretely, for the four sign combinations of `(±7, ±2)`:

| `a, b` | T quotient, remainder | F quotient, remainder | E quotient, remainder |
|---|---|---|---|
| `7, 2`   | `3, 1`   | `3, 1`   | `3, 1` |
| `-7, 2`  | `-3, -1` | `-4, 1`  | `-4, 1` |
| `7, -2`  | `-3, 1`  | `-4, -1` | `-3, 1` |
| `-7, -2` | `3, -1`  | `3, -1`  | `4, 1` |

The same source text `a % b` or `a mod b` therefore denotes a
different function depending on which language it appears in — and a
programmer reads it with whichever convention their formative
language installed. The canonical resulting bug is the negative ring
index: `x % n` as a hash bucket or circular-buffer offset is correct
in Python, and wrong for negative `x` in the entire C family, where
it yields a negative remainder. The standard repair idiom,
`((x % n) + n) % n`, is a tax paid at every such site for the wrong
default.

Two languages tried to resolve the ambiguity by offering both
conventions — Ada (`rem` and `mod`) and Haskell (`quot`/`rem` and
`div`/`mod`). The result is that every call site re-poses the
question, and few programmers can state the difference from memory.
Offering both is choosing neither.


## 2. The chosen solution

Brava separates the two hazards and addresses each by construction.

**Truncation cannot be silent, because `/` has one meaning.** `/` is
true division on real types, full stop. There is no operand-type
dispatch to a second, truncating function. Where truncation is
intended, the programmer writes the function that performs it.

**The convention cannot be misread, because it is named and
contracted.** The two functions live in package `Math` with their
semantics in the signature (§17.4):

```brava
# Integer quotient and remainder (Euclidean).
# `quotient(a, b)` is the unique integer Q such that
# a = Q * b + R with R in 0..|b|-1.
function quotient(a: T: Discrete, b: T) return T
    require b <> 0
    ensure  a == result * b + remainder(a, b)

function remainder(a: T: Discrete, b: T) return T
    require b <> 0
    ensure  result >= 0 and result < abs(b)
```

**Every wrong spelling fails loudly and points to the right one.** A
programmer arriving from any language will type one of three things,
and each is a directed compile-time error:

- `a / b` on integers — `E_TYPE`, naming `Math.quotient` and
  `Math.remainder` (§1.5.2).
- `a mod b`, `a div b`, `a rem b` — removed-keyword rejection naming
  the replacements (§1.6).
- `a % b` — `%` has no operator parse at all.

This is the property that matters: in Brava it is not possible to
*accidentally* compute the wrong division. Every path either states
the contract or does not compile. The familiarity cost is one
compile error per arriving programmer, paid once; the alternative —
inheriting `/` — is a hazard paid for the lifetime of every program.


## 3. Why Euclidean

Among the three conventions, Euclidean division is the definition
from number theory: for `b <> 0` there exist unique `Q` and `R` with
`a = Q*b + R` and `0 <= R < |b|`. That uniqueness clause is the whole
specification — no case analysis on signs. Three consequences follow.

**The remainder is always a valid offset.** Ring buffers, hash
buckets, calendar and clock arithmetic, and base conversion all want
a result in `0..n-1`. Euclidean remainder delivers it for every sign
of every operand; the `((x % n) + n) % n` idiom has nothing left to
repair.

**The algebra holds unconditionally.** `remainder(a, b)` depends only
on the residue class of `a` modulo `|b|`:

- `remainder(a + k*b, b) == remainder(a, b)` for every `k` —
  truncating division breaks this (in C, `(-1) % 3 == -1` while
  `2 % 3 == 2`, though −1 ≡ 2 (mod 3)).
- `remainder(a, b) == remainder(a, -b)` — flooring division breaks
  this (in Python, `7 % 2 == 1` but `7 % -2 == -1`).

Euclidean is the only convention satisfying both, which is why
Boute's comparative study of the definitions (TOPLAS, 1992)
recommends it.

**The contract is the simplest of the three.** Brava can write
`ensure remainder'result >= 0 and remainder'result < abs(b)` with no reference to operand
signs. The flooring contract needs the divisor's sign; the truncating
contract needs the dividend's. When one definition's postcondition is
a one-liner and its rivals' need case analysis, that is evidence
about which one is primitive.

For positive divisors — the overwhelmingly common case — Euclidean
and flooring quotients coincide, so programmers arriving from Python
get exactly the behaviour they expect. The conventions differ only
for negative divisors, where the Euclidean remainder is the only one
whose meaning does not change.


## 4. Why named functions rather than an operator

The deeper rule, applied uniformly across Brava: **operator symbols
are reserved for operations whose meaning is industry-invariant;
operations whose semantics the industry contests get names, and the
name carries the contract.** `+`, `-`, `*`, the comparisons, and real
`/` mean the same thing to every arriving programmer. Integer
division does not — §1's table is the proof — so it gets a name. The
same rule moved the bit operations into package `Bits` (§17.4a),
whose shift and mask semantics are equally contested across
languages.

The specific arguments, in order of weight:

**A symbol cannot carry a contract; a name can.** Even an operator
*with* Euclidean semantics was rejected: the semantics would be
right, but `a mod b` still reads as flooring to a Python programmer
and as Ada's `mod` to an Ada programmer, and nothing at the call
site corrects them. `Math.remainder` is a definition site with
`require` and `ensure` clauses attached — the reader who wonders
about negative operands has somewhere authoritative to look, and the
postcondition `result >= 0 and result < abs(b)` answers the question
before it is asked.

**`/` keeps one meaning.** Admitting integer `/` re-imports hazard
one: the same symbol denoting different functions selected by
inference. Brava's `/` is the only division a reader ever needs to
type-check in their head.

**The verbosity is proportionate to the error density.** Integer
division is common, but it is not `+`-common — and measured per use,
it is the most error-prone arithmetic operation in mainstream
languages (two independent bug classes, §1). Spending a function
name on it is the same trade Brava makes everywhere: terseness is
budgeted to operations that have earned it.

**There is no performance argument for an operator.** The compiler
fuses a `quotient`/`remainder` pair on the same operands into a
single machine division (R-17-MATH-7); both functions are pure and
freely reorderable. The functions compile to exactly what the
operator would have.

**Multi-return covers the divmod idiom.** Where a computation wants
both results, Brava's multiple-return functions (Chapter 05 §5)
express it directly, and pair fusion makes it one machine division:

```brava
type Amount is 0..1_000_000

function divide_exact(a: Amount, b: Amount) return Amount, Amount
    require none
    ensure  none
is
    return Math.quotient(a, b), Math.remainder(a, b)
end divide_exact

quotient, remainder = divide_exact(17, 5)
```


## 5. The cost, honestly

The price is call-site verbosity, and it concentrates in
modular-arithmetic-dense code: clocks and calendars, hashing, base
conversion, ring buffers. The C idiom `t / 3600 % 24` becomes:

```brava
type SecondOfDay is 0..86_399
type HourNumber   is 0..23
type MinuteNumber is 0..59
type SecondNumber is 0..59

seconds_today: SecondOfDay = Math.remainder(t, 86_400)
hour:   HourNumber   = Math.quotient(seconds_today, 3600)
minute: MinuteNumber = Math.remainder(Math.quotient(seconds_today, 60), 60)
second: SecondNumber = Math.remainder(seconds_today, 60)
```

Four lines against one. Two observations temper it. First, the Brava
version names its intermediates — which is how dense arithmetic
should be written in any language, and the naming, not the function
calls, accounts for most of the length. Second, the C one-liner is
only correct for non-negative `t`; the Brava version is correct for
every `t`, because the remainder is non-negative by contract. Code
that is honest about negative inputs in C grows the repair idiom and
converges on the same length.

Domain-specific helpers (a `divmod`-shaped multi-return function, a
`Clock` package) absorb the residual noise where a codebase does
this constantly, at no runtime cost thanks to pair fusion.

The boundaries of the rule, for completeness:

- `/` and `/=` remain fully available on real types — `digits`
  (IEEE-754) and `delta` (exact decimal) — where division has a
  single uncontested meaning (§1.5.2, §1.5.3).
- There is no integer `/=`: with no integer `/`, a compound form
  would have nothing to abbreviate (§1.5.3).
- `quotient` and `remainder` accept any `Discrete` type, so subranges
  participate without conversion; results are range-checked at the
  binding, like all integer arithmetic (R-02-ARITH-5).


## 6. What was rejected

**C-style integer `/` and `%`.** Both hazards of §1 wholesale: silent
truncation, negative remainders, and a symbol (`%`) whose school
meaning is percentage, not remainder. Rejecting `%` also freed `#`
and `%` from the operator namespace entirely (`#` is the comment
introducer precisely because it has no arithmetic parse — §1.2).

**`div` / `mod` keywords (Pascal, Ada lineage).** Two reserved words;
still forces a choice of convention; and `mod` arrives pre-loaded
with a different meaning for every reader community. Brava's Swiss
lineage made this the sentimental favourite, which is why it is worth
recording that sentiment lost: the keywords are in the
removed-keyword list with directing diagnostics, the strongest form
of rejection the lexer offers.

**Both conventions side by side (Ada `rem`+`mod`, Haskell
`quot`/`rem` + `div`/`mod`).** Doubles the decision burden at every
call site and presumes programmers reliably know the difference; the
evidence is that they do not. One correct definition outperforms two
selectable ones.

**A flooring `//` operator (Python).** Closest mainstream cousin, and
correct for positive divisors. Rejected because its remainder is
negative when the divisor is, because `//` is a new symbol with no
prior meaning to a reader, and because an operator still cannot
state its convention at the call site.

**An operator with Euclidean semantics.** Right definition, wrong
surface — see §4. The name is not packaging around the semantics;
the name is the mechanism that communicates them.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Integer quotient / remainder | `Math.quotient(a, b)`, `Math.remainder(a, b)` | §17.4 |
| Definition | Euclidean: unique `Q`, `R` with `a = Q*b + R`, `R` in `0..|b|-1` | R-01-OP_ARITH-7, §17.4 |
| Zero divisor | panic `DivisionByZero` | R-01-OP_ARITH-6 |
| Integer `/` | compile error naming the replacements | R-01-OP_ARITH-3 |
| `div`, `mod`, `rem` | removed keywords, directing diagnostic | §1.6 |
| `/=` | not an operator: the rejected inequality, never a divide-assign | R-01-NEQ-1 |
| Real `/` | unchanged on `digits` / `delta` | §1.5.2 |
| Quotient+remainder pair | fused to one machine division (QoI) | R-17-MATH-7 |
