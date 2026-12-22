# 2. Types

*Normative specification. For design rationale, see [`rationale/02_types_and_ranges.md`](../rationale/02_types_and_ranges.md), and for §2.14 [`rationale/37_units_of_measure.md`](../rationale/37_units_of_measure.md).*

<!-- R-02-NUMERIC-1, normal -->
Numeric types are defined by constraint, not by bit width or
representation.

## 2.1 Integer types

<!-- R-02-INT_RANGE-1, normal -->
An integer range type is declared with `type X is a..b`, where `a`
and `b` are integer literals.

```brava
type Index       is 0..999
type Temperature is -40..150
type Offset      is -1000..1000
```

<!-- R-02-INT_RANGE-2, normal -->
`..` carries the meaning that this is a range type — there is no
`range` keyword in type definitions.

<!-- R-02-INT_RANGE-3, normal -->
Integer arithmetic is **exact**: every intermediate sub-expression
holds its true mathematical value (R-00-SEM_ARITH-1) and is never
range-checked. Checks occur only where a value is *bound* to a range
type (R-02-ARITH-4) and on division by zero, and each check is a proof
obligation discharged at compile time (R-00-VERIFY-4). The compiler picks the
storage of each range type from its declared bounds, and evaluates
each sub-expression at the narrowest width that holds the
sub-expression's worst-case range, computed from its operands'
declared ranges (16, 32, 64 or 128 bits). Representation is
unobservable (R-00-REPR-1): the same program gives the same results
on every target, whatever its word width.

```brava
type Big     is 0..4_000_000_000_000_000_000   # fits 63 bits
type Quarter is 0..3_000_000_000_000_000_000
big: Big     = Big'last
quarter: Quarter = Math.quotient(big * 3, 4)    # big * 3 exceeds 63 bits: evaluated
                                         # wider, exact, no panic
```

<!-- R-02-INT_RANGE-5, robust, E_INTEGER_CEILING -->
**128-bit ceiling.** A sub-expression whose worst-case range, computed
from its operands' declared ranges, needs more than 128 bits is
rejected at compile time with `E_INTEGER_CEILING`. The programmer
splits the expression by binding an intermediate to a named range
type, which re-establishes a known bound. Static expressions over
named numbers and literals are folded exactly with no ceiling
(R-02-NAMEDNUM-1); the ceiling applies to their use in a run-time
expression.

<!-- R-02-INT_RANGE-6, robust, E_INTEGER_CEILING -->
**Exponentiation follows the same rule.** The worst case of `a ** n`
is computed from the declared ranges of `a` and `n`: `2 ** n` with
`n: 0..100` needs at most 101 bits and is accepted; with `n: 0..1000`
it is rejected with `E_INTEGER_CEILING`.

<!-- R-02-INT_RANGE-7, robust, E_RANGE -->
**Static, non-empty bounds.** Each bound of an integer range type is
static (R-02-NAMEDNUM-1): integer literals and named numbers under
unary `-`, `+`, `-`, `*` and `**`, or `'first` / `'last` / `'count` of
a bounded type declared before it. Integer `/` in a bound is rejected
with `E_TYPE` like any integer `/` (R-01-OP_ARITH-3); any other bound —
a call, a variable — is rejected with `E_RANGE`. A declared range whose
lower bound exceeds its upper bound has no values, so no binding to it
could be proven (R-02-ARITH-4); it is rejected at the declaration with
`E_RANGE`.

```brava
type Total is 1..240 / 2     # E_TYPE: integer `/`; write 1..120
type Empty is 5..1           # E_RANGE: the range 5..1 is empty
```

## 2.2 Integral

<!-- R-02-COUNT-1, normal -->
`Integral` denotes all the integers, exactly. It is the implicit
supertype of every integer range type, the type of exact integer
intermediates (R-02-INT_RANGE-3), of the integer producers —
`count()`, `'count`, `Discrete.ordinal` — and of integer
named numbers (R-02-NAMEDNUM-1). It has no bounds and no storage of
its own: there is one `Integral`, with no signed or unsigned flavour,
and its behaviour is the same on every target. `Count` is not a
built-in name and is free for user types.

<!-- R-02-COUNT-4, robust, E_INTEGRAL_STORAGE -->
**Written only in parameter and return types.** Any code may write
`Integral` as the type of a parameter or as a return type — including
`@Integral` and `Range(Integral)` / `Iterable(Integral)` there — so a
user function can accept or return any integer, as the library's
`count` does. A variable, constant, field or
collection element of type `Integral` is rejected with
`E_INTEGRAL_STORAGE`: "integer results must be bound to a named range
type". Every stored integer therefore has a named bounded range.

```brava
function nth(items: List(String), i: Integral) return String
    require i >= 1 and i <= count(items)
    ensure  none
is
    position: Quantity = i                     # binding commits i to a range type
    return items[position]
end nth

counter: Integral = 0                   # E_INTEGRAL_STORAGE
tally: List(Integral) = List()          # E_INTEGRAL_STORAGE
```

<!-- R-02-COUNT-14, robust, E_UNIVERSAL_INTEGER_NAME -->
**`UniversalInteger` is the library's spelling**. In the
standard library and in provider units implementing a standard-library
slot (§12.14), the same type may also be written `UniversalInteger`,
and there only it may be stored (a field or local holding an exact
integer of unbounded range, such as an arbitrary-precision accumulator
or a layout's bit offset). Anywhere else the name `UniversalInteger`
is rejected with `E_UNIVERSAL_INTEGER_NAME`.

<!-- R-02-COUNT-15, robust, E_TYPE -->
**Never a range base.** `type X is Integral 1..10` is rejected: every
integer range type derives from `Integral` implicitly (R-02-COUNT-7).

<!-- R-02-COUNT-5, normal -->
`Integral` is the *producer-consumer courier*: a producer returns it,
and the consumer site commits the value to a named range type, which
performs the range check (R-02-SUBTYPE_ASSIGN-4) — a proof obligation
like every binding (R-02-ARITH-4).

```brava
type InventorySize is 0..100_000
size: InventorySize = count(items)        # commit the courier to a domain
last: InventorySize = count(s) - 1     # exact intermediate, checked at binding
```

<!-- R-02-COUNT-16, normal -->
**Any integer argument.** A value of any integer range type passes to an
`Integral` parameter without conversion. Inside the callee the parameter
has no declared bounds; its `require` clauses supply the bounds that
range analysis uses (R-00-VERIFY-5).

<!-- R-02-COUNT-12, normal -->
Arithmetic on `Integral` values is ordinary exact integer arithmetic
(R-02-INT_RANGE-3): `count(s) - 1` is an exact intermediate, and only
its binding to a named type is checked. Comparison and
equality between an `Integral` and a range-typed value are
comparisons of exact integers.

<!-- R-02-COUNT-13, normal -->
There is no `Natural`. The non-negativity of the producers and their
upper bound (`MAX_LENGTH`, R-07-COLL-6, for lengths and counts) are
known to the compiler for range analysis (R-02-INT_RANGE-3,
R-00-VERIFY-5); no named type is needed to carry them.

<!-- R-02-COUNT-17, normal -->
**Naming a bound.** `Integral` has no bounds (R-02-COUNT-9) and the
`Hardware.WORD_*` constants are gateway-only (R-12-PRELUDE-5), so code
outside a gateway names an integer bound with a named number — `Core`'s
`MAX_LENGTH` for lengths, counts and positions, or its own
(`MANIFEST_CAP = 2 ** 64 - 1`). Examples in this specification
store counts in `type Quantity is 0..MAX_LENGTH`.

<!-- R-02-COUNT-7, normal -->
Every user-declared range type is implicitly a named subtype of
`Integral`. The implicit subtype chain is:

```
Integral (all integers; never stored)
  └── type Index   is 0..999
        └── type PageIndex is Index 1..999
  └── type Hour    is 0..23
  └── type Minute  is 0..59
  └── type Second  is 0..59          # distinct from Minute
  └── type Offset  is -1000..1000
```

<!-- R-02-COUNT-8, normal -->
Two named subtypes with identical bounds (e.g. `Minute` and
`Second`, both `0..59`) are **distinct** types — nominal typing
distinguishes domains that anonymous range literals would
conflate.

<!-- R-02-COUNT-9, robust, E_ATTR -->
The attributes `'first`, `'last`, `'range`, and `'count` are compile
errors on `Integral` (it has no bounds).

## 2.3 Subtypes — unified `type X is …` syntax

<!-- R-02-SUBTYPE-1, normal -->
A subtype declares a new named type that narrows an existing base
type's range, using the unified `type X is Base ...` syntax.

```brava
type Index           is 0..999                    # range subtype of Integral
type Currency        is delta 0.01 0.0..999_999.0   # delta type: satisfies Exact
type Coord           is digits 6 -1e38..1e38
type PositiveIndex  is Index 1..999              # subtype of Index
type PoorScore      is Score 0..25               # subtype of Score
```

<!-- R-02-SUBTYPE-2, normal -->
Subtype-ness is conveyed by the presence of an explicit base type
between `is` and the range literal. The `..` operator alone tells
the parser this is a range; no `range` keyword. There is no
`subtype` keyword either.

<!-- R-02-SUBTYPE-3, normal -->
Parser one-token lookahead after `type X is Type_id`
distinguishes:

- numeric literal or `-` → subtype with base `Type_id`;
- `Type_id` is `Comparable` followed by `(` → a `Comparable`
  enumeration (R-02-ENUM-5), followed by `code` → a `Comparable`
  `code` enumeration (R-02-CODE-1);
- `Type_id` followed by `..`, or by `(` and a glyph literal (`Base("A")`)
  → a subset of an enumeration (R-02-SUBSET-1);
- a string literal → a subset of `CodePoint` (R-02-SUBSET-1);
- `code` → a `code` enumeration (R-02-CODE-1);
- `|` → `Type_id` is the first member of a union of existing types
  (R-05-SYNTAX-1);
- `(` directly after `is` → a variant list (R-05-INLINE-1);
- the end of the declaration → `E_TYPE_ALIAS`: one name alone
  declares nothing (R-05-SYNTAX-2);
- anything else → syntax error.

<!-- R-02-SUBTYPE-4, normal -->
The `'range` type *attribute* (postfix `T'range`) is unchanged.

### 2.3.1 Subtype-of-subtype assignment

<!-- R-02-SUBTYPE_ASSIGN-1, normal -->
Within a named subtype chain (ancestor↔descendant),
narrower→wider assignment is **implicit, no conversion syntax**:
every `PositiveIndex` value is provably a valid `Index` value by
construction.

<!-- R-02-SUBTYPE_ASSIGN-2, normal -->
Wider→narrower remains explicit via the constructor-as-function
syntax with a runtime range check:

```brava
narrower: PositiveIndex = PositiveIndex(some_index_value)
```

<!-- R-02-SUBTYPE_ASSIGN-3, normal -->
Sibling assignment (parallel subtypes of the same base) requires
explicit conversion through the base type.

<!-- R-02-SUBTYPE_ASSIGN-4, normal -->
**`Integral` is the special case:** assignment from
an `Integral` value to any integer range subtype is
implicit-with-range-check, because `Integral` is the courier
that no code outside the library stores — the assignment IS the commitment to a
domain.

<!-- R-02-SUBTYPE_ASSIGN-5, normal -->
No implicit supertypes exist for `delta` or `digits` (IEEE float).
Users build their own subtype chains in those categories with the
same `type X is Base ...` syntax; narrower→wider implicit
assignment applies within those user-declared chains. `Approximate`
(every `digits` type) and `Exact` (every `delta` type) are contracts
for generic code (R-06-STD-3), not supertypes.

### 2.3.2 No anonymous types in type positions

<!-- R-02-NO_ANON-1, robust, E_ANONYMOUS_RANGE -->
Variable declarations, group / class fields, union variant fields,
function parameters, function return types — every site requires a
**named** Type_id. Anonymous range, delta, and digits (float) types
are forbidden; rejected at compile time with
`E_ANONYMOUS_RANGE`.

```brava
counter: 0..234 = 0           # compile error: anonymous range type
function scale(n: 0..100) ...     # compile error
type Buffer is group
    capacity: 0..1024         # compile error
end Buffer
```

Declare a named type and use the name. Reason: two variables with
the same bounds but different domains (`Minute` and `Second`, both
`0..59`) must be distinct types; structural equality on anonymous
ranges would conflate them.

## 2.4 Real types

<!-- R-02-REAL-1, normal -->
Real types come in two flavours, chosen by surface syntax: Ada-style
fixed-point exact-decimal (`delta D a..b`) and IEEE-binary floating
point (`digits N a..b`). The two categories are distinct and cannot
be assigned across without an explicit conversion (§2.4.2).

<!-- R-02-DELTA-1, normal -->
A fixed-point exact-decimal type is declared with `type X is delta D
a..b`. The constant `D` is the type's smallest representable
difference and must be a real literal of the form `10^-K` for a
non-negative integer K — equivalently, `D` is a clean power of ten.
The compiler picks a storage representation that holds the declared
range when scaled by `10^K`; arithmetic is exact at the declared
precision. A `delta` type on a modular scale writes no range: the scale
supplies it (R-02-MOD-2).

```brava
type Currency is delta 0.01 0.0..999_999.0
type Voltage  is delta 0.000_1 0.0..5.0
```

<!-- R-02-DELTA-POW10, robust, E_DELTA_NOT_POWER_OF_10 -->
A `delta D` declaration whose constant `D` is not a clean power of
ten (`10^-K`) is a compile error with diagnostic
`E_DELTA_NOT_POWER_OF_10`. Arbitrary-`D` Ada fixed-point is deferred;
the power-of-ten restriction keeps the i128-scaled
representation exact.

<!-- R-02-DELTA-2, normal -->
`Currency(0.10) + Currency(0.20) == Currency(0.30)` is guaranteed
for exact-decimal types.

### 2.4.1 Multiplication, division and rounding

<!-- R-02-DELTA-3, robust, E_DELTA_BINARY_RESULT_PRECISION -->
Multiplication and division of two delta values name their
destination precision **and** their rounding mode: `a * b` and `a / b`
between two delta operands may appear only as the first argument of
`round(..., to = T, mode = m)` (R-02-CONV-8). Anywhere else they are
compile errors (`E_DELTA_BINARY_RESULT_PRECISION`). There is no
default mode. A power `a ** n` of a delta base with `n >= 2` is a product
of delta values and follows the same rule (R-00-REALPOW-1).

```brava
type Currency is delta 0.01 0.0..999_999.0
total: Currency = 10.00
parts: Currency = 3.00
share: Currency = round(total / parts, to = Currency, mode = HalfEven)  # 3.33
```

This is not "silent rounding" — the programmer named the destination
precision and the mode.

<!-- R-02-DELTA-CONV-PROMOTE, normal -->
A delta-to-delta conversion that widens the destination precision
(`delta 0.01` → `delta 0.0001`) is exact and is written `T(x)` —
storage multiplies by the scale ratio. A narrowing one
(`delta 0.0001` → `delta 0.01`) may lose digits, so it is a rounding:
`round(x, to = T, mode = m)` (R-02-CONV-7).

<!-- R-02-DELTA-CONV-INT-2, normal -->
Integer-to-delta conversion `T(n)` is exact: it multiplies by `10^K`
(the source value widened to the representation first) and range-checks
against `T`. Delta-to-integer is a rounding: `round(x, mode)` returns
the rounded value as an `Integral`, and binding it performs the
range check (R-02-CONV-8).

<!-- R-02-FLOAT-DELTA-CONV-2, robust, E_CONVERSION -->
**No direct delta ↔ digits conversion.** Exact money and approximate
measurement are different promises; a direct conversion hid the choice
of scale. The crossing goes through a named integer type that states
the unit — decimal → named integer → float, or the reverse:

```brava
type CentCount is 0..100_000_000
cents: CentCount = round(price * 100, TowardZero)   # delta → integer, mode named
ratio: Coordinate = Coordinate(cents)                 # integer → float, exact
```

`Coordinate(price)` and `Currency(coord)` are rejected with
`E_CONVERSION`.

<!-- R-02-DELTA-4, robust, E_UNPROVEN -->
Division by zero on exact-decimal types is a `DivisionByZero`, a
logic panic: a divisor not proven non-zero is rejected with
`E_UNPROVEN` (R-00-VERIFY-4).

<!-- R-02-DELTA-OVERFLOW, robust, E_UNPROVEN -->
A delta value bound to a delta type must be proven to lie in the
type's declared `a..b` range, like every binding (R-02-ARITH-4); an
unproven binding is rejected with `E_UNPROVEN`. There is no run-time
range check to elide: in an accepted program none can fail.

### 2.4.2 IEEE-float types

<!-- R-02-FLOAT-REPRO-1, structural -->
Brava guarantees that an IEEE-float-typed program produces
bit-identical results across every supported target given the
same source and the same inputs. The guarantee composes from
seven rules in this section: every float type declares a
finite range (R-02-FLOAT-RANGE) so ±∞ cannot be a stored
value; every binding is proven inside the declared range and no
operation may reach ±∞ (R-02-FLOAT-INF, R-02-FLOAT-CEILING); no
operation may produce NaN (R-02-FLOAT-NAN) — all three proven at
compile time, with no run-time backstop; source
order is observable order — no reassociation, no FMA fusion,
no strength reduction (R-02-FLOAT-STRICT); the rounding mode
is round-to-nearest-even and is not runtime-configurable
(R-02-FLOAT-ROUNDING); subnormals are preserved on every
target with FTZ and DAZ cleared at task thread start
(R-02-FLOAT-DENORMALS); and no stored value is `-0.0`
(R-02-FLOAT-ZERO-1).
<!-- R-02-FLOAT-REPRO-2, structural -->
**Correctly rounded maths.** Every elementary function of §17.4 —
`sqrt`, `cbrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `exp`,
`ln`, `log10`, `log2` — returns, for every input in its domain, the
correctly rounded result: the float of the result type nearest the exact
mathematical value, ties to even (R-02-FLOAT-ROUNDING). The two-argument
functions `atan2` and `power` return one rounding of a value within the
relative bound R-17-MATH-15 states, their correct rounding not being
established for every argument. Each function is one Brava
implementation, so results are identical across targets and compilers;
for the correctly rounded ones the specification fixes the result bits
(the right answer everywhere, not only the same answer). The
requirements on the standard library are:

1. **Rounded once, at the target width.** A `digits 1..6` result is
   rounded directly to binary32; computing in binary64 and rounding to
   binary32 is forbidden (double rounding can miss the nearest value).
2. **Whole domain.** Trigonometric functions are correctly rounded for
   every finite argument, however large; there is no angle threshold
   beyond which accuracy is implementation-defined.
3. **Correct by construction, bounded.** The functions are Brava code in
   the standard library, computed with exact multi-word integer
   arithmetic (on the wide-word primitives of §17.4a, R-17-BITS-3) or
   with error-free binary64 transformations (fused multiply-add
   products, two-sum: double-double and triple-double arithmetic), with
   rigorous error bounds, raising precision until both bounds round to
   the same float. Each function's maximum internal precision is fixed
   by published worst-case searches, so every loop is bounded; an
   adaptive loop without a proven bound is not permitted.
4. **Published worst-case cost.** Each function's entry states a proven
   worst-case cost in counts of the primitive operations it is built
   on — the exact integer primitives, and the binary64 operations (add,
   subtract, multiply, divide, fused multiply-add, square root), each
   one correctly rounded IEEE operation (R-17-MATH-12); each target
   derives its time from its own primitive costs. A faster path is allowed only if it never changes a result
   bit, and the published worst case remains the slow path.
5. **Exact cases are exact.** Where mathematics gives a representable
   result (`exp(0)`, `ln(1)`, `sin(0)`, `cos(0)`), that result is
   returned, with no sign of zero (R-02-FLOAT-ZERO-1, R-17-MATH-10).
6. **Domains are contracts.** Out-of-domain inputs are excluded by
   `require` clauses proven at each call site (R-02-FLOAT-NAN,
   R-17-MATH-2..4); there is no run-time backstop — no NaN or ±∞ check
   behind a proven `require`.
7. **No C.** The functions are pure Brava; no platform libm and no C
   port is linked (R-00-NOC-1).

Two things remain out of scope by design. Numerical stability of user
algorithms is not addressed: naive, Kahan and pairwise summation all
conform; Brava reproduces whichever the user wrote and does not
silently pick a better one, because conditioning is a property of the
algorithm, not of the language. Performance parity with `-ffast-math`
compilers is given up: the strict-FP rules cost cycles on every
approximate operation, and correctly rounded functions cost more than
tuned polynomials — the accepted price of a unique, provable answer.
How the functions are verified is recorded in
[`docs/rationale/21_floating_point.md`](../rationale/21_floating_point.md) §9.

<!-- R-02-FLOAT-1, normal -->
An IEEE-binary floating-point type is declared with `type X is
digits N a..b`. The compiler uses a representation that provides at
least `N` decimal digits of precision (single-precision IEEE 754 for
`N` 1..6, double-precision for 7..15; binary32 preserves six decimal digits
in every case, so seven need binary64).

```brava
type Coordinate is digits 6 -1e38..1e38
type Pixel      is digits 4 -8192.0..8192.0
```

<!-- R-02-FLOAT-RANGE, robust, E_FLOAT_NO_RANGE -->
The range clause is **mandatory** on every IEEE-float type.
`type X is digits N` without `..` bounds is a compile
error; the one form without bounds is `type X is digits N scale S` on a
modular scale `S`, whose range is the residues of `S` (R-02-MOD-2). Float types are real-valued: a type that admits ±∞
as a value is not a useful refinement of the IEEE bit pattern and
defeats the language's guarantee that every stored value is
within a declared domain. Programmers who want raw IEEE bit
patterns for hardware interop use `Hardware.Float32` /
`Hardware.Float64` (which carry the full finite IEEE range as
their bounds) — inside gateways only (R-12-PRELUDE-5,
R-16-HWTYPE-1).

<!-- R-02-FLOAT-REAL-1, robust, E_FLOAT_NO_RANGE -->
**`Real`, `Real32` and `Real64` are the library's spelling.** The
standard library's numeric kernels write `Real64` (and `Real`,
`Real32`) for an approximate value of any `digits` type — the
parameter the specification writes `x: T: Approximate` (§17.4) —
as they write `UniversalInteger` for `Integral` (R-02-COUNT-14).
These names carry no range, so anywhere outside the standard library
they are rejected with `E_FLOAT_NO_RANGE` (R-02-FLOAT-RANGE): a
program declares `type X is digits N a..b`, and a gateway exchanging
raw IEEE values uses `Hardware.Float32` / `Hardware.Float64`. Those
two are declared `digits` types of their own (§17.21): a value of
another `digits` type reaches one by the conversion `Hardware.Float64(x)`,
and one reaches a `digits` type only through `T'try(x)` (R-16-EXT-3).

<!-- R-02-FLOAT-2, robust, E_FLOAT_EQUALITY -->
The `==` and `<>` operators are compile errors on IEEE-float
types. Use range-based comparison instead:

```brava
function near(a: Coordinate, b: Coordinate,
              tolerance: Coordinate) return Boolean
    require tolerance >= Coordinate(0.0)
    ensure none
is
    return Math.abs(a - b) < tolerance
end near
```

<!-- R-02-FLOAT-3, robust, E_TYPE -->
Approximate types do not satisfy `Equatable` and cannot be used
as `Map` keys or in `case`/`when` value dispatch.

<!-- R-02-FLOAT-4, robust, E_CONVERSION -->
A float value cannot be assigned to a delta value, or vice versa.
They are distinct type categories, and no direct conversion exists
between them (R-02-FLOAT-DELTA-CONV-2).

```brava
type Currency   is delta 0.01 0.0..999_999.0
type Coordinate is digits 6 -1e38..1e38

paid:     Currency   = 1.0
position: Coordinate = 1.0
position = paid                          # compile error: delta/float mismatch
position = Coordinate(paid)              # compile error: no delta/float conversion
```

<!-- R-02-FLOAT-CONV-1, robust, E_UNPROVEN -->
**Float to integer** is a rounding, `round(x, mode)` (R-02-CONV-8). The
float value is range-checked against the destination before it is
converted — a value outside it is a `RangeOverflow`, a logic panic
whose absence must be proven (R-15-CAT-6) — so the conversion is never
lowered through an unchecked `fptosi` and never yields an undefined
value.

<!-- R-02-FLOAT-CONV-2, robust, E_CONVERSION_INEXACT -->
**Integer to float** `T(n)` is exact, and therefore legal, only when
every value of the source's declared range is representable in `T`'s
format (magnitudes up to 2^24 for single precision, 2^53 for double)
and lies in `T`'s range. Otherwise the conversion may round and is
rejected with `E_CONVERSION_INEXACT`; write
`round(n, to = T, mode = m)`. Float-to-float conversion is likewise
`T(x)` when it widens (single to double precision) and
`round(x, to = T, mode = m)` when it narrows.

<!-- R-02-FLOAT-NAN, robust, E_UNPROVEN -->
**No NaN is ever produced.** An IEEE-float operation whose result
could be NaN — `0.0 / 0.0`, `∞ − ∞`, `∞ × 0`, `∞ / ∞`, or a library
function applied outside its domain — is a logic failure whose absence
must be proven (R-00-VERIFY-4); an operation not proven NaN-free is
rejected with `E_UNPROVEN`. There is no run-time NaN panic and no
`NanProduced` in the catalogue (§15.6). Domain limits are `require`
clauses proven at each call site: `sqrt`, `ln`, `log10`, `log2`,
`asin`, `acos` and `power` state their domains in their signatures
(§17.4, R-17-MATH-2..4). NaN can enter a Brava program only as a raw
`Hardware.Float32` / `Float64` bit pattern inside a gateway, and
leaves the gateway only through the total narrowing `T'try(x)`
(R-02-ATTR-12, R-16-EXT-3), which yields `NONE` for it.

<!-- R-02-FLOAT-INF, robust, E_UNPROVEN -->
No *stored* value of a float type is IEEE ±∞ or lies outside the
declared `T'first..T'last` range: the declared range is the truth of
the type's domain (R-02-FLOAT-RANGE). Every binding of a value to the
type (R-02-ARITH-5) is a proof obligation like an integer binding; an
unproven one is rejected with `E_UNPROVEN`. An intermediate
sub-expression is not so constrained — a finite value outside the
declared range is a legal intermediate.

<!-- R-02-FLOAT-CEILING, robust, E_FLOAT_CEILING -->
**Float ceiling.** The one hard limit on intermediates is
representation overflow. An approximate-real sub-expression whose
worst case, computed by the analysis of R-00-VERIFY-5 from its
operands' ranges (declared, narrowed by path conditions), could reach
±∞ in its format — a product, sum, quotient by a value near zero, or a
library result — is rejected at compile time with `E_FLOAT_CEILING`.
It is the analogue of the 128-bit integer ceiling (R-02-INT_RANGE-5);
the remedy is a guard, a `require` or a narrower declared range.

<!-- R-02-FLOAT-ZERO-1, normal -->
**One zero.** No stored float value is ever `-0.0`. When a float value
is *bound* — by assignment, a function return, or a conversion — a
`-0.0` becomes `+0.0`, alongside the range, NaN and ±∞ checks at the
same site. Signed zero, like NaN and ±∞, is an IEEE artefact kept out
of the real-valued domain (R-00-DOMAIN-1); the normalisation costs one
instruction on the binding path.

<!-- R-02-FLOAT-ZERO-2, normal -->
An intermediate sub-expression may carry the sign of zero as IEEE
requires; no stored value does, so formatting, comparison and later
operations never see `-0.0`, and formatting never prints `-0`. The
standard math functions are specified on the real domain: their result
at zero does not depend on the sign of zero (R-17-MATH-10).

```brava
negative: Coordinate = -1.0
zero: Coordinate = 0.0
product: Coordinate = negative * zero           # the intermediate is -0.0; product is +0.0
text: String = to_string(product)        # "0.0"
```

The rule applies to `digits` types. `Hardware.Float32` / `Float64`
values in gateways (R-02-FLOAT-RANGE) are raw IEEE bit patterns and
are not normalised.

<!-- R-02-FLOAT-STRICT, normal -->
The compiler may not reorder, reassociate, strength-reduce, or
fuse FP operations. Source order is observable order:

- `(a + b) + c` is computed left-to-right, never `a + (b + c)`.
- `x / c` for constant `c` stays as division; the compiler does
  not substitute `x * (1/c)`.
- `a * b + c` lowers to a multiply followed by an add (two
  rounding steps); the compiler does not emit a fused
  multiply-add.
- Constant folding is permitted only when the folded result is
  bit-identical to the runtime computation.

A program may still ask for a fused multiply-add by name: `fma` is an
allowlisted intrinsic (R-16-INTR-PURE-3) with one rounding and a
correctly rounded software fallback, bit-identical on every target.

Rationale and detail: [`docs/rationale/21_floating_point.md`](../rationale/21_floating_point.md).

<!-- R-02-FLOAT-ROUNDING, normal -->
Rounding mode for approximate *arithmetic* is round-to-nearest-even,
as the IEEE float model defines it: a float operation's result is the
nearest representable value by definition of the type, not a
conversion. The rounding mode is not configurable at runtime. FP exception flags (overflow, underflow, inexact,
invalid, divide-by-zero) are not exposed to Brava code.

<!-- R-02-FLOAT-DENORMALS, normal -->
Subnormal (denormal) values are preserved as ordinary stored
values on every target. The Brava runtime clears the
flush-to-zero and denormals-are-zero bits (MXCSR.FTZ and
MXCSR.DAZ on x86-64; FPCR.FZ on ARM64) at each task's thread
start; gateways and `is external` callees must not set them.
A program in which subnormals silently flushed to zero would
violate R-02-FLOAT-STRICT (source order is observable order)
because the bit pattern of every operation crossing the
subnormal boundary would depend on a process-wide mode flag
set outside Brava's reach.

## 2.5 Enumerations

<!-- R-02-ENUM-1, normal -->
An enumeration is a **discrete union**: a variant list (§5.2,
R-05-INLINE-1) in which no variant carries data. It is not a separate
construct; its discrete properties follow from having no data alone.
Rules about variants (scoping, bare names, exhaustive `case`) are
stated once, for all unions, in §5.

```brava
type Day is Comparable (Monday, Tuesday, Wednesday, Thursday,
                        Friday, Saturday, Sunday)

type Suit is (Hearts, Diamonds, Clubs, Spades)

type TrafficLight is (Red, Amber, Green)

type Rank is Comparable (Six, Seven, Eight, Nine, Ten,
                         Valet, Dame, Roi, As)
```

<!-- R-02-ENUM-2, normal -->
Named variants are type-category names (R-01-IDENT_CASE-10); a variant may instead, or
also, carry a glyph (R-02-GLYPH-1). **Only a discrete union has a
structural declaration order** — whether or not it is `Comparable` —
and only it has `'first`, `'last`, `'range`, `'count`, `'ordinal`,
`Discrete`, and use as a dense-array map key; a variant list with
fields has none of them (R-05-INLINE-7). Declaration order drives `'first`, `'last`,
`'range`, `'ordinal`, `for d in Day'range`, range values such as
`Monday..Friday` (R-09-RANGE-5), and `Discrete.succ` /
`Discrete.pred` (§17.6). A traffic light can be iterated without
claiming that `Red < Green` means anything. A cyclic enumeration
(§2.5.5) keeps `'first`, `'last`, `'range`, `'ordinal` and
`for d in Day'range` and has no range values: `Saturday..Tuesday` would
be four days on a circle, where by declaration order it is empty.

<!-- R-02-ENUM-5, robust, E_CONTRACT_MISSING -->
**`<` is opt-in.** A discrete union is `Equatable` and `Formattable`
by definition. The comparison operators (`<`, `>`, `<=`, `>=`)
exist only on an enumeration declared `Comparable`, written as a
modifier before the variant list (permitted only on a discrete union): `type Rank is Comparable (Six,
...)`. Its order is declaration order. On any other enumeration they
are rejected with `E_CONTRACT_MISSING`. An enumeration is a `Set`
element or `Map` key by declaration order, `Comparable` or not
(R-07-COLL-KEY-1). The modifier `Cyclic` stands in the place of
`Comparable`, and not beside it (R-02-CYCLIC-1).

```brava
light: TrafficLight = Red
light < Green          # compile error: TrafficLight is not Comparable
card: Rank = Dame
card < Roi                # TRUE: Rank is Comparable, declaration order
```

<!-- R-02-ENUM-6, robust, E_NAME_AMBIGUOUS -->
**Scoped literals.** Each literal belongs to its enumeration. The
qualified form `Colour.Red` is always legal. A bare literal resolves
by lookup only: when exactly one enumeration visible at that point
declares it, or when it is a `when` choice of a `case` whose
scrutinee has that enumeration type. A bare literal declared by two
visible enumerations (`TrafficLight.Red`, `Colour.Red`) and not
resolved by a `case` is rejected with `E_NAME_AMBIGUOUS`; qualify it.
Two enumerations in one scope may share literal names. No expected type
— annotation, return type or parameter type — resolves a bare literal
(R-05-BARE-1 states the same rule for union variants).

```brava
type Colour is (Red, Green, Blue)

colour: Colour = Colour.Red          # qualified: always legal
colour: Colour = Red                 # compile error: TrafficLight.Red or Colour.Red
case colour is
    when Red | Green            # resolved by the case scrutinee
        warm()
    when Blue
        cool()
end case
```

<!-- R-02-ENUM-3, robust, E_CASE_OTHERS_FORBIDDEN -->
`when others` is **not** permitted on enumeration case dispatch (as on
every union, R-05-INLINE-7), except over a `code` enumeration
(R-02-CODE-5).

<!-- R-02-ENUM-4, robust, E_CASE_NONEXHAUSTIVE -->
Every variant must be listed explicitly in a `case` over an
enumeration — the exhaustiveness check catches forgotten variants
after type evolution.

```brava
case today is
    when Saturday | Sunday
        rest()
    when Monday | Tuesday | Wednesday | Thursday | Friday
        work()
end case

hours_worked: Map(Day, HourCount)

for day in Day'range
    record(day)
end for
```

### 2.5.1 Glyph variants

<!-- R-02-GLYPH-1, robust, E_GLYPH -->
**A variant may carry a glyph**: one printable code point in NFC
(R-03-LITERAL-5), written as a one-glyph literal, `"♣"`. A glyph is
neither whitespace — the space character included — nor a format or
control character; such code points are named members of `CodePoint`
(`Tab`, `Space`) or reached by `'code` (R-02-CODE-3). Glyphs are
unique within their type. A glyph of two or more code points, a glyph
used twice in one type, or a non-printable glyph is rejected with
`E_GLYPH`. Brava has no character literals and no escapes
(R-01-CHAR_STR-5).

<!-- R-02-GLYPH-2, normal -->
**Name, glyph or both.** A variant is a name (`Blank`), a glyph
(`"A"`), or a name with a glyph (`Clubs as "♣"`). A bare glyph is both
the variant's name and its glyph: it is written only as a literal
(R-02-GLYPH-4), and qualified as `Base("A")` (R-02-CONV-9). A variant
with a glyph carries no fields.

```brava
type Base is ("A", "C", "G", "T")
type CardSuit is Comparable (Clubs as "♣", Diamonds as "♦",
                              Hearts as "♥", Spades as "♠")
type Mark is (Tick as "✓", Cross as "✗", Blank)    # Blank has no glyph
```

<!-- R-02-GLYPH-3, normal -->
**Runs.** A variant list may give a run of glyphs, `"a".."z"`: every
code point from the first to the last in `CodePoint` order, each a
bare-glyph variant, in that order. Every code point of a run must
qualify as a glyph (R-02-GLYPH-1). Inside parentheses a run declares
new variants (R-05-INLINE-6); without them it is a subset
(R-02-SUBSET-1).

```brava
type HexDigit is ("0".."9", "a".."f")    # a new type of 16 variants
```

<!-- R-02-GLYPH-4, robust, E_GLYPH_NOT_MEMBER -->
**Literals take their type from context**, as numeric
literals do (R-01-NUMLIT_TYPE-1). A quoted literal is a sequence of
glyphs:

- where a `List(T)` is expected, for a type `T` with glyphs
  (`String`, which is `List(CodePoint)`, included), it is the list of
  the members of `T` whose glyphs those are: `"GATTACA"` as a
  `List(Base)`;
- where an `T` is expected, a literal of exactly one glyph is that
  member: `glyph == "a"` for `glyph: CodePoint`, `CardSuit.Clubs == "♣"`;
- where nothing fixes the type — both operands of `==` are literals,
  the range of a `for` — it is a `String`.

The context is the expected type of a declaration, parameter or
return, the other operand of a comparison, `in` or `&`, or the
scrutinee of a `case` for its `when` choices. A code point that is
not the glyph of a member of `T` is rejected with
`E_GLYPH_NOT_MEMBER` (`"GATTAXA"` as a `List(Base)`, or `"café"` as a
`List(AsciiChar)`, `T` being a subset of `CodePoint`, §17.34); so are a literal
of two or more glyphs and `""` where a single member is expected
(`glyph == "ab"`, `glyph == ""`).

<!-- R-02-GLYPH-5, robust, E_NAME_AMBIGUOUS -->
**Ambiguous literals are qualified.** A literal whose context admits
more than one type — overloads `show(c: CodePoint)` and `show(s: String)`,
or `show(b: Base)` and `show(c: CodePoint)`, all accepting `"A"` — is
rejected with `E_NAME_AMBIGUOUS`, as an ambiguous numeric literal is
(R-01-NUMLIT_TYPE-4). It is qualified with a type-name call:
`show(CodePoint("a"))`, `show(Base("A"))` (R-02-CONV-9). The spelling of
a literal never selects a type by lookup. The one exception is `&`,
whose literal operand is read as a list (R-03-CLASS-4).

<!-- R-02-GLYPH-6, normal -->
**Derived conversions.** An enumeration every variant of which
carries a glyph is a *glyph enumeration*. Each has two derived, pure
conversions: to `CodePoint`, `CodePoint(b)`, which always succeeds;
and from `CodePoint`, `Base'try(c)`, which returns `@Base`, `NONE`
when `c` is no member's glyph (R-02-ATTR-12). Element-wise,
`Discrete.to_text(xs)` turns a `List(Base)` into a `String`, and
`Discrete.from_text(s, to = Base)` returns `@List(Base)`, `NONE` when
some code point of `s` is no glyph of `Base` (§17.6). An enumeration
with glyph-less variants has glyph literals for its glyph variants
but no derived conversions.

```brava
dna: List(Base) = "GATTACA"                       # accepted
bad: List(Base) = "GATTAXA"                       # E_GLYPH_NOT_MEMBER
read: @List(Base) = Discrete.from_text(input, to = Base)   # NONE for "GATTXCA"
```

<!-- R-02-GLYPH-7, normal -->
**Non-printables are joined; glyph-less variants print their name.**
A member with no writable glyph is written by name and joined with
`&` (R-03-CLASS-4): `"Name:" & Tab & value & LineFeed`. Formatted as
text, a glyph variant appears as its glyph and a glyph-less variant
as its name (R-02-ATTR-7).

### 2.5.2 `code` enumerations and `CodePoint`

<!-- R-02-CODE-1, robust, E_GLYPH -->
**`code` enumerations.** `type X is code (...)` declares an
enumeration whose members are identified by number. Its entries are
numbers, runs of numbers `lo..hi` with an optional `except`
(R-02-EXCEPT-1), and names `Name as n` for a member `n` of the
declared set. Every number is a Unicode scalar value, and member `n`
has the glyph U+n, so its one-glyph literal is that code point where
it is printable; a number outside `0..0x10_FFFF`, or a surrogate, is
rejected with `E_GLYPH`. Order is numeric order, and `Comparable`
may precede `code` (R-02-ENUM-5).

<!-- R-02-CODE-2, normal -->
**`CodePoint`** is declared in `Core` (§17.0) as an ordinary `code`
enumeration of every Unicode scalar value:

```brava
type CodePoint is Comparable code (0x0..0x10_FFFF except (0xD800..0xDFFF),
    Nul as 0x0, Tab as 0x9, LineFeed as 0xA, CarriageReturn as 0xD,
    Space as 0x20, Replacement as 0xFFFD)
```

It covers every scalar, assigned or not, so it never changes with the
Unicode version; it has no surrogate members; it is `Comparable`, its
order code-point order; `CodePoint'count` is 1_112_064. One
comma-separated list holds the runs and the names. `String` is
`Core`'s name for `List(CodePoint)` (R-03-STRING-1).

<!-- R-02-CODE-3, robust, E_GLYPH_NOT_MEMBER -->
**`'code`.** On a member literal of a `code` enumeration, `m'code` is
its number — for `CodePoint`, the Unicode scalar value — as a
compile-time `Integral` (`Tab'code` is 9); `Discrete.code(v)` is the
run-time form (§17.6). On a `code` enumeration type, `T'code(n)`
gives the member numbered `n`: for a static `n` it is checked at
compile time and has type `T` — `CodePoint'code(0xD800)` is rejected
with `E_GLYPH_NOT_MEMBER` — and for a run-time `n` it returns `@T`,
`NONE` when `n` is not a member. `'ordinal` stays the 1-based
position, gaps skipped (R-02-ATTR-9), so `'ordinal` and `'code`
differ above U+D7FF: U+E000 is member 55_297.

<!-- R-02-CODE-4, robust, E_TYPE -->
**No arithmetic.** Enumerations have no arithmetic: `c + 1` on a
`CodePoint` is rejected with `E_TYPE`. The next member is
`Discrete.succ(c)`; a numeric offset is
`CodePoint'code(Discrete.code(c) + 1)`, an `@CodePoint`.

<!-- R-02-CODE-5, normal -->
**`case` over a `code` enumeration** may end in `when others`, an
exception to R-02-ENUM-3: its members are numbered like the values of
an integer range (§10.2), and a full listing of 1_112_064 members is
not a check anyone can read. Every other enumeration keeps the
full-listing rule (R-02-ENUM-4).

### 2.5.3 Exclusion

<!-- R-02-EXCEPT-1, robust, E_EXCEPT -->
`except` removes members from a run or a subset. It takes a single
value, a run, or a parenthesised list of them: `except 0xFFFE`,
`except (0xFFFE, 0xFFFF)`, `except ("a", "e")`. The excluded set must
be non-empty and lie within the declared set; otherwise the
declaration is rejected with `E_EXCEPT`.

<!-- R-02-EXCEPT-2, normal -->
Order, iteration, `'first`, `'last`, `'count`, `'ordinal` and
`Discrete.succ` / `Discrete.pred` see members only: `Discrete.succ`
of U+D7FF is U+E000.

<!-- R-02-EXCEPT-3, robust, E_EXCEPT -->
`except` applies to enumerations and their subsets only, never to an
integer range, where `x + 1` could land in a hole (disjoint ranges
stay rejected, rationale chapter 15 §2.3).

### 2.5.4 Subsets

<!-- R-02-SUBSET-1, normal -->
**A range of members is a subset.** `type X is lo..hi`, whose bounds
are members of an enumeration, declares a subset of it — a subtype
in the sense of §2.3, not a new type — and may exclude members
(`except`). Unqualified glyph-literal bounds denote `CodePoint`
members, so `type Digit is "0".."9"` is a subset of `CodePoint`; a
subset of another glyph enumeration qualifies one bound,
`type PurineRange is Base("A").."G"` (R-02-CONV-9). Named bounds
resolve by lookup (R-02-ENUM-6): `type Weekday is Monday..Friday`. A
range of bare numbers is a new integer type, as before (R-02-SUBTYPE-1).

```brava
type Digit     is "0".."9"                                     # subset of CodePoint
type Consonant is "a".."z" except ("a", "e", "i", "o", "u")    # with holes
type Weekday   is Monday..Friday                               # subset of Day
type PurineRange is Base("A").."G"                            # A, C, G
```

<!-- R-02-SUBSET-4, robust, E_GLYPH_NOT_MEMBER -->
**A bound may be reached by `'code`.** A code point with neither a glyph nor
a name is a bound of a subset of `CodePoint` as `CodePoint'code(n)`
(R-02-CODE-3), for a static `n`; `except` operands are written the same
way. The subset holds every member from the low bound to the high one that
`except` does not remove, by number. A bound whose `n` is no member of
`CodePoint` (a surrogate, or past `0x10_FFFF`) is rejected with
`E_GLYPH_NOT_MEMBER`. `type AsciiChar is CodePoint'code(0)..CodePoint'code(127)`
is the 128 ASCII code points (§17.34).

```brava
type Control is CodePoint'code(0)..CodePoint'code(31)
type Plain   is CodePoint'code(0)..CodePoint'code(127) except (CodePoint'code(10))
```

<!-- R-02-SUBSET-2, robust, E_UNPROVEN -->
Widening a subset member to its parent is free
(R-02-SUBTYPE_ASSIGN-1). Narrowing is `S(x)`, legal only where proven
(R-02-CONV-2), or `S'try(x)`, which returns `@S` (R-02-ATTR-12). A
failed narrowing would be a `RangeOverflow`, a logic panic,
so there is no run-time narrowing check.

<!-- R-02-SUBSET-3, normal -->
**Lists of a subset widen.** A `List(S)`, where `S` is a subset of
`T`, is accepted where a `List(T)` is expected — a `List(Digit)` is a
`String` — the one exception to invariance (R-02-VAR-1). It is sound
because values are immutable; the compiler converts the
representation where the two differ.

### 2.5.5 Cyclic enumerations

*Non-normative status note.* Cyclic enumerations are implemented (finding
#2635). The reasoning is in
[`docs/rationale/38_modular_scales.md`](../rationale/38_modular_scales.md).

Some labels wrap: after Sunday comes Monday, and after the pitch class B
comes C. An enumeration declared `Cyclic` is a circle of its members, with
the machinery of §2.15.2 and none of the order.

<!-- R-02-CYCLIC-1, robust, E_CONTRACT_CONFLICT -->
An enumeration may be declared `Cyclic`, as a modifier in the place of
`Comparable` (R-02-ENUM-5) and not with it (`E_CONTRACT_CONFLICT`): an
enumeration is ordered or circular. A cyclic enumeration is `Modular` and
`Cyclic` in the sense of R-02-MOD-8, with the period `'count`. On it:

- `succ` of the last member is the first and `pred` of the first is the
  last, with no requirement (R-17-DISC-2); `Discrete.advance` and
  `Discrete.arc` apply (R-17-DISC-5).
- `ahead(a, to = b)` and `nearest(a, to = b)` are the numbers of steps by
  R-02-MOD-4, plain numbers in `0..'count - 1` and in the centred
  residues, and `within(d, a, to = b)` is R-02-MOD-5's.
- `'first`, `'last`, `'range`, `'ordinal` and `for d in Day'range` keep
  declaration order: they say where the list starts, not that Monday is
  less than Sunday.
- `<`, `<=`, `>`, `>=`, `min` and `max`, and a range value `a..b`, are
  rejected with `E_MODULAR_ORDER`. A subset of a cyclic enumeration is
  `Modular` and not `Cyclic`: it is an arc of the circle, and a step past its
  last member leaves it (R-17-DISC-2, R-17-DISC-5). A subset type declaration
  `type Weekday is Monday..Friday` (R-02-SUBSET-1) is legal: its bounds
  are static and ascend in declaration order, so it is an arc of the
  declaration, and `Weekday'range` iterates it.
- The enumeration is a `Set` element and a `Map` key by declaration
  order (R-07-COLL-KEY-1).

```brava
type Day   is Cyclic (Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday)
type Pitch is Cyclic (C, CSharp, D, DSharp, E, F, FSharp, G, GSharp, A, ASharp, B)

tomorrow: Day   = succ(Sunday)                  # Monday
fifth:    Pitch = Discrete.advance(C, 7)        # G
wait:     Steps    = ahead(Friday, to = Monday) # 3 steps, forward only (type Steps is 0..6)
if within(today, Saturday, to = Sunday)         # the weekend
earlier = Monday < Sunday                       # compile error: E_MODULAR_ORDER
for d in Saturday..Tuesday                      # compile error: E_MODULAR_ORDER (arc(...) walks it)
type Muddled is Comparable Cyclic (Heads, Tails)  # compile error: E_CONTRACT_CONFLICT
```

## 2.6 Byte type

<!-- R-02-BYTE-1, normal -->
`Byte` is an ordinary standard range type, declared in the `Core`
prelude (§12.12) — not a built-in. The fundamental unit of raw data.
Used for I/O buffers, serialisation, binary protocols, and pixel data.

```brava
type Byte is 0..255      # in Core
```

`Byte` is in the prelude because one shared name is needed: integer
types are nominal, so if each library declared its own `0..255` type,
encoding, I/O, hashing and cryptography would need a conversion at
every hand-off. Everything else about `Byte` follows from its range.
It is not gateway-only: parsing a PNG or decoding UTF-8 is pure
computation on bytes and is usable everywhere.

<!-- R-02-BYTE-2, normal -->
`Byte` is a discrete integer range type like any other: exact range
arithmetic checked at binding (`RangeOverflow`, §2.1), comparison
and iteration, and bit operations from the `Bits` package (§17.4a).
It satisfies `Equatable`, `Comparable`, and `Formattable`.

<!-- R-02-BYTE-3, normal -->
**Representation guarantee.** A `List(Byte)` is stored as contiguous
octets, so a gateway can pass a byte buffer to foreign code without
copying.

## 2.7 Boolean type

<!-- R-02-BOOL-1, normal -->
`Boolean` is a built-in type with values `TRUE` and `FALSE`.

```brava
type Boolean   # built-in, values TRUE and FALSE
```

<!-- R-02-BOOL-2, normal -->
`TRUE` and `FALSE` are reserved literals.

## 2.8 Arithmetic operations

<!-- R-02-ARITH-1, normal -->
The only built-in operations on numeric types are the operators
listed in §1.5. Integer division and modulo are functions, not
operators — `Math.quotient(a, b)` and `Math.remainder(a, b)`
(§17.4).

<!-- R-02-ARITH-2, robust, E_TYPE -->
`/` on integer / range operands is a compile error. Division by a unit
operand (R-02-UNIT-5) is not a division of numbers: it leaves the number
unchanged and is defined for every numeric type.

<!-- R-02-ARITH-3, normal -->
All other numeric operations (sqrt, abs, trig, etc.) are library
functions in package `Math`.

<!-- R-02-ARITH-4, robust, E_UNPROVEN -->
A value that falls outside a range subtype's declared bounds would be
a `RangeOverflow` at the point it is **bound** to that subtype — an
assignment, an initialisation, parameter passing, a function return,
or an explicit conversion — not at each intermediate operation
(R-02-ARITH-5); a zero divisor would be a `DivisionByZero` where the
division occurs. Both are logic panics (R-15-CAT-6): every binding and
every divisor must be proven in range at compile time, or the program
is rejected with `E_UNPROVEN`, naming the binding and the worst-case
range found (R-00-VERIFY-4). Integer intermediates cannot overflow:
they are exact (R-02-INT_RANGE-3) within the compile-time ceiling
(R-02-INT_RANGE-5).

```brava
type Percent is 0..100
function total(a: Percent, b: Percent) return Percent
    require none
    ensure  none
is
    return a + b                      # E_UNPROVEN: a + b is 0..200
end total

function capped(a: Percent, b: Percent) return Percent
    require none
    ensure  none
is
    if a + b <= 100
        return a + b                  # proven: the guard narrows to 0..100
    else
        return 100
    end if
end capped
```

<!-- R-02-ARITH-5, normal -->
An intermediate sub-expression is **not** constrained to any operand's
declared range: only the value *bound* to a range subtype — by
assignment, a function return, or an explicit `T(x)` conversion — must
lie within that subtype's range, and that is proven at compile time
(R-02-ARITH-4; for an explicit conversion too, R-02-CONV-2). Integer
intermediates hold their exact
mathematical value (R-02-INT_RANGE-3); approximate intermediates are
IEEE values of the operand's format. Thus for `small: Small` in `1..100`,
`Math.quotient(small * 3, 2)` is valid even though the intermediate
`small * 3` exceeds `100`; likewise `(big * 2.0) / 3.0` is valid for an
approximate `big` even when `big * 2.0` exceeds the declared range.
The sole limit on an intermediate is representation: an approximate
intermediate that could reach ±∞ (R-02-FLOAT-CEILING) and an integer
expression too wide to evaluate exactly (R-02-INT_RANGE-5) are both
rejected at compile time.

## 2.9 Type attributes

<!-- R-02-ATTR-1, normal -->
Type attributes are compile-time queries about properties known
from the type definition. They use the single-quote postfix
notation.

```brava
Index'first                  # 0
Index'last                   # 999
Index'range                  # 0..999 (a Range value)
Coordinate'first             # -1e38
Coordinate'last              # 1e38
Coordinate'digits            # 7
Day'first                    # Monday
Day'last                     # Sunday
Day'range                    # Monday..Sunday (a Range value)
```

<!-- R-02-ATTR-2, normal -->
Nine type attributes are defined: `'first`, `'last`, `'range`,
`'digits`, `'name`, `'ordinal`, `'count`, `'bits` (R-02-ATTR-13), and
`'code` on `code` enumerations (R-02-CODE-3). A member's place in its declaration is `'ordinal` and the
next or previous value is `Discrete.succ` / `Discrete.pred` (§17.6); there is
no `'pos` and no `'succ`. One further type attribute,
`'try`, is a run-time narrowing, not a query (R-02-ATTR-12). Two attributes exist on a type
parameter only, in the body of its function: `U'unit`, the unit operand of `U` (R-02-UNIT-12),
and `U'symbol`, the text a formatted quantity of `U` ends with (R-17-NUMBER-9). Two further attributes are
not type attributes but contract attributes, legal only in `ensure`
clauses: `f'result` (the function's result) and `p'old` (a `mutable`
parameter's entry value), §11.1.4.

<!-- R-02-ATTR-3, normal -->
`'first`, `'last`, `'range`, `'digits`, and `'count` are queried
on types. `'count` returns the cardinality of a discrete type —
the number of values in its range.

```brava
Day'count                    # 7
Index'count                  # 1000 (range 0..999)
Boolean'count                # 2
Byte'count                   # 256
```

<!-- R-02-ATTR-4, normal -->
`'count` is valid on integer ranges, discrete unions (enumerations),
Byte, and Boolean; `'first`, `'last`, `'range` and `'ordinal` on a
union are valid only if it is discrete (R-05-INLINE-7); `'code` only on
a `code` enumeration and its members (R-02-CODE-3), else `E_ATTR`.

<!-- R-02-ATTR-5, robust, E_ATTR -->
`'count` is not valid on real types or on `Integral` (which
has no bounds), nor on String (unbounded in length).

<!-- R-02-ATTR-6, robust, E_ATTR -->
`'first`, `'last`, `'range`, and `'count` are not valid on
`Integral` (R-02-COUNT-9). Querying any of these is a compile
error.

<!-- R-02-ATTR-7, normal -->
`'name` is queried on enumeration variant **literals** and
returns the variant's name as a compile-time `String` constant.

```brava
Monday'name                  # "Monday"
Hearts'name                  # "Hearts"
LABEL: String = Red'name     # compile-time constant "Red"
```

<!-- R-02-ATTR-8, robust, E_ATTR -->
`'name` is only valid on literal variants, not on variables or
expressions. For runtime conversion of an enumeration variable to
its name, use `Discrete.image` (§17.6).

```brava
today: Day = current_day()
label: String = Discrete.image(today)
```

<!-- R-02-ATTR-9, normal -->
`'ordinal` is queried on enumeration variant literals and returns
the variant's 1-based position in its declaration as a
compile-time `Integral`.

```brava
Monday'ordinal               # 1
Sunday'ordinal               # 7
Hearts'ordinal               # 1   (first variant of Suit)
```

<!-- R-02-ATTR-10, robust, E_ATTR -->
`'ordinal` is only valid on literal variants. For runtime
conversion of an enumeration variable to its position, use
`Discrete.ordinal` (§17.6).

<!-- R-02-ATTR-13, robust, E_ATTR -->
**`'bits`** is queried on an integer range type, a word type or a
`Hardware` type and returns the number of bits in its representation,
a static `Integral`:

- an integer range `a..b` with `a >= 0` needs the bits of `b`'s binary
  magnitude (at least 1): `Byte'bits` and `Bits.Word64'bits` are 8 and
  64, a range `0..1` gives 1;
- an integer range with `a < 0` needs the smallest two's-complement
  width `n` with `-(2 ** (n - 1)) <= a` and `b <= 2 ** (n - 1) - 1`:
  `-128..127` gives 8;
- a `Hardware` type has its fixed width (`Hardware.Uint32'bits` is 32);
  for `Hardware.Pointer`, `CInt` and `CLong` it is the target's
  (§17.27), usable only inside gateways (R-16-HWTYPE-1).

For range types the value follows from the declared bounds alone, not
from the storage the compiler chooses, so it is the same on every
target (R-00-VERIFY-8). `'bits` on any other type — an enumeration,
`Boolean`, a real type, `Integral`, `String` — is a compile error,
`E_ATTR`.

```brava
type Sample is -2048..2047
Sample'bits                  # 12
Byte'bits                    # 8
```

<!-- R-02-ATTR-11, normal -->
Attributes are compile-time constants and can be used anywhere a
constant is expected. `'range` produces a Range value (§9.5). The
exception is `'try` (R-02-ATTR-12), which takes a run-time argument.

<!-- R-02-ATTR-12, normal -->
**Total narrowing: `T'try(x)`.** For a range or real type `T` and a
value `x` for which `T(x)` is a legal (exact) conversion
(R-02-CONV-1, R-02-CONV-7), `T'try(x)` returns an `@T`: the value of
`x` in `T` if it lies in `T`'s range, otherwise `NONE`. It never
panics and needs no proof. It is the one narrowing form: there is no
`Result`-returning variant, since the caller already holds `x` and can
report it. Out-of-range data from outside the program — a parsed
field, a value from a gateway — is therefore an ordinary `NONE`
handled by the caller. A raw `Hardware.Float32` / `Float64` that is
NaN or ±∞ also yields `NONE` (R-16-EXT-3); a `-0.0` yields `+0.0`
(R-02-FLOAT-ZERO-1). For a glyph enumeration `T` and a `CodePoint`
`x`, `T'try(x)` is the member whose glyph is `x`, or `NONE`
(R-02-GLYPH-6); for an enumeration subset `S`, `S'try(x)` narrows a
member of the parent (R-02-SUBSET-2). `try` is a reserved word; after
`'` it is the attribute name.

```brava
type Percent is 0..100
type Reading is 0..65_535

group BadReading is Formattable        # a panic payload is Formattable
    value: Reading
end BadReading

raw: Reading = read_count()
share: @Percent = Percent'try(raw)          # 50 gives 50; 150 gives NONE
if not share?
    panic BadReading(value = raw)      # the program's own decision
end if
```

## 2.10 Type conversions

<!-- R-02-CONV-1, normal -->
No implicit conversions. Explicit conversion uses the type name
as a function, and it is **exact**: `T(x)` is legal only where no
precision can be lost — widening a decimal, integer to decimal,
integer to float within the float's exact range, widening a float.
A conversion never changes a unit (§2.14): in `T(x)`, `T'try(x)` and
`round(x, to = T, mode = m)`, `x` is in the unit of `T` (R-02-UNIT-8),
and another unit is reached with `x to U` (R-02-UNIT-9). Each construct
does one thing: `to` changes the unit, `T(x)` the representation,
`round` the precision.

```brava
score:    Index      = 42
position: Coordinate = Coordinate(score)    # exact: 0..999 fits the mantissa
height:   Metres     = Metres(cruise)       # compile error: E_UNIT_MISMATCH (cruise is in feet;
                                            #   write `cruise to Metre`)
```

<!-- R-02-CONV-2, robust, E_UNPROVEN -->
**`T(x)` only where proven.** A conversion `T(x)` compiles only where
the compiler proves that `x` fits `T`, so it can never panic: a value
that did not fit would be a `RangeOverflow`, a logic panic
(R-15-CAT-6), like any other out-of-range binding (R-02-ARITH-5).
Where the proof fails, `T(x)` is rejected with `E_UNPROVEN`, and the
program uses the total narrowing `T'try(x)` (R-02-ATTR-12), writing out
what happens when the value does not fit — which may be an explicit
`panic`.

```brava
type Index   is 0..999
type Reading is 0..65_535
incoming: Reading = read_count()
position: Index   = Index(incoming)    # E_UNPROVEN: incoming is 0..65_535
if incoming <= 999
    here: Index = Index(incoming)      # proven by the guard
end if
maybe: @Index = Index'try(incoming)    # NONE when incoming > 999
```

<!-- R-02-CONV-3, normal -->
Type-name-as-function conversion applies only to integer range
types, real range types (exact and approximate), Byte, Boolean,
`Integral` values, and subtypes of these. The value must be
proven to lie in the target type's range (R-02-CONV-2).

<!-- R-02-CONV-9, robust, E_CONVERSION -->
**Type-name calls: the kind selects the meaning.** A call `X(...)` whose
callee is a type name is parsed as a general call, and its meaning is
fixed by the kind of `X`, found by name lookup (never by spelling):

- a **conversion** (this section) when `X` is an integer range type,
  a `delta` or `digits` type, `Byte`, `Boolean` or `Integral`;
- **field construction** when `X` is a group (§4.1), or a variant
  carrying fields (§5.2);
- a **constructor call** when `X` is a class (§7.4); classes have no
  conversions;
- a **collection literal** when `X` is a collection class (§7.8.1),
  `String` included (`String(Tab, LineFeed)`, R-02-CONV-6);
- a **static literal conversion** when `X` is an enumeration with
  glyphs and the argument is a one-glyph literal: `Base("A")`,
  `CodePoint("a")` denote the member with that glyph, a compile-time
  constant, and a literal that is no member's glyph is rejected with
  `E_GLYPH_NOT_MEMBER` (R-02-GLYPH-5);
- a **glyph conversion** when `X` is `CodePoint` and the argument a
  value of a glyph enumeration (`CodePoint(b)`, R-02-GLYPH-6), and a
  **narrowing** when `X` is an enumeration subset (R-02-SUBSET-2).

Any other call on an enumeration, and any call on a union of existing
types, has no meaning (R-02-CONV-4).

<!-- R-02-CONV-4, robust, E_CONVERSION -->
Apart from the static literal conversion `Base("A")`, the glyph
conversion `CodePoint(b)` and the narrowing to a subset
(R-02-CONV-9), the conversion form does **not** apply to enumeration
types in either direction. Two distinct enumeration types are
unconditionally disjoint: `OtherEnum(v)` where `v` has a
different enumeration type is rejected at compile time with
diagnostic `E_CONVERSION`, and an integer cannot be turned into
an enumeration variant by `EnumName(n)` — the same diagnostic
fires in that direction. Ordinal conversions go through the
`Discrete` package (R-02-CONV-5).

<!-- R-02-CONV-5, normal -->
Enumeration ↔ ordinal conversion is provided exclusively by the
`Discrete` package: `Discrete.ordinal(v)` returns the 1-based
ordinal of an enumeration value; `Discrete.val(T, n)` returns the
variant of `T` at ordinal `n` (panicking if `n` is out of
`1..Discrete.count(T)`). See §17.6.

<!-- R-02-CONV-6, robust, E_CONVERSION -->
`String` is `List(CodePoint)` (R-03-STRING-1), so `String(...)` is a
collection literal of code points (R-07-LIT-2), `String(Tab,
LineFeed)`, and never a conversion: `String(42)` is rejected. To
convert a value to its textual form, use `to_string` from the
`Format` package (§17.5) or an f-string (§3.4); to turn a list of
glyph-enumeration members into text, `Discrete.to_text` (R-02-GLYPH-6).

<!-- R-02-CONV-7, robust, E_CONVERSION_INEXACT -->
**Conversion never rounds.** A conversion `T(x)` that could lose
precision — delta narrowing, delta to integer, float to integer,
integer to float beyond the exact range, float narrowing — is rejected
with `E_CONVERSION_INEXACT`, directing the programmer to `round`. Any
loss of precision is written as a rounding with a named mode.

In a generic body the same holds for a value stored in a type parameter
`U` (R-11-TYPEPARAM-1): a value of a `delta` type, or of a `digits` type of
more than 6 digits, that is bound, returned, passed, stored in a field or an
element, or wrapped in `Ok(...)` where `U` is required is a conversion into a
type the body does not know, which may be a narrower format or a coarser
step. It is `E_CONVERSION_INEXACT` once, at that line of the body, whoever
calls it; the body writes `round(x, to = U, mode = m)` (R-02-CONV-8). A
number literal is judged by its value, and a value already of type `U`
needs nothing.

<!-- R-02-CONV-8, normal -->
**Rounding is named.** `round` (§17.4) has three forms, each with a
mandatory mode and no default:

- `round(x, mode)` — a real (`delta` or `digits`) value to an integer;
  returns an `Integral`, and binding it performs the range
  check (`slot: Index = round(x, Floor)`).
- `round(x, to = T, mode = m)` — to the precision of the real type `T`
  (`price: Currency = round(a * b, to = Currency, mode = HalfEven)`).
  `T` may be a type parameter of the enclosing function whose contract is
  `Approximate` or `Exact`: the rounding is to the precision of the instance's
  type (`round(value * U'unit, to = U, mode = HalfEven)`).
- `round(x, step = s, mode = m)` — a delta value to a multiple of `s`
  of the same type (`p: ChfCash = round(total, step = 0.05, mode =
  HalfUp)`).

The modes are those of `Math.Rounding`: `HalfEven`, `HalfUp` (ties
away from zero), `HalfDown` (ties toward zero), `Floor`, `Ceiling`,
`TowardZero`, `AwayFromZero` — the set of Java's `BigDecimal` and
the IEEE 754-2008 decimal rounding attributes. `Math.quotient` is
itself a named rounding (Euclidean).

## 2.11 Parameterised types — variance

<!-- R-02-VAR-1, normal -->
Parameterised types are **invariant**. `List(Dog)` is not
assignment-compatible with `List(Animal)`, even if `Dog` is a
subtype of `Animal`. This applies to all parameterised types:
`List`, `Set`, `Map`, and programmer-defined parameterised groups
and classes. The one exception is a `List` of an enumeration subset,
which widens to a `List` of its parent (R-02-SUBSET-3).

<!-- R-02-VAR-2, normal -->
Invariance holds because monomorphised representations differ:
`List(Dog)` and `List(Animal)` are laid out and compiled separately
(R-02-VAR-3), so neither can stand for the other. (Values are
immutable, so the classic covariance hole — inserting a `Cat`
through a `List(Animal)` view of a `List(Dog)` — cannot arise; it is
not the reason.)

<!-- R-02-VAR-3, normal -->
Because Brava uses monomorphisation, `List(Dog)` and
`List(Animal)` are different concrete types with no subtype
relationship. Functions that need to accept sequences of related
types should be parameterised with a contract constraint:

```brava
function total_weight(items: List(T: Weighable)) return Weight
    require none
    ensure none
is
    ...
end total_weight
```

## 2.12 Named numbers (universal numerics)

<!-- R-02-NAMEDNUM-1, normal -->
A **named number** is a typeless, static numeric constant at module
scope, written with no type mark:

```brava
MAX = 2_000          # Integral
MIN = -2_000         # Integral
KB  = 1_024
MB  = KB * KB        # named numbers compose; the result stays static
PI  = 3.141_592      # static real
```

Following Ada's named number, an integer-literal / static-integer
initialiser yields a static constant of type **`Integral`**
(R-02-COUNT-1); a real-literal / static-real initialiser yields a
**static real**: an exact rational with no type name, committed to a
`digits` or `delta` type only where it is used. A named number, or an expression
built only from named numbers and literals, is *static*: its arithmetic
is exact and folded at compile time with no width ceiling. A static
value used in a run-time expression is subject to the 128-bit ceiling
of R-02-INT_RANGE-5 there (`2 ** 200` is a legal named number; using it
in a run-time expression is rejected).
An integer named number is not storage of type `Integral` (R-02-COUNT-4):
it has no type mark and no storage, and is folded at each use.

```brava
type Amount is 0 .. MAX        # MAX resolves in the range-bound context
type Signed is MIN .. MAX
amount: Amount = MAX                # binds to Amount at the use site
```

Named numbers are usable in static contexts (range bounds, type
parameters) and in ordinary numeric expressions; negation and
arithmetic over named numbers remain static.

<!-- R-02-NAMEDNUM-3, robust, E_INT_LITERAL_IN_REAL_CONTEXT -->
**Integer named numbers are integers.** An integer named number binds
implicitly only where `Integral` does — to integer range
types (R-02-SUBTYPE_ASSIGN-4). Used where a real (`digits` or `delta`)
value is expected it is rejected with `E_INT_LITERAL_IN_REAL_CONTEXT`;
write the constant with a real literal (`LIMIT = 2_000.0`). An
explicit conversion `T(MAX)` follows §2.10 like any integer value.

<!-- R-02-NAMEDNUM-4, robust, E_NAMED_NUMBER_INEXACT -->
**No silent rounding.** A static real is committed to `digits`
(float) or `delta` (fixed) at the use site, and must be **exactly
representable** in the target type: `HALF = 0.5` binds to any `digits`
or `delta 0.1` type, but `PI` does not bind to a `digits 6` type (the
binary mantissa cannot hold 3.141592 exactly) nor to `delta 0.01`. An
inexact use is rejected with `E_NAMED_NUMBER_INEXACT`; the rounding is
written with its mode (`round(PI, to = Coordinate, mode = HalfEven)`,
§2.10). A value outside the target's range is likewise a compile
error. Representability is checked **only at the concrete use site**,
never at the named-number declaration.

```brava
type Price is delta 0.01 0.0..1_000.0
HALF = 0.5
angle: Coordinate = PI                                    # compile error: inexact
angle: Coordinate = round(PI, to = Coordinate, mode = HalfEven)
price: Price = HALF                                           # exact: accepted
```

<!-- R-02-NAMEDNUM-5, normal -->
**Real literals round to a float type.** A real literal written where a
`digits` type is expected — or a static expression built from literals
alone, with no named number — is rounded once to the nearest value of
that type, ties to even (R-02-FLOAT-ROUNDING): `ratio: Coordinate = 0.1`
is accepted and holds the binary32 value nearest 0.1. The literal is the
programmer's decimal spelling of that float, the familiar meaning of
`0.1` in every language with IEEE floats. A named number carries no
such licence: it is an exact value shared by every use site, so binding
it inexactly is rejected (R-02-NAMEDNUM-4); rounding it is
written. A literal bound to a `delta` type must lie exactly on its grid,
like a named number (R-02-NAMEDNUM-4).

<!-- R-02-NAMEDNUM-2, robust, E_NAMED_NUMBER_NON_NUMERIC -->
Named numbers are **numeric only**. Universality spans only the numeric
tower — integer range types (Byte included) and `Integral` parameters
for integer named numbers, `digits` and `delta` types for static reals.
There is no universal_string: a non-numeric untyped UPPERCASE binding
(`DESIGNER = "Maurice"`, `READY = TRUE`) is rejected with
`E_NAMED_NUMBER_NON_NUMERIC`. Non-numeric constants take the typed
form (`DESIGNER: String = "Maurice"`) — that wants *inference*, a
different mechanism from the numeric *universality* a named number
provides.

<!-- R-02-NAMEDNUM-6, normal -->
**Named quantities.** A named number whose defining expression has a
unit other than one, or is a point (§2.14), is a **named quantity**. It
is static and exact like every named number, takes part in arithmetic
with its unit, and is committed only to a slot of that unit, or of that
scale (R-02-UNIT-8), which must hold it exactly (R-02-NAMEDNUM-4). Its
definition may convert: `to` on a static operand is exact
(R-02-UNIT-10).

```brava
STANDARD_GRAVITY = 9.806_65 * Metre / Second ** 2
SPEED_LIMIT      = 50.0 * Kilometre / Hour to Metre / Second    # 125/9 m/s, exactly
ABSOLUTE_ZERO    = -273.15 * Celsius                             # a point, and a cold one
```

*Non-normative status note.* Named quantities and named points
(R-02-SCALE-2) are implemented, `to` in a definition among them.

## 2.13 Position types

<!-- R-02-POS-1, robust, E_TYPE -->
**`Position(xs)` is the type of the valid positions of `xs`.** For a
parameter or local binding `xs` of a `List` type (a `String` included,
R-03-STRING-1), `Position(xs)` is the type whose values are the
positions `1..count(xs)` of the value bound to `xs` (R-00-INDEX-1); for
an empty list it has no values. Its argument is a binding name: a
field, an element or any other expression is rejected with `E_TYPE`
(bind it to a local first). Positions are typed by their list so that
the relation `i <= count(xs)` lives in a type and a subscript by a
position needs no proof (R-00-VERIFY-4) and nothing from the analysis
(R-00-VERIFY-7). The analysis sees a
position as an integer in `1..MAX_LENGTH` (R-07-COLL-6), or in
`1..n` when the length `n` of `xs` is known. A position is a value
type: a position local reassigns freely, and `mutable` on one only
makes it lendable (R-00-MUTABLE-13), as in `advance(xs, mutable p)` for
`advance(xs: List(T), mutable p: Position(xs))`. Lending `xs` in the
same call kills `p` afterwards, like any loan of `xs` (R-02-POS-6).

<!-- R-02-POS-2, robust, E_TYPE -->
**Widening, never narrowing.** A `Position(xs)` value widens implicitly
to `Integral` — it is a 1-based integer — and so may be passed, compared
or bound wherever an integer is expected (binding it to a range type is
an ordinary proof obligation, R-00-VERIFY-4). No integer narrows
implicitly to a position, nor a position of one list to a position of
another: binding one where a `Position(xs)` is expected is `E_TYPE`.
The narrowing is `Position(xs)'try(n)` (R-02-POS-3).

<!-- R-02-POS-3, normal -->
**Producers.** Positions come only from:

- `xs'range`, the `Range(Position(xs))` value `1..count(xs)`
  (R-09-RANGE-8), so `for i in xs'range` binds `i: Position(xs)`
  (R-10-LOOP-5);
- `first_position(xs)` and `last_position(xs)`, which return
  `@Position(xs)` (`NONE` for an empty list), and `index_of(xs, v)`,
  which returns `@Position(xs)` (R-17-LIST-12);
- the total narrowing `Position(xs)'try(n)`, which returns
  `@Position(xs)`: `n` if it lies in `1..count(xs)`, otherwise `NONE`
  (the R-02-ATTR-12 pattern);
- a function whose result type is `Position(p)` or `@Position(p)`
  (R-11-POSPARAM-1).

<!-- R-02-POS-4, normal -->
**Operations, total by construction.** Positions compare with `==`,
`<>`, `<`, `>`, `<=`, `>=` as integers. For `a, b: Position(xs)`,
`min(a, b)`, `max(a, b)` and `midpoint(a, b)` return a `Position(xs)`;
`midpoint(a, b)` is `lo + (hi - lo) / 2` for `lo = min(a, b)`, `hi =
max(a, b)` (rounded toward `lo`), which lies between two valid positions
and is therefore valid — the step of a binary search. `next(p)` and
`previous(p)` return `@Position(xs)`: `p + 1`, or `NONE` when `p` is the
last position; `p - 1`, or `NONE` when `p` is `1`. Every other
operation — `p + 1`, `p - q`, a mix of positions of different lists —
widens to `Integral` (R-02-POS-2); `Position(xs)'try(n)` comes back.

<!-- R-02-POS-5, normal -->
**Use.** For `p, a, b: Position(xs)`, the subscript `xs[p]`, the
element update `xs[p] = v`, `remove(xs, p)`, `insert(xs, p, v)` and
`slice(xs, a..b)` need no proof: the type discharges the index check
(R-00-VERIFY-4 item 2). With a plain integer index the obligation stands
and is proven from intervals or rejected with `E_UNPROVEN`
(R-09-IDX-1, R-17-LIST-1). `for i in 1..count(xs)` remains an ordinary
range loop over integers (R-09-RANGE-5); a subscript `xs[i]` inside it
is an integer subscript.

```brava
function contains_sorted(xs: List(Score), wanted: Score) return Boolean
    require none
    ensure  none
is
    lowest: @Position(xs) = first_position(xs)
    highest: @Position(xs) = last_position(xs)
    if not lowest? or not highest?
        return FALSE                     # empty list
    end if
    lo: Position(xs) = lowest
    hi: Position(xs) = highest
    while lo < hi
        middle: Position(xs) = midpoint(lo, hi)
        if xs[middle] < wanted           # no proof needed
            above: @Position(xs) = next(middle)
            if not above?
                return FALSE
            end if
            lo = above
        else
            hi = middle
        end if
    end while
    return xs[lo] == wanted
end contains_sorted
```

<!-- R-02-POS-6, robust, E_POSITION_STALE -->
**Positions die with their list's value.** A position is valid for the
value bound to `xs` when it was produced. Any assignment to `xs` makes
every `Position(xs)` binding in scope dead, except the length-preserving
element update `xs[p] = v`; so does a loan of `xs` (`f(mutable xs)`,
R-00-MUTABLE-5), whatever the callee does, and a move out of `xs`
(R-00-MUTABLE-6). The rule is the dead-binding rule of R-00-MUTABLE-20:
where control paths join, a binding dead on any path is dead. A `for`
variable over `xs'range` is dead from an assignment to `xs` in the body
to the end of the loop, in every later iteration too, since the range
was taken from the old value. Reading a dead position is rejected with
`E_POSITION_STALE`; assigning a position of the current value makes the
binding live again.

```brava
mutable names: List(Name) = load_names()
for i in names'range
    names[i] = trimmed(names[i])        # element update: i stays live
end for
found: @Position(names) = index_of(names, "Ada")
names = append(names, "Grace")          # found is dead from here
if found?
    Io.print_line(names[found])            # compile error: E_POSITION_STALE
end if
```

<!-- R-02-POS-7, robust, E_POSITION_ESCAPE -->
**Confinement.** A position type — `Position(xs)`, `@Position(xs)` or
`Range(Position(xs))` — is the type of a local binding, a `for`
variable, a parameter or a function result (or yield element,
R-11-POSPARAM-1) only. It is not the type of a group or class field, a
collection element, a `Map` key or value, a channel payload or a panic
payload, and a nested function may not capture a position binding: any
of these could outlive `xs` or its value. Such a use is rejected with
`E_POSITION_ESCAPE`; store the `Integral` (widened) value instead and
narrow it back with `'try` where it is used.

## 2.14 Units of measure

*Non-normative status note.* This section is specified and partly
implemented: the compiler parses all of its syntax, checks unit and
scale declarations and the `unit` and `scale` clauses (`E_UNIT_DECL`),
evaluates every unit's meaning and every type's unit exactly, and
carries units across package interfaces, and checks every numeric
expression and binding against units (R-02-UNIT-5 to R-02-UNIT-8), and
converts between units with `x to U` (R-02-UNIT-9, R-02-UNIT-10),
scales and points included (R-02-SCALE-1 to R-02-SCALE-4), and gives a
generic function's type parameters their units (R-11-TYPEPARAM-5). The
numeric functions of `Math` have their unit rules (R-17-MATH-16): a root
halves the exponents, `min`, `max` and `clamp` keep the unit, the
trigonometric functions take a plain number or radians, and `exp`, `ln`
and `power` take plain numbers. A unit clause on a group's or a class's
type parameter is rejected (`E_TYPE`) until it is implemented, the rest
of Core's functions carry no unit yet, and a quantity passed to a
plain-number parameter of one of them is rejected
(`E_DIMENSION_MISMATCH`). The reasoning behind the rules is in
[`docs/rationale/37_units_of_measure.md`](../rationale/37_units_of_measure.md).

A numeric type may state what its numbers count. The unit is part of
the type, every operation on quantities is checked against it at compile
time, and it has no run-time representation (R-02-UNIT-11). The rules of
this section are the language's: they hold for a program's own units
exactly as for the catalogue Core supplies in the packages `Si`,
`Customary` and `Information` (§17.51 to §17.53). A program that
declares no unit keeps its meaning, since every number in it has the
unit one (R-02-UNIT-4). Positions on a scale, straight or circular, are
§2.15.

### 2.14.1 Units

<!-- R-02-UNIT-1, normal -->
A **unit declaration** `unit Name as "symbol"` introduces a **base
unit**: a unit that stands for itself and is defined by nothing else.
The `as` part gives the symbol printed when a quantity is formatted
(R-17-FORMAT-6); where it is omitted, the name is the symbol. The name
is a type-category name (§1.1) in the namespace of types: a unit is
declared wherever a type is, belongs to a package zone, and is exported,
imported and qualified like a type (`Si.Metre`, or `Metre` after
`use Si`).

```brava
unit Metre as "m"
unit Pixel as "px"
unit Egg   as "egg"            # counted, not measured; the hen was not consulted
```

<!-- R-02-UNIT-2, robust, E_UNIT_DECL -->
`unit Name as "symbol" is definition` introduces a **defined unit**: an
exact positive multiple of a product of powers of other units. The
definition is written with unit names, integer and real literals, named
numbers, named quantities (R-02-NAMEDNUM-6), the word `pi`, which
denotes π exactly, parentheses, and the operators `*`, `/` and `**`, the
exponent being an integer or a fraction written `(p/q)`. Its arithmetic
is exact at every step: `1 / 100` is one hundredth and `pi / 180` is
exactly that. (R-02-ARITH-2 governs values of integer types; a
definition is evaluated by the compiler and has no type.) A definition
that depends on the unit being declared, directly or through other
units, that is not static, that is not positive, or that contains a
point (R-02-SCALE-2) is rejected with `E_UNIT_DECL`.

```brava
unit Newton     as "N"   is Kilogram * Metre / Second ** 2
unit Foot       as "ft"  is 0.3048 * Metre
unit Revolution as "rev" is 2 * pi * Radian
unit Degree     as "°"   is Revolution / 360
unit PoundForce as "lbf" is Pound * STANDARD_GRAVITY     # a named quantity in a definition
unit Furlong    as "fur" is 660 * Foot                   # a program's own units are declared like Core's
```

<!-- R-02-UNIT-3, normal -->
The **meaning** of a unit is a pair: a **magnitude**, which is a product
of rational powers of primes and of π, and a rational **exponent** for
each base unit. A base unit has magnitude one and the exponent one for
itself; a defined unit has the meaning its definition computes. Two
units are **the same unit** when their meanings are equal, whatever
names they were written with. Two units are **commensurable** when
their base-unit exponents are equal; one is then an exact multiple of
the other. The unit with magnitude one and no base unit is the **unit
one**, written `1`. Every meaning is exact, so the compiler decides
whether two units are the same by comparing them, and the root of every
unit exists.

```brava
unit Joule as "J" is Newton * Metre
unit Watt  as "W" is Joule / Second

# Joule, Newton * Metre and Watt * Second are the same unit.
# Metre and Foot are commensurable and different: one is 0.3048 of the other.
# Metre and Second are neither, and no amount of optimism converts them.
```

### 2.14.2 Quantity types

<!-- R-02-UNIT-4, robust, E_UNIT_DECL -->
An integer range, `delta` or `digits` type declaration may end with
`unit U`. Its values are then **quantities**, numbers of the unit `U`;
its bounds and its delta are numbers of that unit, and the attributes
that yield a value of the type (`'first`, `'last`) yield a quantity.
`U` is a **unit expression**: unit names, the literal `1`, parentheses,
and the operators `*`, `/` and `**`, the exponent being an integer or a
fraction written `(p/q)`. A unit expression holds no number other than
`1`: a multiple of a unit is declared and named (R-02-UNIT-2) before a
type is measured in it, so a kilometre is `Kilometre` and never
`1000 * Metre`. A subtype has the unit of its base. A `unit` clause on a
subtype declaration, or on a declaration that is not numeric, is
rejected with `E_UNIT_DECL`. A numeric type declared without the clause
has the unit one, as have `Integral` and `Byte`.

A unit expression is not a type: a slot is declared with a type, which
states its range and precision, and the unit is one clause of that
statement.

```brava
type Altitude    is delta 0.1 -500.0..20_000.0 unit Metre
type Cruise      is Altitude 8_000.0..13_000.0            # metres, from Altitude
type Speed       is digits 15 0.0..400.0 unit Metre / Second
type Millimetres is 0..60_000 unit Millimetre
type Share       is digits 6 0.0..1.0 unit 1              # a named plain number
type NoiseFloor  is digits 15 0.0..1.0 unit Volt / Hertz ** (1/2)
```

<!-- R-02-UNIT-11, normal -->
A unit has no run-time representation. A quantity is represented
exactly as a value of the same type declared without the clause, in
every position: a local, a parameter, a field, an element of a
collection. A program with units and the same program with every unit
clause removed and every unit name replaced by `1` compute the same
values with the same instructions. The sentence on instructions holds
for units and for straight scales; a modular scale adds the reductions
of R-02-MOD-3 and R-02-MOD-4 and nothing else (§2.15.2).

### 2.14.3 Arithmetic on quantities

<!-- R-02-UNIT-5, normal -->
Every numeric expression has a unit. A numeric literal, a named number
declared without a unit (R-02-NAMEDNUM-1) and a value of a type whose
unit is one are **plain numbers**. A unit name used as an expression,
and a product, quotient or static power of unit names, is a **unit
operand**: it denotes the quantity one of that unit. For a plain number
`n`, `n * U` is `n` as a quantity of the unit `U`; for a quantity `q` of
the unit `U`, `q / U` is its number, plain. Multiplying or dividing by
a unit operand changes what the number counts and leaves the number
itself unchanged, so both are defined for every numeric type, an integer
type included (R-02-ARITH-2).

```brava
type Metres is digits 15 0.0..100_000.0 unit Metre
type Number is digits 15 0.0..100_000.0      # no clause: the unit one
type Tally  is 0..1_000_000

runway: Metres = 2_400.0 * Metre
bare:   Number = runway / Metre              # 2400.0, a plain number
wrong:  Number = runway / Foot               # compile error: E_UNIT_MISMATCH (metres per foot is not one)
tally:  Tally  = size / Octet                # an integer quantity gives its integer, undivided
```

<!-- R-02-UNIT-12, robust, E_ATTR -->
**The unit operand of a type parameter.** In the body of a function, `U'unit`,
for a type parameter `U` declared without a `unit` clause (R-11-TYPEPARAM-5), is
a unit operand like a unit name: the quantity one of `U`'s unit. `n * U'unit` is the plain
number `n` as a quantity of `U`, `q / U'unit` is the number of a quantity `q` of
`U`, and both leave the number unchanged (R-02-UNIT-5, R-02-UNIT-11). It is the way a generic
body writes a number into the unit of a type its caller names, where
no unit name stands (`Number.parse`, R-17-NUMBER-9). `'unit` on any
other operand, a type name or a type parameter whose clause states the unit (there the
unit is named), is `E_ATTR`.

```brava
function fits(n: Reading, to: type U: Approximate) return Boolean
    require none
    ensure  none
is
    return n * U'unit >= U'first and n * U'unit <= U'last    # n as a U, against U's own range
end fits
```

<!-- R-02-UNIT-6, robust, E_UNIT_MISMATCH -->
The operands of `+` and `-` are in the same unit, which is the unit of
the result. The operands of a comparison (`==`, `<>`, `<`, `>`, `<=`,
`>=`, `in`) and the two bounds of a range `a .. b` are in the same unit.
No operand is converted implicitly: a conversion is written
(R-02-UNIT-9), so the place where a number changes is visible in the
source. A plain number against a quantity whose unit is not one is
rejected with `E_UNIT_MISSING`; any other two operands in different
units are rejected with `E_UNIT_MISMATCH` where the units are
commensurable and with `E_DIMENSION_MISMATCH` where they are not. The
literals `0` and `0.0` are the exception: zero is the same amount in
every unit, and the literal is in the unit of the other operand.

```brava
total: Metres = runway + taxiway             # metres and metres
total: Metres = runway + 300.0               # compile error: E_UNIT_MISSING (three hundred what?)
total: Metres = runway + apron               # apron in feet: E_UNIT_MISMATCH, and the diagnostic shows `apron to Metre`
total: Metres = runway + elapsed             # compile error: E_DIMENSION_MISMATCH (no conversion will help, and none is offered)
if speed > 0.0                               # the literal zero is in the unit of speed
```

<!-- R-02-UNIT-7, robust, E_UNIT_EXPONENT -->
The unit of `a * b` is the product of the operands' units, the unit of
`a / b` is their quotient, and the unit of `-a` and `+a` is the unit of
`a`. A product or quotient of quantities is an intermediate like any
other (R-02-ARITH-5): it has the unit computed and no type name. In
`a ** n`, where the unit of `a` is not one, `n` is a static integer and
the unit of the result is the unit of `a` to the power `n`; any other
exponent is rejected with `E_UNIT_EXPONENT`, since the unit of the
result would depend on a run-time value. A root of a quantity is taken
with `Math.sqrt` or `Math.cbrt`, which divide the exponents by two and
by three (R-17-MATH-16); a power with a computed exponent,
`Math.power`, takes plain numbers.

```brava
area:   SquareMetres    = length * width             # m · m
pace:   MetresPerSecond = distance / elapsed         # m / s
energy: Joules          = 0.5 * mass * speed ** 2    # kg · (m/s)², which is the joule
side:   Metres          = Math.sqrt(area)            # (m²) to the power one half
odd:    Joules          = mass * speed ** n          # compile error: E_UNIT_EXPONENT
```

<!-- R-02-UNIT-8, robust, E_UNIT_MISMATCH -->
A value is bound to a slot — an initialisation, an assignment, an
argument, a return value, a field, an element of a collection — only
where its unit is the slot's unit. A plain number bound to a slot whose
unit is not one is rejected with `E_UNIT_MISSING`; any other value is
rejected with `E_UNIT_MISMATCH` where its unit is commensurable with the
slot's and with `E_DIMENSION_MISMATCH` where it is not. The literal zero
is in the slot's unit. This rule is additional to the type rules, which
hold as stated: a named value flows
only to its own type or to an ancestor (R-02-COUNT-8,
R-02-SUBTYPE_ASSIGN-1), so two types of one unit stay distinct, and an
intermediate adopts the slot's type and is proven within its range
(R-02-ARITH-4, R-02-ARITH-5).

```brava
limit: Metres = 5.0                  # compile error: E_UNIT_MISSING
limit: Metres = 5.0 * Metre
total: Metres = 0.0                  # the literal zero is in the slot's unit
burn(4.45)                           # compile error: E_UNIT_MISSING (newton seconds or
                                     # pound-force seconds? an orbiter was lost finding out)
burn(4.45 * Newton * Second)
depth: Height = width                # compile error: E_TYPE, as ever: both metres, different types
```

### 2.14.4 Conversion between units

<!-- R-02-UNIT-9, robust, E_UNIT_CONVERSION -->
`x to U`, where `x` is a quantity and `U` a unit expression
(R-02-UNIT-4) commensurable with the unit of `x`, is the same quantity
expressed in `U`: the number of `x` multiplied by the exact ratio of the
two units. The compiler computes the ratio from the declarations; a
program never writes it. `to` is the only construct that changes a
unit: `T(x)`, `T'try(x)` and `round` leave it as it is (R-02-CONV-1).
`to` binds more loosely than `+` and `-` and more tightly than `&`, `..`
and the comparisons (R-09-PREC-1), and does not associate: its operand
is the whole sum to its left, its unit expression extends over every
`*`, `/` and `**` to its right, and arithmetic continues only in
parentheses. A quantity of a unit commensurable with one becomes a
plain number with `to 1`. A unit `U` that is not commensurable with the
unit of `x` is rejected with `E_UNIT_CONVERSION`.

```brava
# Every type in this example is a `digits` type; exact types follow in R-02-UNIT-10.
height: Metres = cruise to Metre                    # feet in, metres out, and 0.3048 nowhere in sight
Io.print_line(f"{pace to Kilometre / Hour}")        # the same speed, said differently
slope:  Share  = rise / run to 1                    # metres per kilometre, as a plain number
total:  Feet   = (height to Foot) + clearance       # parentheses, to go on computing
Io.print_line(f"{pace to Kilogram}")                # compile error: E_UNIT_CONVERSION (a speed has no weight)
```

<!-- R-02-UNIT-10, robust, E_CONVERSION_INEXACT -->
The arithmetic of `x to U` follows the type of `x`. For an operand of a
`digits` type, the ratio is rounded once to that type's format, ties to
even (R-02-FLOAT-ROUNDING), and `x to U` is one multiplication by it.
For an operand of an integer or `delta` type, `x to U` is an exact
intermediate (R-02-ARITH-5). It is bound to an integer or `delta` slot
only where every value of the operand's type lands on the slot's grid:
with *s* the step of the operand's type (1 for an integer type), *t*
the step of the slot's type and *f* the ratio, where *s·f/t* is an
integer. Otherwise the binding is rejected with `E_CONVERSION_INEXACT`
(R-02-CONV-7), and the program names the rounding with
`round(x to U, mode)` or `round(x to U, to = T, mode = m)`
(R-02-CONV-8), or takes the total form `T'try(x to U)` (R-02-ATTR-12).
A static operand is judged by its own value, as a named number is
(R-02-NAMEDNUM-4). The range of the converted value is the operand's
range multiplied by the ratio, and is proven against the slot like any
binding (R-02-ARITH-4). An irrational ratio, one that contains π or a
root that does not come out, has no exact product: applied to an
operand of an integer or `delta` type it is rejected with
`E_UNIT_CONVERSION_IRRATIONAL`, and the conversion is made on a value
of a `digits` type.

```brava
type Feet   is 0..60_000 unit Foot
type Metres is delta 0.0001 0.0..20_000.0 unit Metre

height: Metres = cruise to Metre                   # accepted: 0.3048 m per foot lands on the 0.0001 m grid
back:   Feet   = height to Foot                    # compile error: E_CONVERSION_INEXACT
back:   Feet   = round(height to Foot, HalfEven)   # the rounding has a name, and it is on the page
weeks:  Weeks  = 7 * Day to Week                   # a static operand, judged by its value: exactly one
```

## 2.15 Scales

*Non-normative status note.* The straight scales of §2.15.1 are specified
and implemented as far as §2.14 says. The modular scales of §2.15.2 are
implemented (finding #2635). The reasoning is in
[`docs/rationale/38_modular_scales.md`](../rationale/38_modular_scales.md).

A scale is a way of reading positions. It is straight (a line with a zero,
§2.15.1) or modular (a circle with a zero and a cut, §2.15.2). Scales are
layered on units (§2.14), and each layer answers one question: a unit says
what a number counts, a scale says whether it is a position or an amount
and where zero is, and `modulo` says whether the space is a line or a
circle. A scale needs no unit of measure: a ring-buffer slot is a
position counted in the unit one.

### 2.15.1 Points and scales

<!-- R-02-SCALE-1, robust, E_UNIT_DECL -->
A **scale declaration** `scale Name as "symbol" unit U` introduces a
**scale**: a way of reading positions, with the unit `U` for its steps
and a zero of its own. With the clause `from Other + q` or
`from Other - q`, where `Other` is a scale and `q` a static exact
quantity commensurable with `U`, written as a unit's definition is
(R-02-UNIT-2), the zero of the new scale lies `q` above or below the
zero of `Other`. The two scales are then **related**, and so is every
pair of scales connected through such clauses; a scale declared without
`from` is related to no scale declared before it. The name of a scale
is a type-category name in the namespace of types, like a unit's
(R-02-UNIT-1), and the `as` part gives its symbol in the same way. An
offset that is not static and exact or not commensurable with `U`, and
a `from` clause that depends on the scale being declared, are rejected
with `E_UNIT_DECL`. A scale is **straight** unless its declaration states
`modulo` (R-02-MOD-1); the rules of this subsection are those of a
straight scale, and a modular scale follows R-02-MOD-1 to R-02-MOD-7
where they differ, a `from` clause relating two straight scales or two
modular scales of one period and no other pair.

```brava
scale Celsius      as "°C" unit Kelvin
scale Fahrenheit   as "°F" unit Rankine from Celsius - 32 * Rankine
scale MeanSeaLevel unit Metre
scale GroundLevel  unit Metre         # no relation to MeanSeaLevel, and the compiler will not invent one
```

<!-- R-02-SCALE-2, robust, E_UNIT_DECL -->
An integer range, `delta` or `digits` type declaration may end with
`scale S` in place of `unit U`. Its values are **points**: readings on
`S`, its bounds and its delta being readings and steps of `S`. A
quantity that is not a point is an **amount**. A subtype has the scale
of its base, and a `scale` clause is rejected where a `unit` clause is
(`E_UNIT_DECL`, R-02-UNIT-4). For a plain number `n`, `n * S` is the
point that reads `n` on `S`; for a point `p` of `S`, `p / S` is its
reading, a plain number. The name of a scale appears in an expression
in these two forms and after `to` (R-02-SCALE-4), and nowhere else. On a
modular scale `n * S` is the point that reads the residue of `n`
(R-02-MOD-3), and a `delta` or `digits` type on it takes its bounds from
the scale and writes none (R-02-MOD-2).

```brava
type Cabin  is delta 0.1 -60.0..60.0 scale Celsius
type Tenths is delta 0.1 -60.0..60.0         # no clause: plain numbers

noon:    Cabin  = 21.5 * Celsius
reading: Tenths = noon / Celsius             # 21.5, a plain number
```

<!-- R-02-SCALE-3, robust, E_POINT_ARITHMETIC -->
For points `p` and `q` of one straight scale `S` and an amount `d` in the unit of
`S`: `p - q` is an amount in the unit of `S`; `p + d`, `d + p` and
`p - d` are points of `S`; and `p` and `q` compare (`==`, `<>`, `<`,
`>`, `<=`, `>=`, `in`). Every other arithmetic use of a point — the sum
of two points, a product, a quotient other than `p / S`, a power, a
negation — is rejected with `E_POINT_ARITHMETIC`. On a modular scale the
forms of the first sentence are those of R-02-MOD-3 to R-02-MOD-5, and the
sentence on every other use holds as it stands. Points of different
scales in one operation are rejected with `E_SCALE_MISMATCH`: one of
them is first read on the other's scale (R-02-SCALE-4). A point is
bound only to a slot of its own scale (R-02-UNIT-8); a point bound
where an amount is required, or an amount where a point is, is rejected
with `E_POINT_MISMATCH`. The literal zero is an amount and never a
point: the zeros of two scales are different places.

```brava
type Kelvins is delta 0.01 0.0..1_000.0 unit Kelvin

rise:  Kelvins = noon - dawn                 # how much warmer: an amount
later: Cabin   = noon + 2.0 * Kelvin         # warmer still: a point
sum:   Cabin   = noon + dawn                 # compile error: E_POINT_ARITHMETIC (two afternoons do not make a temperature)
cold:  Cabin   = 0.0                         # compile error: E_POINT_MISMATCH (zero of what?)
```

<!-- R-02-SCALE-4, robust, E_SCALE_MISMATCH -->
For a point `p` and a scale `S` related to the scale of `p`, `p to S` is
the same point read on `S`: the exact affine map the two declarations
determine, from the ratio of the units and the offset between the
zeros. Its exactness follows R-02-UNIT-10, the offset included. On a
modular scale the point is then reduced into the residues of `S`
(R-02-MOD-6). A scale
that is not related to the scale of `p` is rejected with
`E_SCALE_MISMATCH`; a point converted to a unit, or an amount converted
to a scale, with `E_POINT_MISMATCH`.

```brava
type Oven is delta 0.01 -100.0..600.0 scale Fahrenheit

american: Oven    = noon to Fahrenheit       # 21.5 °C is 70.70 °F exactly, on a 0.01 °F grid
absolute: Kelvins = noon - ABSOLUTE_ZERO     # an absolute temperature is one subtraction
datum:    Cabin   = noon to MeanSeaLevel     # compile error: E_SCALE_MISMATCH
```

### 2.15.2 Modular scales

Some quantities live on a circle: a compass heading, a phase, a time of
day, a ring-buffer slot, a TCP sequence number. A scale declared `modulo`
is a circle of circumference *P*, its **period**, with a zero and a
**cut**, the place where its readings start. Its points are the points of
the circle; its amounts are ordinary amounts in the unit of the scale, on
a line, unbounded by the period. Three things follow. A point plus an
amount is a point, always. The difference of two points is a residue
class, a number only once a representative is chosen, so it is asked for
by name. And no total order on a circle exists, because any order depends
on where the cut lies, so the comparison operators are not offered.

<!-- R-02-MOD-1, robust, E_UNIT_DECL -->
A scale declaration may state `modulo P` after its unit, where `P` is a
static, exact, positive quantity commensurable with the unit of the
scale, written as a unit's definition is (R-02-UNIT-2). The scale is then
**modular** with **period** `P`, and its points are the points of a
circle of circumference `P`. Each point has one **residue**: its reading
in `[0, P)`, or, where the declaration adds `centred` after the period,
in `(-P/2, P/2]`, the point exactly opposite the zero reading `+P/2`. The
**cut** is the place where the residues start: the zero of the scale, or
opposite it with `centred`. A scale declared without `modulo` is
**straight**. A `from` clause relates two straight scales, or two modular
scales whose periods are the same quantity, written in whatever units; a
scale so related has its own zero and its own cut, and the two move
together. Any other `from` clause, a `centred` without `modulo`, and a
period that is not static, exact, positive and commensurable, are
rejected with `E_UNIT_DECL`.

```brava
scale Compass   as "°"  unit Degree modulo 360 * Degree           # residues [0, 360)
scale Longitude as "°E" unit Degree modulo 360 * Degree centred   # residues (-180, 180]: the antimeridian reads +180
scale ClockHour         unit Hour   modulo 24 * Hour
scale Slot              unit 1      modulo 1024
scale Astern            unit Degree modulo 360 * Degree from Compass + 180 * Degree   # reads 0 where Compass reads 180
scale Winding           unit Degree modulo 360 * Degree from Compass - 90 * Degree
scale Turning           unit Radian modulo 2 * pi * Radian
scale Ground            unit Metre  modulo 100 * Metre from MeanSeaLevel + 0 * Metre  # compile error: E_UNIT_DECL (a circle is not related to a line)
```

<!-- R-02-MOD-2, robust, E_MODULO_RANGE -->
A type on a modular scale holds every residue of its scale. A `delta` or
`digits` type on a modular scale is declared without a range, in the form
`type T is delta D scale S` or `type T is digits N scale S`; the scale
supplies the range. An integer type on a modular scale is declared with
the range of its residues, `'first` being the first residue and
`'last - 'first + 1` the period in steps; any other range is rejected
with `E_MODULO_RANGE`, and the message gives the range expected. For an
integer or `delta` type the period is a whole number of the type's steps,
or the declaration is rejected with `E_MODULO_GRID`. `'first` and `'last`
are the least and the greatest residue the type holds; for a `digits`
type the open end of the residues is the neighbouring value of the
format. A subtype of such a type is declared with a range `a..b`,
`a <= b` in residue order, and is an arc of the circle: a straight piece
of it, and not itself modular. A sum bound to a subtype is proven in range
as any binding is (R-02-ARITH-4); the totality of R-02-MOD-3 belongs to
the full circle.

```brava
type Heading   is delta 0.001 scale Compass          # [0, 360) on a 0.001 grid
type Lon       is digits 15 scale Longitude
type HourOfDay is 0..23 scale ClockHour              # one period, checked
type Morning   is HourOfDay 6..11                    # an arc: an ordinary subtype
type Wrong     is 0..24 scale ClockHour              # compile error: E_MODULO_RANGE (24 is 0 again)
type Phase     is delta 0.001 scale Turning          # compile error: E_MODULO_GRID (no grid holds 2π)
```

<!-- R-02-MOD-3, normal -->
For a point `p` of a modular scale `S` and an amount `d` in the unit of
`S`, `p + d`, `d + p` and `p - d` are the point reached by walking `d`
along the circle from `p`, represented by its residue. For a plain number
`n`, `n * S` is the point whose reading is `n`, represented by the
residue of `n`, whether `n` is a literal or computed; `p / S` is the
residue of `p` as a plain number. These expressions are total: their
results are always values of the type, and binding them to that type
carries no range obligation, no panic site and no proof. Binding them to
a subtype is proven as any binding is (R-02-ARITH-4). On a `digits` type
the sum is the IEEE sum, rounded once, then reduced; a reduced value that
rounds to the period is the first residue.

```brava
a: Heading = 350.0 * Compass
h: Heading = a + 30.0 * Degree                # 20.000°: wrapped, nothing to prove
w: Heading = 725.0 * Compass                  # 5.000°
s: Slot    = head + 1                         # 0 when head is 1023
m: Morning = hour + 1 * Hour                  # compile error: E_UNPROVEN (the sum may leave 6..11)
```

<!-- R-02-MOD-4, robust, E_MODULAR_DIFFERENCE -->
For points `p` and `q` of one modular scale with period `P`,
`ahead(p, to = q)` is the amount `a` in `[0, P)` and `nearest(p, to = q)`
the amount `a` in `(-P/2, P/2]` such that walking `a` from `p` reaches
`q`; on an integer or `delta` type, `p + a == q`. Points exactly opposite
are `P/2` apart in either direction, and `nearest` reads `+P/2` there, as
a `centred` scale does. On a `digits` type, `nearest` is the IEEE
difference of the two readings, rounded once, moved by `P` where it lies
outside `(-P/2, P/2]`, and `ahead` is that difference with `P` added where
it is negative, a sum that rounds to `P` being the greatest value of the
format below `P`. Each result is an intermediate in the unit of the scale
(R-02-ARITH-5). The second point is the named argument `to`; a call that
passes it positionally is rejected with `E_MODULAR_DIRECTION`, since the
answer points one way or the other and the call states which. The
expression `p - q` on points of a modular scale is rejected with
`E_MODULAR_DIFFERENCE`, and the message offers `ahead(q, to = p)` and
`nearest(q, to = p)`.

```brava
t: Turn  = nearest(a, to = 10.0 * Compass)    # +20.000°: the short way round, signed
g: Delay = ahead(19 * ClockHour, to = 7 * ClockHour)   # 12 h: forward only, as alarm clocks are
d = a - h                                     # compile error: E_MODULAR_DIFFERENCE
u: Turn = nearest(a, 10.0 * Compass)          # compile error: E_MODULAR_DIRECTION
```

<!-- R-02-MOD-5, robust, E_MODULAR_ORDER -->
Points of a modular scale compare with `==` and `<>` on an integer or
`delta` type, and with no other operator; on a `digits` type `==` is
`E_FLOAT_EQUALITY` as on every approximate type (R-06-BUILTIN-2), and two
points are compared through the amount between them. The operators `<`,
`<=`, `>`, `>=`, a range `p..q` used as a value, `in` with such a range,
and `min`, `max` and sorting on modular points are rejected with
`E_MODULAR_ORDER`; the message offers `nearest(p, to = q) > 0` and
`within`. `within(p, a, to = b)` is `ahead(a, to = p) <= ahead(a, to = b)`:
the arc walked forward from `a` to `b`, both ends included, and across the
cut where it crosses it; its last point is the named argument `to`
(`E_MODULAR_DIRECTION`). For an integer type `T` on a modular scale,
`T'range` and `for x in T'range` visit every residue once, from the first.

```brava
if nearest(last_seen, to = packet) > 0                   # newer, in the sense of RFC 1982
if within(h, 350.0 * Compass, to = 10.0 * Compass)       # the 20° around north, not the 340° the other way
if a < h                                                 # compile error: E_MODULAR_ORDER
```

<!-- R-02-MOD-6, robust, E_SCALE_MISMATCH -->
`p to S` converts between related modular scales by R-02-SCALE-4, the
result being reduced into the residues of `S`. A modular and a straight
scale are never related (R-02-MOD-1), so `to` between them is rejected
with `E_SCALE_MISMATCH`, and the message names `p / S` and `n * S`: a
point crosses between them through its reading.

<!-- R-02-MOD-7, normal -->
`T(x)` and `T'try(x)` on a type `T` on a modular scale take a point of
that scale and leave the scale as it is (R-02-CONV-1); a plain number is
no point and is rejected as for any scale (`E_UNIT_MISSING`,
R-02-UNIT-8). A reading that enters the program as data, through
`Discrete.parse`, `Discrete.try_parse`, `Json.decode_as` or
`Layout.decode`, is a value of `T` where it is one of the residues of `T`
and is rejected otherwise, as an out-of-range value of any bounded type
is (`parse`: `AssertError`, `try_parse`: `Err`, `decode_as`:
`OutsideType`, `decode`: `OutOfRange`); it is not reduced, and a reading
that is a residue keeps its value, `359` on `0..359` and `-90` on a
centred circle alike. A rounding to a coarser type on the scale,
`round(x, to = T, mode = m)`, that reaches the period is out of range in
the same way (`RangeOverflow`). Reduction belongs to the arithmetic the
program writes (`p ± d`, `n * S`), where wrapping is the meaning. A point
prints as its residue and the symbol of its scale (R-17-FORMAT-6).

```brava
use Discrete

type Bearing is 0..359 scale Compass

fine:  Result(Bearing, String) = try_parse(Bearing, "359")   # Ok: 359
north: Result(Bearing, String) = try_parse(Bearing, "360")   # Err: not a residue, and not 0
wrap:  Bearing                 = 360 * Compass               # 0: the program says so
bad:   @Bearing                = Bearing'try(360)            # compile error: E_UNIT_MISSING (360 of what?)
```

<!-- R-02-MOD-8, normal -->
Two built-in contracts are satisfied by definition and never declared.
`Modular` is satisfied by every type on a modular scale and by every
cyclic enumeration: it provides `ahead`, `nearest` and `within`
(R-02-MOD-4, R-02-MOD-5), and `==` where the type is `Equatable`.
`Cyclic` is satisfied by every integer type on a modular scale and by
every enumeration declared `Cyclic` (R-02-CYCLIC-1): it adds a `succ` and
`pred` that wrap, and `Discrete.advance` and `Discrete.arc` (R-17-DISC-5).
A `Cyclic` type is `Modular`. In a generic body the result of `ahead` or
`nearest` on `T: Modular` is an intermediate in the unit of `T`
(R-11-TYPEPARAM-5), and a plain number of steps for a cyclic enumeration.
No contract that a type on a modular scale satisfies provides `<`, `min`
or `max`, so `sort`, `largest` and every function that asks for
`Comparable` reject such a type (`E_CONTRACT_MISSING`).

```brava
function is_news(last: T: Modular, candidate: T) return Boolean
    require none
    ensure  none
is
    return nearest(last, to = candidate) > 0
end is_news
```
