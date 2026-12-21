## 17.4 Math

<!-- R-17-MATH-1, normal -->
Pure mathematical functions, written in Brava (R-00-NOC-1). The
elementary functions are correctly rounded over their whole domain
(R-02-FLOAT-REPRO-2). Integer / range operands are
handled by `quotient` and `remainder` (the `/` and `mod`
operators do not apply to these types — §1.5.2, §9.7). All
other functions are generic over the caller's type through the
built-in contracts `Numeric`, `Approximate` and `Exact` (R-06-STD-3,
R-07-PARAM-5), so each result keeps its argument's precision and
range; no signature is written against one real type.

For the prover (R-00-VERIFY-5): `abs(x)` of a float is a value of `x`'s type
whose interval is that of `|x|` (`x`'s own interval when it has one sign, else
`0 .. max(-lo, hi)`), so binding it to that type proves whatever the interval
of `x` allows. `quotient(x, c)` by a positive literal `c` satisfies
`c * q <= x <= c * q + c - 1` (Euclidean division), a relation the prover reads
whether the quotient is bound to a name or returned.
`fma(x, y, z)` of floats is `x * y + z` rounded once: its interval is the
exact `x * y + z` at the corners of the operands' ranges, rounded, and a call
whose interval may reach ±∞ is rejected with `E_FLOAT_CEILING`
(R-02-FLOAT-CEILING), as a product or a sum is; the result is then bound to the
call's type (R-17-MATH-1).

```brava
package Math is
public

    # Integer quotient and remainder (Euclidean).
    # Both require b <> 0 (DivisionByZero is a logic panic, R-09-DIV-2).
    # `quotient(a, b)` is the unique integer Q such that
    # a = Q * b + R with R in 0..|b|-1.
    # `remainder(a, b)` returns R, always in 0..|b|-1.
    function quotient(a: T: Discrete, b: T) return T
        require b <> 0
        ensure  a == quotient'result * b + remainder(a, b)

    function remainder(a: T: Discrete, b: T) return T
        require b <> 0
        ensure  remainder'result >= 0 and remainder'result < abs(b)

    # Absolute value.
    function abs(x: T: Numeric) return T
        require none
        ensure  abs'result >= 0

    # Min / max (on any Comparable).
    function min(a: T: Comparable, b: T) return T
        require none
        ensure  none
    function max(a: T: Comparable, b: T) return T
        require none
        ensure  none

    # Clamping.
    function clamp(x: T: Comparable, low: T, high: T) return T
        require low <= high
        ensure  clamp'result >= low and clamp'result <= high
    function clamp(x: T: Comparable, r: Range(T)) return T
        require not is_empty(r)
        ensure  clamp'result in r

    # Powers and roots (approximate real types). Domain limits are
    # `require` clauses proven at each call site (R-17-MATH-2..4,
    # R-02-FLOAT-NAN); there is no run-time NaN check.
    function sqrt(x: T: Approximate) return T
        require x >= 0.0
        ensure  sqrt'result >= 0.0
    function cbrt(x: T: Approximate) return T
        require none
        ensure  none
    # Fused multiply-add: a * b + c with one rounding, bit-identical on
    # every target (allowlisted intrinsic, R-16-INTR-PURE-3).
    function fma(a: T: Approximate, b: T, c: T) return T
        require none
        ensure  none
    # A real exponent needs a positive base; the result is finite
    # (x ** y = exp(y * ln(x)), y * ln(x) <= 709.78271289338: exp's
    # bound less the two roundings of the clause, R-17-MATH-11) and not
    # negative (it may round to 0.0). The bound is written so that no operation overflows
    # (R-02-FLOAT-CEILING): |ln(x)| <= 750, the product is formed for
    # |y| <= 1.0e305 only, and past that the bound is divided by y.
    function power(base: T: Approximate, exponent: T) return T
        require base > 0.0
        require (exponent >= -1.0e305 and exponent <= 1.0e305 and
                 exponent * ln(base) <= 709.78271289338) or
                (exponent > 1.0e305 and ln(base) <= 709.78271289338 / exponent) or
                (exponent < -1.0e305 and ln(base) >= 709.78271289338 / exponent)
        ensure  power'result >= 0.0 and power'result <= 1.7976931348623157e308
    # Integer exponent: n is an Integral, not a placeholder. The bound
    # is the one of |base| ** n, written as the real exponent's.
    function power(base: T: Approximate, n: Integral) return T
        require base <> 0.0 or n > 0
        require base == 0.0 or
                (n >= -1.0e305 and n <= 1.0e305 and n * ln(abs(base)) <= 709.78271289338) or
                (n > 1.0e305 and ln(abs(base)) <= 709.78271289338 / n) or
                (n < -1.0e305 and ln(abs(base)) >= 709.78271289338 / n)
        ensure  (base < 0.0 or power'result >= 0.0) and
                power'result >= -1.7976931348623157e308 and
                power'result <= 1.7976931348623157e308

    # Sign: -1, 0 or 1 (any numeric type, delta included).
    function sign(x: T: Numeric) return Integral
        require none
        ensure  sign'result >= -1 and sign'result <= 1

    # Trigonometry (approximate real types, radians). sin and cos lie
    # in -1..1. tan keeps its argument inside the principal branch
    # (-π/2, π/2), bounded by the binary64 value nearest π/2 inside it
    # (R-17-MATH-4); there |tan x| < 1.7e16.
    function sin(x: T: Approximate) return T
        require none
        ensure  sin'result >= -1.0 and sin'result <= 1.0
    function cos(x: T: Approximate) return T
        require none
        ensure  cos'result >= -1.0 and cos'result <= 1.0
    function tan(x: T: Approximate) return T
        require x >= -1.5707963267948966 and x <= 1.5707963267948966
        ensure  tan'result >= -1.7e16 and tan'result <= 1.7e16
    function asin(x: T: Approximate) return T
        require x >= -1.0 and x <= 1.0
        ensure  none
    function acos(x: T: Approximate) return T
        require x >= -1.0 and x <= 1.0
        ensure  none
    function atan(x: T: Approximate) return T
        require none
        ensure  none
    function atan2(y: T: Approximate, x: T) return T
        require none
        ensure  none

    # Exponential and logarithmic (approximate real types). exp's
    # bound is ln of the largest binary64 value, rounded down to
    # FDLIBM's threshold (R-17-MATH-11).
    function exp(x: T: Approximate) return T
        require x <= 709.782712893384
        ensure  exp'result >= 0.0
    function ln(x: T: Approximate) return T
        require x > 0.0
        ensure  none
    function log10(x: T: Approximate) return T
        require x > 0.0
        ensure  log10'result >= -324.0 and log10'result <= 309.0
    function log2(x: T: Approximate) return T
        require x > 0.0
        ensure  log2'result >= -1075.0 and log2'result <= 1025.0

    # Rounding (real types: delta and digits). Every rounding names
    # its mode; there is no default (R-17-MATH-9).
    type Rounding is (HalfEven, HalfUp, HalfDown, Floor, Ceiling,
                      TowardZero, AwayFromZero)
    # Same type, integral value (exact).
    function floor(x: T: Numeric) return T
        require none
        ensure  none
    function ceil(x: T: Numeric) return T
        require none
        ensure  none
    function truncate(x: T: Numeric) return T
        require none
        ensure  none
    # Real to integer: the rounded value, range-checked where bound.
    function round(x: T: Numeric, mode: Rounding) return Integral
        require none
        ensure  none
    # Real to the precision of the real type U, passed as the type
    # parameter `to` (R-11-TYPEPARAM-1):
    # round(a * b, to = Currency, mode = HalfEven).
    function round(x: T: Numeric, to: type U: Numeric, mode: Rounding) return U
        require none
        ensure  none
    # Delta to a multiple of `step`, same type:
    # round(total, step = 0.05, mode = HalfUp).
    function round(x: T: Numeric, step: T, mode: Rounding) return T
        require step > 0.0
        ensure  none

    # Constants: static reals (named numbers, R-02-NAMEDNUM-1), exact
    # rationals to 40 digits, committed only where used; binding one to
    # a type that cannot hold it exactly needs a named rounding
    # (R-02-NAMEDNUM-4): round(PI, to = Coordinate, mode = HalfEven).
    PI    = 3.141_592_653_589_793_238_462_643_383_279_502_884_197
    EULER = 2.718_281_828_459_045_235_360_287_471_352_662_497_757
    TAU   = 6.283_185_307_179_586_476_925_286_766_559_005_768_394

end Math
```

<!-- R-17-MATH-7, normal -->
- `quotient` and `remainder` are pure; the programmer may call both
  with arbitrary unrelated code between, and both results are correct
  so long as the operands are SSA-equivalent at the two call sites.
  The compiler fuses the pair into a single machine division when
  possible (QoI).
<!-- R-17-MATH-2, robust, E_UNPROVEN -->
`sqrt` requires `x >= 0.0`; a call whose argument is not proven
non-negative is rejected with `E_UNPROVEN` (R-00-VERIFY-4).

<!-- R-17-MATH-3, robust, E_UNPROVEN -->
`ln`, `log10` and `log2` require `x > 0.0`, proven at each call
site.

<!-- R-17-MATH-4, robust, E_UNPROVEN -->
`asin` and `acos` require `-1.0 <= x <= 1.0`; `power` with a real
exponent requires a positive base (a negative base has no real power
in general), with an `Integral` exponent a non-zero base or a positive
exponent; `tan` requires its argument inside
the principal branch, `-1.5707963267948966 <= x <= 1.5707963267948966`
(`tan` keeps returning `T`, with a margin set by the
format). The bound is the binary64 value nearest π/2 inside the branch;
a `digits 1..6` argument is compared after its exact widening to
binary64 (R-17-MATH-14), so the clause admits exactly the values of
either format strictly between -π/2 and π/2, and no others: the
binary32 value nearest π/2, 1.5707964, lies beyond it. Each is proven
at the call site; none is a run-time check.

<!-- R-17-MATH-11, normal -->
**Results must fit.** Every function of this package returns a value
of its argument type `T`, bound like any return (R-02-ARITH-4). The
functions are generic, so the obligation belongs to each instance,
where `T`'s range is known (R-11-TYPEPARAM-4, R-00-VERIFY-6). The
condition under which a result fits is stated by the function, as
`require` clauses over its arguments and `T'first` / `T'last` — for
`exp`, `x <= ln(T'last)`. The caller proves them at the call site like
any precondition, and the instance's body proves its return from
them. An instance whose result could still fall outside `T` (or, for
`exp` and `power`, overflow the format, R-02-FLOAT-CEILING) is rejected
with `E_UNPROVEN`, reported at the call that creates it.

The listing states the clauses of `sin`, `cos` and `tan` (their
results, as `ensure`s), of `exp` (`x <= 709.782712893384`, ln of
the largest binary64 value rounded down to FDLIBM's threshold) and of
`power` (the power is `exp(y * ln(x))`, and
its result is finite; `ensure` states the result's sign and range),
written for the binary64 format. Its overflow bound is
`exponent * ln(base) <= 709.78271289338` (`n * ln(abs(base))` for an
`Integral` exponent): exp's bound `709.782712893384` is `1024 · ln 2`
rounded, so with it `power(2.0, 1024.0)` (`2^1024`, past the format)
would satisfy the clause. The clause reads two rounded values, `ln(base)`
(correctly rounded, R-17-MATH-12) and the product, each within half an
ulp (and, for an `Integral` `n` past `2^53`, its conversion), so its value may lie `2^-51` (relative) below the exact
`y · ln(x)`; the bound is below `ln(2^1024 - 2^970)` (the overflow
threshold of round to nearest) by more than that, `3.6e-12`, so every
admitted exact power rounds to a finite value (task S4k). The
`require` states that bound without an operation that can overflow
(R-02-FLOAT-CEILING, task S4i): `ln` lies in `-750.0..712.0`, so the
product is formed only for `|y| <= 1.0e305`; past it the condition is
`ln(base) <= 709.78271289338 / y` (`>=` for a negative `y`), a quotient
of at most `7.1e-303` in magnitude. On every finite argument it is
equivalent to the product condition: a nonzero `ln(base)` is at least `1.1e-16` in
magnitude, so past `1.0e305` both forms hold exactly when the product's
sign is not positive.

*Non-normative status note.* The listing does not yet state the clauses
of the other functions, nor any clause over `T'first` / `T'last`: the
library bodies are written over `Real64` (R-02-FLOAT-REAL-1), where
`T` is not in scope. Until they are, a result is known only as a finite
value of the format (or by the function's `ensure`), and an instance
whose result might not fit `T` is rejected whatever the argument, as
`abs` at a type whose range is not symmetric is.

<!-- R-17-MATH-13, normal -->
**Maths on decimals.** For `Exact` (`delta`) types, `Math` provides
`abs`, `min`, `max`, `sign`, `clamp`, and the roundings `floor`,
`ceil`, `truncate` and `round`. Transcendental functions
are not provided for `delta` types: their results are irrational and
have no place on a decimal grid. Convert to an `Approximate` type
explicitly when one is needed (`sqrt(Length(c))`; `sqrt(c)` with
`c: Currency` is rejected).

<!-- R-17-MATH-14, normal -->
**Correct rounding per instance.** A generic function instantiated at a
`digits 1..6` type rounds once to binary32, at a wider one once to
binary64 (R-02-FLOAT-REPRO-2); the result is bound to the instance type
like any return (R-17-MATH-11).

<!-- R-17-MATH-5, normal -->
`atan2(0, 0)` returns 0.

<!-- R-17-MATH-12, normal -->
**Correct rounding and published cost.** `sqrt`, `cbrt`, `sin`, `cos`,
`tan`, `asin`, `acos`, `atan`, `exp`, `ln`, `log10` and `log2` return
the correctly rounded result (nearest, ties to even) at the precision of
their type `T`, for every argument their `require` clauses admit
(R-02-FLOAT-REPRO-2); `atan2` and `power` (and `**` with an exponent of
the base's type, R-00-REALPOW-1) round once a value within the bound
R-17-MATH-15 states for them; the bound alone does not fix one bit pattern (an
exact tie can fall either side of two admissible approximations), so the
normative result of `atan2` and `power` is the output of the versioned kernel
whose sources R-17-MATH-15 names by SHA-256, and an independent implementation
reproduces that output bit for bit; `fma` rounds once (R-16-INTR-PURE-3). Each function's entry in the standard library
states its proven worst-case cost in the primitive operations it is
built on: exact integer primitives (multiply-wide, add-with-carry,
subtract-with-borrow, leading-zero count, R-17-BITS-3) and binary64
operations (add, subtract, multiply, divide, fused multiply-add, square
root, each correctly rounded), from which each target derives a
worst-case time.
There is no separately named faithfully rounded (faster, within 1 ulp)
variant.

*Non-normative status note.* Every function conforms (the evidence is
R-17-MATH-15's): at a `digits 1..6` type the runtime's binary32 kernels;
`power` at both widths, within its bound; at binary64 `sin`, `cos`, `tan` and `atan`,
`atan2`, `asin`, `acos`, `exp`, `ln`, `log2`, `log10`, `cbrt`,
pure Brava on the wide-word primitives in
`standard_source/Math/*_kernels.brava`, each generated from a bit-exact
model. The transcendental ones evaluate in
128-bit fixed point under a Ziv test and, when the test cannot decide, in
256-bit fixed point rounded to nearest (`exp` first tries a 64-bit
evaluation under the same test, which decides 96% of the arguments;
`ln`, `log2` and `log10` do the same with a Ziv bound that
follows the normalisation of the result, which decides 91% to 100% of the
arguments of the ranges measured; `atan`, `atan2`, `asin` and
`acos` first evaluate in double-double arithmetic on binary64 operations and
`fma` (about 90 operations and 4 divisions, 5 and a square root for `asin`
and `acos`) with a relative error below 2^-66 under the same Ziv test, which
decides all but about 1 argument in 2,000); `cbrt` runs
a one-word Newton iteration whose estimate is within 49 units of 2^-64 of the
root (a half unit in the last place is 2048 of them), decides the last bit
from it when the estimate's tail is farther than that from the midpoint (97.6%
of the arguments measured) and otherwise by an exact comparison with the cube
of the midpoint, so it has no slow path.
Worst-case cost in wide-word primitives (fast path + slow path), plus the
binary64 operations per path that seed Newton steps or estimate an index:

| function | fast | slow | binary64 operations |
|---|---|---|---|
| `sin`, `cos` | 463 | 3,307 | none |
| `tan` | 1,019 | 7,387 | 1 division |
| `atan`, `atan2` | 437 (after about 90 binary64 operations, 4 divisions) | 3,347 | 5 (2 divisions) |
| `asin`, `acos` | 625 (after about 90, 5 divisions, 1 square root) | 4,543 | 7 (3 divisions, 1 square root) |
| `exp` | 402 (28, then 374) | 2,992 | 2 |
| `ln`, `log2`, `log10` | 361 (29, then 332) | 2,560 | none |
| `cbrt` | 42 (34, then 8; no slow path) | — | none |

The slow paths' relative errors are below 2^-236, so they decide every
value farther than 2^-183 ulp from a binary64 midpoint; the hardest
published cases (Lefèvre's testlibm lists: the trigonometric functions
2^-80 ulp away, `atan`, `asin`, `acos` at most 2^-64.2) are far
above that. Results in the subnormal range (`exp` below -708.4, `atan2`
of a tiny quotient) are rounded at fewer than 53 bits from the same
values; no published search covers them.

<!-- R-17-MATH-15, normal -->
**Accuracy is the library's contract: the trusted base.** The accuracy
of Math's transcendental functions is part of their contract, as IEEE
754's is of `+`, `-`, `*`, `/` and `sqrt` (R-02-FLOAT-ROUNDING): at each
format, on every argument its `require` clauses admit, each function
returns what this table states: the correctly rounded value (nearest,
ties to even) of the exact function where correct rounding is
established, and otherwise one rounding of a value within the stated
relative bound of the exact value. A function states no more than is
established for it.

| function | binary32 (`digits 1..6`) | binary64 (`digits 7..15`) |
|---|---|---|
| `sin`, `cos`, `tan`, `asin`, `acos`, `atan` | correctly rounded | correctly rounded |
| `exp`, `ln`, `log2`, `log10` | correctly rounded | correctly rounded |
| `cbrt` | correctly rounded | correctly rounded |
| `atan2` | rounded once from within `2^-100` (relative) | rounded once from within `2^-236` |
| `power` with a real exponent, `**` (R-00-REALPOW-1) | rounded once from within `2^-140` | rounded once from within `2^-140` |

Binary32 `exp` is stated up to `88.72283172607421875`, the largest
argument whose exponential is finite in binary32. Correct rounding is
established for a binary32 one-argument function by testing every one of
its 2^32 arguments, for a binary64 one by the kernel's proven error bound
against the published worst-case searches for the function (and `cbrt`'s
exact last-bit decision); a two-argument function has no exhaustive
search, so `atan2` and `power` state the bound of their last evaluation
(their results are correctly rounded on every argument tested).

The proof layer trusts exactly these statements: they are the named
axioms of the trusted base, one per function for both formats, in the
Featherweight reference (`lean/featherweight/Featherweight/MathAxioms.lean`),
and the only facts it assumes beyond the language's own semantics; its
axiom audit fails on any other. An obligation discharged from one of them
rests on the trusted base: the bound of `power`'s result (its `ensure`,
R-17-MATH-11) rests on the axioms of `ln` and of `**`. A program may
refuse the trusted base (R-14-NOAXIOM-1).

The evidence is a committed report
([`verification/tools/crmath/evidence/report.md`](../../../verification/tools/crmath/evidence/report.md)): every binary32
one-argument kernel run on all 2^32 inputs against a high-precision
reference, the binary64 kernels on the published hard cases and random
sweeps, the two-argument functions on random and exact cases. It names
the kernel version it vouches for (a SHA-256 of the kernel sources), and
so do the axioms; a build whose kernel sources differ from that version
is rejected until the evidence is regenerated.

The kernels are original, generated from the bit-exact models in
`verification/tools/crmath/`. They decide each result with Ziv's rounding
test (A. Ziv, *Fast evaluation of elementary mathematical functions with
correctly rounded last bit*, ACM TOMS 17(3), 1991); the binary64 test inputs
include the worst cases for correct rounding published by V. Lefèvre and
J.-M. Muller; the reference values come from mpmath at 200 to 300 bits.

<!-- R-17-MATH-10, normal -->
The math functions are defined on the real domain, where zero has no
sign (R-02-FLOAT-ZERO-1): a function's result at zero is specified
without reference to the sign of its argument, and no function returns
a stored `-0.0`. `atan2(0, x)` is defined for `+0.0` only: it returns
0 for `x > 0` and π for `x < 0`.

<!-- R-17-MATH-6, robust, E_UNPROVEN -->
`clamp` returns `low` if `x < low`, `high` if `x > high`,
else `x`. It requires `low <= high` (unproven, `E_UNPROVEN`).
<!-- R-17-MATH-8, normal -->
- `floor`, `ceil` and `truncate` return the same type (an integral
  value of it; exact, so no mode is needed). `round(x, mode)` returns
  an `Integral`, which binding commits to a range type with a
  range check (R-02-CONV-8); a float outside the destination range
  is a `RangeOverflow` before conversion (R-02-FLOAT-CONV-1).
  `round(x, to = T, mode = m)` rounds to the precision of the real type
  `T` — the only way to narrow a delta or float, to commit a delta
  `*` or `/` (R-02-DELTA-3), or to convert an integer to a float beyond
  the float's exact range (R-02-FLOAT-CONV-2). `round(x, step = s,
  mode = m)` rounds a delta value to a multiple of `s` (cash rounding).
<!-- R-17-MATH-9, normal -->
- `round` has **no default mode**. The modes: `HalfEven` (ties to
  the even neighbour: 0.5 → 0, 1.5 → 2, 2.5 → 2), `HalfUp` (ties away
  from zero: 0.5 → 1, -0.5 → -1), `HalfDown` (ties toward zero:
  0.5 → 0, -0.5 → 0), `Floor` (toward -∞), `Ceiling` (toward +∞),
  `TowardZero`, `AwayFromZero`. Half-to-even suits statistics but is
  legally wrong elsewhere — euro conversion rounds ties up, Swiss cash
  rounds to 0.05, a pixel index wants `Floor` and a page count
  `Ceiling` — so the mode is always written.

<!-- R-17-MATH-16, robust, E_UNIT_MISMATCH -->
**Units (§2.14).** The functions of `Math` are operators in function
form: the result of a call is an intermediate (R-02-ARITH-5) whose unit
the table gives, its precision and range being those of the signature.
An argument that does not meet the table's requirement is rejected as a
binding is (R-02-UNIT-8). A point (R-02-SCALE-2) is an argument of
`min`, `max`, `clamp` and the rounding functions only.

| Function | Arguments | Unit of the result |
|---|---|---|
| `abs` | any amount | the unit of `x` |
| `floor`, `ceil`, `truncate`, `round(x, mode)` | any amount, or a point | the unit of `x`, or a point of its scale |
| `round(x, step = s, mode = m)` | `x` an amount or a point, `s` an amount in the unit of `x` | as `x` |
| `round(x, to = T, mode = m)` | `x` in the unit of `T`, or a point of its scale | as `T` |
| `min`, `max`, `clamp` | every argument in one unit, or every argument a point of one scale | as the arguments |
| `sign` | any amount | one |
| `sqrt`, `cbrt` | any amount | the unit of `x` to the power 1/2, 1/3 |
| `fma(a, b, c)` | `c` in the unit of `a * b` | that unit |
| `quotient(a, b)` | any two amounts | the quotient of the units |
| `remainder(a, b)` | any two amounts | the unit of `a` |
| `sin`, `cos`, `tan` | a plain number, or an amount in `Si.Radian` (§17.51) | one |
| `asin`, `acos`, `atan` | a plain number | one: a number of radians |
| `atan2(y, x)` | `y` and `x` in one unit | one: a number of radians |
| `exp`, `ln`, `log2`, `log10`, `power` | plain numbers | one |

The inverse trigonometric functions return a plain number, so that a
program without units is unchanged; an angle is made of it by naming
the unit, `atan2(north, east) * Radian`. That `exp` and `ln` take plain
numbers is a check and not an omission: an exponent with a unit left
in it is a formula with a term missing.

```brava
side:    Metres  = sqrt(area)                     # the root of m² is m
bearing: Radians = atan2(north, east) * Radian    # a number of radians, given its unit
height:  Number  = sin(heading)                   # compile error: E_UNIT_MISMATCH (heading is in
                                                  #   degrees; write `sin(heading to Radian)`)
decay:   Number  = exp(-elapsed / half_life)      # seconds over seconds: a plain number
growth:  Number  = exp(elapsed)                   # compile error: E_DIMENSION_MISMATCH (e to the
                                                  #   power of four seconds is not a number)
```

*Non-normative status note.* Implemented with §2.14 (plan item 8): the
checker applies the table at every call, in the free and the method form
(`area.sqrt()`), to every function of this package that has a row:
`sqrt`, `cbrt`, `abs`, `min`, `max`, `clamp`, `floor`, `ceil`,
`truncate`, `fma`, `quotient`, `remainder`, `round` (items 4 and 5), the
trigonometric and inverse functions, `atan2`, `exp`, `ln`, `log2`,
`log10` and `power`. `sign` has a row and no declaration in this package
yet. The radian is the base unit named `Radian`, the program's own or
`Si.Radian`, and an angle is a unit commensurable with it. Where the unit
of the result is not the unit of the argument's type (the root of an
area, the sine of an angle in radians) the call is an approximate
intermediate, which binds to any digits slot like the result of an
operator; the signatures are those of plain numbers, and a program
without units is unchanged. The decisions are in design §16.2 (item 8).
