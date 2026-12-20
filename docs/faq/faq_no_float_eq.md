# FAQ 04 — Why can't I use `==` on floating-point types?

If you declare an approximate real type — a `digits` type, stored as
IEEE binary floating point — the `==` and `<>` operators are compile
errors on values of that type. This surprises
programmers from every mainstream language, where comparing floats for
equality is legal (even if discouraged). This FAQ explains the reasoning.


## What happens in other languages

### C and C++

`a == b` on `float` or `double` is legal and compiles without warning.
The well-known problem is that `0.1 + 0.2 != 0.3` in IEEE 754 binary
arithmetic. Experienced C programmers learn to use epsilon-based
comparison, but the language does not enforce it. Compiler warnings for
float equality exist (`-Wfloat-equal` in GCC) but are not enabled by
default.

### Java and C#

`a == b` on `float` or `double` is legal. Java's `Float.compare` and
C#'s tolerance-based patterns are available, but the raw `==` is always
accessible. Both languages trust the programmer to know when exact
equality is appropriate (which it occasionally is — comparing against
specific sentinel values, for instance).

### Python

`a == b` on `float` is legal. Python's `math.isclose` provides
tolerance-based comparison, and NumPy offers `numpy.allclose` for
arrays. The community convention is to avoid `==` on floats in most
contexts, but the language does not restrict it.

### Rust

`a == b` on `f32` and `f64` is legal. Clippy (Rust's linter) warns
about float equality with `clippy::float_cmp`, and the Rust community
generally follows this guidance. The language allows it because there
are legitimate cases — bit-exact comparison in serialisation, NaN
detection, and comparing against known constants.


## What Brava does

Brava distinguishes exact and approximate real types at the type level.

**Exact types** (`delta`) use fixed-point decimal arithmetic. Equality is
meaningful and permitted:

```brava
type Currency is delta 0.01 0.0..999_999.0
a: Currency = 0.10
b: Currency = 0.20
a + b == 0.30     # TRUE, guaranteed
```

**Approximate types** (`digits`) use IEEE binary floating point, with
at least the requested number of decimal digits of precision. Equality
is forbidden:

```brava
type Coordinate is digits 6 -1e38..1e38
a: Coordinate = 0.1
b: Coordinate = 0.2
a + b == 0.3      # compile error: E_FLOAT_EQUALITY
```

To compare approximate values, use a tolerance:

```brava
function near(a: Coordinate, b: Coordinate,
              tolerance: Coordinate) return Boolean
    require tolerance >= Coordinate(0.0)
is
    return Math.abs(a - b) < tolerance
end near
```


## Why Brava forbids it

### 1. The common case is a bug

In the vast majority of code, `==` on floats is unintentional. The
programmer means "are these approximately the same?" but writes the
exact-equality operator. The result works in testing (where values are
round numbers) and fails in production (where accumulated arithmetic
introduces representational noise). By making this a compile error, Brava
catches the common mistake at the earliest possible moment.

### 2. Brava can distinguish exact from approximate

Most languages have one real number type (or two: `float` and `double`).
They cannot ban `==` on all of them because exact decimal values — money,
scores, quantities — genuinely need equality. Brava's type system
separates the two cases: exact types guarantee decimal equality;
approximate types do not. This separation makes it possible to forbid
`==` only where it is unreliable, without affecting the types where it
is correct.

### 3. The legitimate cases have alternatives

The cases where bit-exact float comparison is useful — serialisation
round-trip checks, NaN detection, comparing against a known sentinel —
are real but rare. In Brava, NaN and the infinities never arise: an
operation that could produce one must be proven not to, or the program
is rejected at compile time. Serialisation works at the byte level through
`List(Byte)`. Sentinel values can use exact decimal types or
enumerations. These alternatives cover the legitimate use cases without
requiring `==` on approximate types.

### 4. Approximate types cannot be keys

Because `==` is forbidden, approximate types do not satisfy `Equatable`.
This means they cannot be used as `Map` keys or as `case` choices.
This is a deliberate consequence: a hash map keyed on floating-point
values is almost always a bug, because two values that are "the same"
number may hash to different buckets.


## What changes in practice

### Tolerance-based comparison is explicit

Instead of `if a == b`, you write `if near(a, b, EPSILON)`. The
tolerance is visible — the reader knows what "close enough" means in
this context. Different domains use different tolerances (pixel
coordinates vs geographical coordinates vs physics simulations), and
making the tolerance explicit prevents one context's epsilon from being
silently applied in another.

### Exact decimal covers most equality needs

If you need `0.1 + 0.2 == 0.3`, use an exact type:

```brava
type Price is delta 0.01 0.0..999_999.0
a: Price = 0.10
b: Price = 0.20
a + b == 0.30     # TRUE
```

Exact decimal types are the default for real numbers in Brava. A
`digits` type is the choice for cases where IEEE binary performance
matters (graphics, physics, signal processing). Most
application code — financial calculations, display formatting, scoring,
measurement — uses exact types and never encounters the restriction.


## Summary

| Language | Float `==` | Lint warning available? | Exact decimal built in? |
|----------|-----------|------------------------|------------------------|
| C/C++ | allowed | yes (`-Wfloat-equal`) | no |
| Java | allowed | via FindBugs/SpotBugs | `BigDecimal` (library) |
| Python | allowed | via linters | `decimal` (library) |
| Rust | allowed | yes (Clippy) | no |
| C# | allowed | via analysers | `decimal` (built-in) |
| Brava | compile error on approximate | N/A | yes (default) |

Other languages allow float equality because they have no way to
distinguish exact from approximate at the type level — banning `==` on
all real types would be impractical. Brava's type system makes the
distinction, which allows the compiler to forbid `==` precisely where it
is unreliable and permit it where it is correct.

The reasoning behind Brava's floating-point model as a whole is in
[the floating-point rationale](../rationale/21_floating_point.md).
