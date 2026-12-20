# FAQ 12 — Why must every function and variable declare its type?

Brava requires explicit type annotations on function return types,
function parameters, and every declaration of a constant or variable.
If you come from Rust, Kotlin, Go, or TypeScript — where type inference
handles much of this — the annotations can feel verbose. This FAQ
explains why Brava requires them.


## What happens in other languages

### Rust

Function signatures require explicit types, but local variables use
inference extensively: `let x = 42;` infers `i32`. `let results:
Vec<String> = ...` is needed only when the type is ambiguous. Rust's
inference is powerful and well regarded — it reduces clutter in function
bodies while keeping signatures explicit.

### Kotlin and TypeScript

Both infer local types aggressively. `val x = 42`, `const x = 42`.
Function return types can often be omitted (Kotlin infers from the
body; TypeScript infers from return statements). The result is concise
code that still has full type information available to the IDE.

### Go

Go's `:=` infers the type of local variables. Function signatures
require explicit types. Go has a small set of built-in types (`int`,
`string`, `float64`), so inference rarely encounters ambiguity.

### Python (with type hints)

Type hints are optional and widely used in larger codebases. `x: int =
42` is available but `x = 42` is equally valid. The type checker
(mypy, pyright) infers types where possible. The language works with or
without annotations.


## What Brava does

```brava
type Score    is 0..100
type Distance is delta 0.01 0.0..40_000.0

# Function parameters and return type: always explicit
function distance(a: Location, b: Location) return Distance is ...

# Declarations: type annotation always required
total: Score = 0
gap: Distance = distance(a, b)

# A constructor call does not exempt the annotation
home: Location = Location(latitude = 51.5, longitude = -0.1)

# The one exception: for-loop variables take the element type
for item in items
    ...
end for
```

A statement without a colon is never a declaration: `total = 5` is an
assignment to a `total` that already exists, and a misspelt name is an
unknown-variable compile error rather than a silently created new
variable.


## Why Brava requires annotations

### 1. User-defined range types carry the meaning

This is the primary reason. Brava has no general-purpose integer type
like `int`. Every integer variable has a range type the program
declares:

```brava
type Index       is 0..999
type Score       is 0..100
type Temperature is -40..150
type Altitude    is -500..50_000
```

The literal `0` is valid for all four types. Integer arithmetic is
exact: `a + b` holds its true mathematical value, with no width of its
own, and the range check happens where the value is *bound* to a
variable. The declared type is therefore what decides which values the
variable accepts and which proof obligation the compiler must
discharge. An inferred type would have to guess those bounds, and a
wrong guess would silently change which programs are accepted.
Languages with a small fixed set of numeric types (Go's `int`, Rust's
`i32`) can infer the type from context; Brava's open set of
user-defined ranges makes context insufficient.

### 2. Declarations are self-documenting

`total: Score = 0` tells the reader three things at a glance: the name,
the type, and the initial value. When you return to this code later, or
when a colleague reviews it, the type is immediately visible without
hovering or jumping to a definition. This is particularly valuable in
Brava's range-typed world, where `Index` vs `Score` vs `Temperature`
carries domain meaning that an inferred "integer" would lose.

### 3. One consistent rule

Rather than a set of inference rules with exceptions ("infer here, but
not there, unless the context is ambiguous, in which case annotate"),
Brava uses one rule: every declaration names its type. The single
exception is the `for` loop variable, whose type is the element type of
what it iterates over and which has no declaration of its own. `with`
bindings and multiple-result destructurings are declarations and are
annotated like any other. The programmer never wonders whether an
annotation is needed — it always is.


## The honest trade-off

Brava's approach is more verbose than Rust's or Kotlin's for simple
cases:

```rust
// Rust
let names: Vec<String> = Vec::new();
let count = names.len();    // inferred as usize
```

```brava
# Brava
type Roster is 0..500

names: List(String) = List()
n: Roster = count(names)     # annotation required
```

The extra annotation is real cost. Brava's position is that the cost is
small per line and that the benefit — unambiguous types visible at every
declaration — compounds as the codebase grows. Whether this trade-off
suits you depends on how much you value explicit types at declaration
sites versus conciseness in function bodies. The reasoning behind range
types is in [rationale chapter 2](../rationale/02_types_and_ranges.md).


## Summary

| Language | Local inference | Function return inference | Why |
|----------|----------------|--------------------------|-----|
| Rust | yes | no | small fixed type set |
| Kotlin | yes | yes | small fixed type set |
| Go | yes (`:=`) | no | small fixed type set |
| Python | optional | optional | dynamic typing |
| Brava | no (`for` variables only) | no | user-defined range types |

Brava's requirement for explicit type annotations is a direct consequence
of its range-based type system. Languages with a handful of built-in
numeric types can infer successfully because the search space is small.
In Brava the declared range is part of what the program means, so the
program states it. Requiring the annotation is the simplest rule that
avoids all ambiguity.
