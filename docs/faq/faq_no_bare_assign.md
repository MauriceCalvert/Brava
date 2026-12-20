# FAQ 03 — Why can't I assign without declaring?

In Python, JavaScript, and Lua, writing `x = 42` creates a variable. In
Brava, that same line is a compile error unless `x` has already been
declared with a type. This FAQ explains why.


## What happens in other languages

### Python

`x = 42` creates a local variable. There is no declaration syntax — the
first assignment is the declaration. This is one of Python's most
appreciated qualities: it reduces ceremony and lets the programmer focus
on logic. The trade-off is that a typo in a variable name silently
creates a new variable rather than producing an error:

```python
total = 0
for item in items:
    totl = totl + item.score   # typo: 'totl' instead of 'total'
print(total)                    # still 0
```

Python mitigates this with linters (pylint, mypy) and optional type
annotations, which have become increasingly popular.

### JavaScript

`let x = 42` declares a block-scoped variable. The `let` keyword was
added in ES6 to address problems with `var` (which has function scope
and hoisting). Modern JavaScript effectively requires a declaration
keyword, though the type is still inferred.

### Go

`x := 42` uses short variable declaration with type inference.
`var x int = 42` is the long form. Go requires a declaration but makes
the short form concise enough that it feels lightweight. The `:=`
operator clearly distinguishes declaration from assignment (`=`).

### Rust

`let x: i32 = 42` declares an immutable binding. `let mut x: i32 = 42`
declares a mutable one. Type annotations are often optional thanks to
inference, but the `let` keyword is always required. Rust's approach is
explicit about both declaration and mutability.

### Ada

`x : Integer := 42;` requires both a type and an initialiser. Ada's
philosophy — similar to Brava's — is that every declaration should state
what kind of value it holds. Ada has served safety-critical systems for
decades with this approach.


## What Brava does

Every local variable requires an explicit declaration with a type
annotation and an initialiser:

```brava
type Score is 0..1_000

total: Score = 42                # declaration
total = 43                       # assignment (total already declared)
bonus = 10                       # compile error: bonus not declared
```

The colon is the syntactic marker that distinguishes a declaration
(`total: Score = 42`) from an assignment (`total = 42`). Without a prior
declaration, a bare `name = value` is rejected.

The annotation is required even when the right-hand side is a
constructor call that names the type:

```brava
home: Position = Position(latitude = 51.5, longitude = -0.1)
due: Date = today()
```

The `for` loop variable is the one exception — its type comes from
the iterable, and an annotation is not permitted:

```brava
for item in items         # item's type comes from items
    ...
end for
```


## Why Brava requires declaration

### 1. Typos become compile errors, not silent bugs

When assignment creates a variable (as in Python), a misspelled name on
the left side of `=` creates a new variable rather than updating the
intended one. The bug is silent — no error, no warning, just the wrong
value. In Brava, `totl = totl + item.score` fails immediately because
`totl` was never declared.

### 2. User-defined range types create ambiguity

Brava has many user-defined numeric types with overlapping ranges. The
literal `0` could be a `Quantity`, a `Temperature`, a `Score`, or any
other type whose range includes zero. Without a type annotation, the
compiler cannot determine which type the programmer intended:

```brava
stock: Quantity = 0         # unambiguous: stock is a Quantity
outside: Temperature = 0    # unambiguous: outside is a Temperature
reading = 0                 # rejected: which type? (and not declared)
```

The range of the declared type is also what the compiler checks: every
value bound to `stock` must be proven to lie in `Quantity`'s range.

Languages with a small set of built-in numeric types (Python's `int`,
Go's `int`) can infer the type from context. Brava's constraint-based type
system makes context insufficient in many cases.

### 3. The declaration is self-documenting

`total: Score = 0` tells the reader three things: the name, the type,
and the initial value. Combined with Brava's naming conventions (lowercase
for variables, UPPERCASE for constants) and its no-shadowing rule (every
name refers to exactly one declaration), any line of code can be
understood without looking elsewhere.

### 4. Declaration and assignment are visually distinct

The colon in `total: Score = 42` is a clear signal that a new name is
being introduced. A bare `total = 42` is an update to an existing name.
This distinction is visible at a glance, without needing to scan the
surrounding code to determine whether `total` was previously declared. Go
uses `:=` for the same reason; Brava uses `: Type =`.


## What changes in practice

### More keystrokes, fewer surprises

The most honest trade-off: you type more. `total: Score = 0` is longer
than `total = 0`. In exchange, you never silently create a variable by accident,
and you always know the type of every local.

If you are coming from Python, the adjustment is noticeable at first.
If you are coming from Go, Rust, or TypeScript (where some form of
declaration keyword is already required), the difference is smaller —
it is mainly the mandatory type annotation that is new.

### The annotation may feel redundant at first

When the type is obvious from the right-hand side, writing it out can
feel repetitive:

```brava
name: String = "Alice"
items: List(Student) = List()
```

Brava's position is that the annotation serves the reader, not just the
compiler. When you return to this code in six months, `items:
List(Student)` immediately tells you what the collection contains.
Even `home: Position = Position(...)`, where the type appears twice,
keeps the rule free of exceptions: every declaration has the same
shape, and a line without a colon is always an assignment.


## Summary

| Language | Declaration syntax | Type required? | Typo creates new variable? |
|----------|-------------------|----------------|---------------------------|
| Python | `x = 42` | no | yes |
| JavaScript | `let x = 42` | no | no (with `let`) |
| Go | `x := 42` | no (inferred) | no |
| Rust | `let x: i32 = 42` | often optional | no |
| Ada | `x : Integer := 42` | yes | no |
| Brava | `total: Score = 42` | yes (always) | no |

Brava's approach is closest to Ada's: every declaration carries its type.
The rationale is not that inference is wrong — it works well in Go, Rust,
and Kotlin — but that Brava's type system, with its many user-defined
numeric ranges, makes inference ambiguous more often than it helps.
Requiring the type is the simplest rule that avoids all ambiguity.
For the full reasoning, see
[Values and mutation](../rationale/03_values_and_mutation.md) and
[Types and ranges](../rationale/02_types_and_ranges.md).
