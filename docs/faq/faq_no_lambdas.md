# FAQ 06 — Why are there no lambdas or anonymous functions?

You cannot write `.filter(x => x > 5)` or `.map(|x| x * 2)` in Brava.
There is no anonymous function syntax at all. For programmers from C#,
Kotlin, Swift, Rust, Python, or modern C++, this is likely the single
most surprising omission. This FAQ explains what Brava does instead and
the reasoning behind the decision.


## What happens in other languages

### C# and Kotlin

Lambdas are central to the collection pipeline style. C#'s
`.Where(s => s.Score >= 90)` and Kotlin's `.filter { it.score >= 90 }`
are concise, expressive, and well integrated with their type systems.
LINQ and Kotlin's standard library are built around lambdas, and both
languages would feel fundamentally different without them. The
productivity benefits are widely appreciated.

### Rust

Closures (`|x| x * 2`) are used extensively with iterators, and Rust's
three closure traits (`Fn`, `FnMut`, `FnOnce`) give the compiler precise
information about how a closure captures its environment. This
precision enables zero-cost closures — the compiler can inline them and
eliminate the closure object entirely. Rust demonstrates that closures
and compile-time safety are not incompatible.

### Python

`lambda x: x * 2` provides single-expression anonymous functions.
Python's lambdas are deliberately limited — no statements, no
multi-line bodies — and the community often prefers named functions or
comprehensions instead. This is a pragmatic middle ground: lambdas exist
for simple cases, but the language discourages complex anonymous code.

### Swift

Swift's closures are powerful and flexible, with trailing closure syntax
and shorthand argument names (`$0`, `$1`). They are essential to
SwiftUI's declarative style. Swift's approach shows how closures can
become a central organising principle for an entire framework ecosystem.


## What Brava does instead

### Query chains use implicit field access

The most common use of lambdas in other languages is in collection
operations: filter, map, sort. Brava's query chains resolve field names
from the element type directly, without requiring a parameter name:

```brava
use Query

# C#:    students.Where(s => s.Score >= 90).OrderBy(s => s.Score)
# Brava: no lambda parameter needed
honours: List(String) = students
    .where(score >= 90)
    .order_by(score)
    .select(name)
```

Inside `.where(score >= 90)`, the name `score` is resolved from the
element type (`Student`) first, then from the enclosing scope. The
compiler generates the necessary function internally. The programmer
writes a predicate expression, not a function; when the element itself
needs a name, `.from(student)` binds one for the rest of the chain.

### Named nested functions for complex cases

When the logic is too complex for a field expression — or when a
function argument is not a query chain operation — Brava uses named nested
functions:

```brava
function plan_path(grid: Grid,
                   start: Cell,
                   goal: Cell,
                   terrain: TerrainMap) return Path is

    function cost(origin: Cell, to: Cell) return Cost is
        slope: Coordinate = slope_at(terrain, to.position)
        if slope > MAX_SLOPE
            return MAX_COST
        end if
        return Cost(slope * SLOPE_FACTOR)
    end cost

    function heuristic(origin: Cell) return Cost is
        return Cost(distance(origin.position, goal.position))
    end heuristic

    return astar(grid, start, goal, cost, heuristic)
end plan_path
```

The nested functions `cost` and `heuristic` can read the enclosing
scope — `terrain`, `goal` — just as a closure would. Capture is
read-only: assigning to a captured variable is a compile error. They are
passed as arguments to `astar`, which knows nothing about terrain or
goals.

### Loan semantics prevent escape

Nested functions may be passed as arguments but may not be returned,
stored, or placed in a collection:

```brava
stored: CostFunction = cost                 # compile error: cannot store nested function
return cost                                 # compile error: cannot return nested function
callbacks: List(CostFunction) = List(cost)  # compile error: cannot store in collection
```

This guarantees that the captured variables are alive for as long as
the nested function is callable. No lifetime annotations, no reference
counting, no garbage collector involvement.

Top-level and package-level functions capture nothing, so they have no
such restriction: they can be passed, returned, stored in variables,
fields and collections. Their type, `function(T) return R`, states their
effects as well: left unstated, a function type is pure and
`panics none`.


## Why Brava chose this path

### 1. Effects stay visible

Brava's compiler determines which functions are pure and which panics
each call can raise. A stored function value is safe for this analysis
only because its type declares its effects and it carries no state. A
closure that captured local variables and escaped would carry hidden
state wherever it went, and its behaviour would depend on a frame that
no longer exists. Nested functions with loan semantics are called during
the enclosing call and nowhere else, so what they read is always in
view.

### 2. Mutable escape analysis requires confinement

Brava's `mutable` qualifier guarantees in-place mutation with no
aliasing: a mutable value has exactly one name through which it can
change. A closure that captured a mutable variable would be a second
name. Rather than adding complexity to the analysis (lifetime
annotations, closure traits), Brava forbids nested functions from
capturing a `mutable` local or parameter at all — it is passed as an
argument instead — and confines nested functions to their enclosing
scope.

### 3. Query chains cover the most common case without lambdas

The majority of lambda usage in C#, Kotlin, and Swift is in collection
operations: filter, map, sort, aggregate. Brava's implicit field access
handles these without any function syntax at all. The lambda parameter
(`s =>`, `{ it }`, `|x|`) is eliminated entirely — the expression reads
as a predicate on the element's fields, which is what it is.

### 4. Named functions are easier to trace and test

A nested function has a name. It appears in stack traces, it can be
discussed in code review by name, and its behaviour is clear from its
declaration. An anonymous function is a black box at the call site —
the reader must read the body inline to understand what it does. For
simple predicates this is fine; for complex logic, a name helps.


## The honest trade-off

A computed sort key needs no lambda: names in a query expression fall
back to the enclosing scope, so Kotlin's
`students.sortedBy { it.score * weight }` is simply:

```brava
ranked: List(Student) = students.order_by(score * weight)
```

The cost appears where a function must carry data beyond the call that
uses it. In Kotlin a function can return a closure:

```kotlin
fun above(limit: Double): (Double) -> Boolean = { it > limit }
```

In Brava the data becomes an explicit group, passed alongside a
top-level function:

```brava
type Celsius is delta 0.1 -100.0..100.0

group Threshold is
    limit: Celsius
end Threshold

function exceeds(rule: Threshold, reading: Celsius) return Boolean is
    return reading > rule.limit
end exceeds

alarm: Threshold = Threshold(limit = 38.5)
if exceeds(alarm, latest)
    raise_alarm(latest)
end if
```

This is more verbose. Brava accepts that cost for the guarantees it
provides: effects visible in types, no hidden captured state, and safe
mutable confinement. Whether this trade-off is worthwhile depends on
what you value most. Languages like Kotlin and Swift optimise for
expressive brevity; Brava optimises for verifiability and readability.


## Summary

| Aspect | C#/Kotlin | Rust | Python | Brava |
|--------|-----------|------|--------|-----|
| Anonymous functions | yes | yes | limited | no |
| Closure capture | implicit | explicit (by trait) | implicit | read-only, via nested functions |
| Can escape scope? | yes | yes (with lifetime) | yes | no (top-level functions capture nothing and can) |
| Map pipelines | lambdas | closures | comprehensions/lambdas | implicit field access |
| Complex callbacks | lambdas | closures | named functions | named nested functions |

Brava's omission of lambdas is its most deliberate departure from modern
language design. It is not an oversight — it is a consequence of
prioritising effect tracking and alias freedom over inline brevity.
The query chain system handles the common case concisely; named nested
functions with loan semantics handle the rest.
