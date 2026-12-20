# FAQ 21 — Why are there no tuples?

`return a, b` in Brava is not a tuple — it is multiple return values.
You cannot store the pair, pass it as a single argument, or access it
by position. The caller must destructure immediately into named
variables. If you come from Python, Rust, Haskell, or Kotlin, where
tuples are a core data type, this will feel restrictive. This FAQ
explains the reasoning.


## What happens in other languages

### Python

Tuples are pervasive. `(1, "hello", True)` is a first-class value that
can be stored, passed, returned, indexed with `[0]`, iterated, and
nested. Tuple unpacking (`a, b = f()`) is idiomatic. Tuples serve as
lightweight anonymous records, dictionary keys, and return values.
Python's tuples are one of the language's most useful features.

### Rust

Tuples are built-in types: `(i32, String)`. They can be stored in
variables, passed as arguments, and destructured with pattern matching.
Positional access uses `.0`, `.1`, `.2`. Rust also provides named
structs for when positional access is insufficient. The availability
of both gives the programmer a choice: tuples for throwaway groupings,
structs for meaningful ones.

### Haskell

Tuples are a fundamental type. `(Int, String)` is a pair. Pattern
matching destructures them. Haskell's type system ensures that tuples
of different sizes or element types are distinct types.

### Go

Go has no tuple type. Functions can return multiple values
(`func divide(a, b int) (int, int)`), but the results must be
received into named variables at the call site. You cannot store the
pair as a single value. Go's approach is close to Brava's.

### C#

C# added `ValueTuple` in 7.0: `(int quotient, int remainder) =
Divide(17, 5)`. Named elements make the tuple semi-self-documenting.
Tuples can be stored and passed, though the C# community generally
recommends named types for any tuple that crosses a public API
boundary.


## What Brava does

A function may return multiple values:

```brava
function divide(a: Integral, b: Integral) return Integral, Integral
    require b > 0
    ensure  divide'result(1) * b + divide'result(2) == a
    ensure  divide'result(2) >= 0
is
    return Math.quotient(a, b), Math.remainder(a, b)
end divide
```

The caller must destructure into named variables. A new variable is
declared with its type, like every declaration; a bare name assigns to
a variable that already exists; `_` drops a result that is not needed:

```brava
type Tally is 0..1_000

quotient: Tally, remainder: Tally = divide(17, 5)   # declares both
quotient, remainder = divide(23, 4)                 # assigns both
whole: Tally, _ = divide(40, 7)                     # keeps the quotient only
```

Inside a contract the results are named by position,
`divide'result(1)` and `divide'result(2)`; that is the one place a
result has a number rather than a name.

The multiple return values cannot be:

- Stored as a single value: `result: Tally = divide(17, 5)` is a
  compile error (one target for two results).
- Passed as a single argument: there is no "tuple" to pass.
- Accessed by position: there is no `.0` or `.1`.
- Nested: a function cannot return a "tuple of tuples."

If you need a storable, passable grouping, define a group:

```brava
group DivisionResult is
    quotient: Tally
    remainder: Tally
end DivisionResult
```


## Why Brava has no tuples

### 1. Positional access loses meaning

`result.0` and `result.1` convey no information about what the values
represent. In a code review, `result.0 + result.1` is opaque — the
reader must find the function definition to know which is the quotient
and which is the remainder. Mandatory destructuring forces naming at
the point of use: `quotient: Tally, remainder: Tally = divide(17, 5)`.
Both values
have names from the moment they exist.

### 2. Tuples accumulate as anonymous types

Once tuples are first-class, they appear in function signatures,
collection types, and nested structures: `List((String, (Int,
Bool)))`. Each nesting adds positional access that the reader must
decode. Named groups prevent this — `List(StudentResult)` is
self-documenting regardless of how many fields `StudentResult` has.
A collection literal cannot smuggle a tuple in either: its elements
must all have the element type, so `List("fred", 42)` is a compile
error.

### 3. The boundary between tuple and group is subjective

Languages that offer both tuples and structs/records require the
programmer to decide: is this grouping worth a name? In practice,
tuples that start as "temporary" often persist and propagate, carrying
their positional semantics into code that would benefit from names.
Brava removes the decision: if you need to group values, give them a
name. If you need multiple return values, destructure immediately.

### 4. Go demonstrated that the absence works

Go has no tuples and returns multiple values in the same way Brava does.
The Go ecosystem — including large systems like Kubernetes and
CockroachDB — operates without tuples. When a grouping needs to be
stored or passed, Go programmers define a struct. This approach has
proven practical at scale.


## What changes in practice

### Destructuring is mandatory

You cannot defer the destructuring:

```brava
# Not possible: no way to store the pair
result: Tally = divide(17, 5)          # compile error
process(result)

# Must destructure immediately
quotient: Tally, remainder: Tally = divide(17, 5)
process(quotient)
```

### Groups replace named tuples

Where Python or C# might use a named tuple for a lightweight return
type, Brava uses a group:

```brava
type Reading is 0..65_535

group ParsedReading is
    value: Reading
    remaining: String
end ParsedReading

function parse_reading(s: String) return ParsedReading is ...
```

The group is a few lines of declaration, but every field has a name
that appears at every access site.

### Map iteration uses destructuring

Iterating over a `Map` destructures each entry. The entry itself is a
named group, `KeyValue(K, V)`, with fields `key` and `value`; the loop
binds them to names of your choice:

```brava
for name, score in scores
    report(name, score)
end for
```

This is the same as Go's `for k, v := range m` and Python's
`for k, v in d.items()`. The destructured variables are named at the
loop site.


## Summary

| Language | Tuples | Multiple returns | Positional access | Can store pair? |
|----------|--------|-----------------|-------------------|-----------------|
| Python | yes | via tuple | `[0]`, `[1]` | yes |
| Rust | yes | via tuple | `.0`, `.1` | yes |
| Go | no | yes | no | no |
| C# | `ValueTuple` | yes | `.Item1` or named | yes |
| Brava | no | yes | no | no |

Brava follows Go in providing multiple return values without tuples.
The trade-off is the loss of lightweight anonymous groupings. The
benefit is that every value in the programme is either a named type
(group, class, or primitive) or a named variable — there are no
positional indices hiding meaning behind `.0` and `.1`.
