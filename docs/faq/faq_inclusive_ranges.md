# FAQ 20 — Why are ranges inclusive at both ends?

`for i in 0..99` iterates from 0 to 99 inclusive — 100 iterations.
In Rust, `0..100` excludes the end. In Python, `range(100)` excludes the
end. In C, `for (i = 0; i < 100; i++)` excludes 100. Brava's inclusive-
both-ends convention will feel wrong to programmers from these languages.
This FAQ explains the choice.


## What happens in other languages

### C, C++, Java, C#

The idiom `for (int i = 0; i < n; i++)` uses a half-open range:
`[0, n)` — zero is included, n is excluded. This convention is deeply
ingrained. Dijkstra's 1982 note "Why numbering should start at zero"
argued for half-open ranges on the grounds that they compose neatly
(the end of one range is the start of the next) and that the range
contains exactly `n - start` elements. This reasoning is sound and has
served C-family languages well.

### Python

`range(10)` produces 0 through 9. `range(2, 5)` produces 2, 3, 4.
Half-open ranges are fundamental to Python's slicing model: `s[2:5]`
extracts characters at positions 2, 3, 4. The consistency between
`range()` and slicing is one of Python's design strengths.

### Rust

`0..100` is a half-open range (0 to 99). `0..=99` is an inclusive
range (0 to 99). Rust provides both forms, with half-open as the
default. The `..=` syntax for inclusive ranges was added because some
algorithms (particularly those involving the maximum value of a type)
need inclusive upper bounds.

### Ada

`0 .. 99` is inclusive at both ends — 0 through 99. Ada has used
inclusive ranges since 1983. Type ranges, loop ranges, array bounds,
and case ranges all use the same inclusive convention. This
consistency is valued in Ada's safety-critical domain.

### SQL

`BETWEEN 1 AND 10` is inclusive at both ends. This matches natural
language: "between 1 and 10" includes both 1 and 10.


## What Brava does

All ranges are inclusive at both ends:

```brava
# Loop: 1, 2, 3, ..., 100 (100 iterations)
for i in 1..100
    process(i)
end for

# Type range: values from -40 to 150 inclusive
type Temperature is -40..150

# Slice: elements 2 through 6 inclusive
part: List(Reading) = slice(readings, 2..6)

# Case range: matches 1, 2, 3, 4, 5
case level is                  # level: Level, declared 0..10
    when 0
        handle_idle()
    when 1..5
        handle_low()
    when others
        handle_high()
end case

# Enumeration range: Monday through Friday inclusive
for day in Monday..Friday
    schedule(day)
end for
```

A range always ascends. A range `a..b` where `a` comes after `b` is
empty: no panic, zero iterations, `in` always returns `FALSE`, `count`
returns 0. Counting down is a property of the loop, not of the range:
`for i in 1..5 step -1` visits 5, 4, 3, 2, 1.

Ranges pair with 1-based positions. `items[1]` is the first element of
a list and `items[count(items)]` the last, so the positions of a list
are exactly the inclusive range `1..count(items)`, which `items'range`
returns.


## Why Brava uses inclusive ranges

### 1. Consistency across the language

Brava uses `..` in type declarations, loop ranges, slices, case
choices and range values. Making all of them inclusive means one
rule to learn. If `type Temperature is -40..150` includes 150, then
`for i in 1..100` should include 100. Mixing conventions — inclusive
for types, exclusive for loops — would be a source of confusion.

### 2. Natural language alignment

"From 1 to 10" means 1 through 10 in everyday speech. "Monday to
Friday" includes Friday. "Pages 5 to 8" includes page 8. Inclusive
ranges match how people describe ranges outside of programming. Ada
and SQL both follow this convention for the same reason.

### 3. Enumeration ranges require inclusive ends

`for day in Monday..Friday` must include Friday. If `..` were
half-open, you would need to write `Monday..Saturday` to include
Friday — which is misleading, since Saturday is not visited, and
impossible for the last literal of an enumeration, which has no
successor to name. With enumerations, inclusive ranges are the only
sensible choice. Making integer ranges use a different convention
would be inconsistent.

### 4. No off-by-one at the boundaries

With half-open ranges, iterating to the maximum value of a type is
awkward. In Rust, a `u8` loop written `0..256` does not compile,
because 256 does not fit the type; you need `0..=255`. In Brava,
`for value in Byte'range` (which is `0..255`) works naturally because
the range is inclusive. The same holds for any declared type:
`Temperature'range` is `-40..150`, its first and last values included.


## The honest trade-off

### Composability

Half-open ranges compose neatly: `[0, n)` followed by `[n, m)` covers
`[0, m)` with no gap and no overlap. Inclusive ranges do not have this
property: `1..4` followed by `5..9` works, but the programmer must
compute the boundary manually. This is a genuine advantage of half-open
ranges, and it is the reason Dijkstra and the C tradition prefer them.

Brava accepts this trade-off because range composition (splitting a range
into contiguous sub-ranges) is less common in application code than
range iteration and range bounds, both of which read more naturally
with inclusive ends.

### Zero-based counting

Inclusive ranges and 1-based positions remove the `n - 1` from the
common loops: `for i in 1..count(items)`, or better
`for i in items'range`, visits every position. Where a count starts
at zero — an offset, a sample number — the last value is one less
than the count, and the `- 1` comes back:

```brava
SAMPLE_COUNT = 48_000                    # a named number
type SampleIndex is 0..47_999
for i in 0..SAMPLE_COUNT - 1
    ...
end for
```

In practice, most loops iterate over a collection (`for item in items`)
or a type range (`for i in SampleIndex'range`), where the bounds come
from the data rather than from a literal.


## Summary

| Language | Range syntax | End inclusive? | Rationale |
|----------|-------------|---------------|-----------|
| C | `i < n` | no (half-open) | Dijkstra convention |
| Python | `range(n)` | no (half-open) | Consistency with slicing |
| Rust | `0..n` / `0..=n` | both available | Default half-open, `=` for inclusive |
| Ada | `0 .. n` | yes | Consistency across type/loop/case |
| SQL | `BETWEEN a AND b` | yes | Natural language |
| Brava | `1..n` | yes | Consistency across type/loop/case/slice |

Both conventions have proven successful in major languages. Half-open
ranges compose well and align with zero-based indexing traditions.
Inclusive ranges align with natural language, with 1-based positions
and with type range declarations. Brava chose inclusive ranges for
consistency with its type system — since `type Level is 0..255`
includes 255, all other uses of `..` follow the same rule.
