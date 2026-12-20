# FAQ 10 — Why no C-style `for` loop?

Brava has no `for (i = 0; i < n; i++)`. The only `for` syntax iterates
over a range or an iterable. This FAQ explains why.


## What happens in other languages

### C and C++

`for (int i = 0; i < n; i++)` is a general-purpose loop with three
parts: initialisation, condition, and update. It can express any
counted loop and many non-counted patterns. Its flexibility is both a
strength (anything is possible) and a source of common errors (off-by-one
in the condition, wrong update direction, accidentally using `i` after
the loop in C).

### Java and C#

Both retain the C-style `for` and add a `for-each` (`for (var x : list)`
or `foreach (var x in list)`). In practice, `for-each` and stream/LINQ
pipelines have largely replaced index-based loops in idiomatic code.
The C-style `for` remains available for cases where an index is
genuinely needed.

### Python

`for x in iterable` is the only form. `for i in range(100)` replaces
the counted loop. `enumerate()` provides both index and value. Python
demonstrated that a range-based for is sufficient for practical
programming and that the C-style three-part form is rarely needed once
ranges and iterables are well supported.

### Go

`for i := 0; i < n; i++` is the C-style form. `for _, v := range
slice` is the range form. `for condition` replaces `while`. Go kept
the C-style for because it was already familiar and because Go's
minimalist philosophy favours one keyword with multiple forms over
separate keywords.

### Rust

`for x in 0..100` iterates over a range. There is no C-style `for`.
`loop` provides infinite loops, and `while` provides conditional loops.
Rust followed Python's lead in making range-based iteration the primary
counted loop form.


## What Brava does

```brava
# Counted loop over a range (inclusive at both ends)
for i in 1..100
    process(i)
end for

# With a stride
for i in 0..98 step 2
    process(i)              # 0, 2, 4, ..., 98
end for

# Counting down: a negative step
for i in 1..10 step -1
    countdown(i)            # 10, 9, 8, ..., 1
end for

# Over any iterable
for student in students
    evaluate(student)
end for

# Over the positions of a list
for i in students'range
    rank(students[i], i)    # students[i] needs no bounds proof
end for

# Over a map (key-value destructuring)
for name, score in scores
    report(name, score)
end for

# Over an enumeration range
for day in Monday..Friday
    schedule(day)
end for
```

For the cases that are not a traversal, Brava has `while condition` …
`end while`, with `exit when` and `next when` to leave a loop or skip
to its next iteration.


## Why Brava does not have C-style `for`

### 1. Range-based `for` covers the counted case

`for i in 1..100` does the same job as `for (int i = 0; i < 100;
i++)` with less syntax and no off-by-one ambiguity. The range is
inclusive at both ends, which is consistent with Brava's ranges
elsewhere (type ranges, slices, case choices), and list positions run
from 1, so `1..count(items)` is exactly the positions of `items`. The
`step` keyword handles strides, and its sign sets the direction: the
range itself always ascends.

### 2. The three-part form invites complexity

The C-style `for` permits arbitrary expressions in each position:
`for (a = x, b = y; a < b && !done; a++, b--)`. This flexibility is
powerful but produces loops that are hard to read at a glance. By
limiting `for` to iterating over a range or iterable, Brava ensures that
every `for` loop has a clear, predictable structure: one variable, one
source, one traversal.

### 3. Traversal does not need an index

When you want to process each element of a collection, you want the
element, not an integer offset. `for student in students` provides
the element directly. If you also need the position, `for i in
students'range` provides it, and the compiler then knows that
`students[i]` is in bounds without a separate proof.


## What changes in practice

### Ranges replace most counted loops

The vast majority of C-style `for` loops in practice are simple counted
loops: `for (int i = 0; i < n; i++)`. These translate directly:

```brava
for i in items'range      # 1..count(items)
    process(items[i])
end for
```

More often, you iterate over the collection directly:

```brava
for item in items
    process(item)
end for
```

### Complex iteration uses `while`

For patterns that do not fit a range or iterable — converging from both
ends, interleaving two sequences, or stepping by a computed amount —
use `while`:

```brava
type Slot is 0..100_000

function reverse_in_place(mutable items: List(Reading))
    require count(items) <= 100_000
is
    low: Slot = 1
    high: Slot = count(items)
    while low < high
        held: Reading = items[low]
        items[low] = items[high]
        items[high] = held
        low += 1
        high -= 1
    end while
end reverse_in_place
```

This is more explicit than a three-part `for`, which is appropriate for
a loop that is genuinely complex. Every index is a value of a declared
range type, so its bounds are stated rather than implied.


## Summary

| Language | Counted loop | Range loop | Iterable loop |
|----------|-------------|------------|---------------|
| C/C++ | `for (i=0; i<n; i++)` | no | no (C), range-for (C++) |
| Java | `for (i=0; i<n; i++)` | no | `for (x : list)` |
| Python | no | `for i in range(n)` | `for x in iterable` |
| Go | `for i:=0; i<n; i++` | `for _, v := range s` | same |
| Rust | no | `for i in 0..n` | `for x in iter` |
| Brava | no | `for i in 1..n` | `for item in items` |

Brava follows Python and Rust in making range-based and iterable-based
loops the only `for` forms. The C-style three-part `for` is available
in Go and Java for familiarity, but its core function — counting over a
range — is handled more directly by `for i in 1..n`.
For the full reasoning, see
[Collections and iteration](../rationale/06_collections_and_iteration.md).
