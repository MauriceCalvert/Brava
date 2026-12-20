# FAQ 23 — Why no `++` and `--`?

Brava has no increment or decrement operators. You write `i += 1` instead
of `i++`. This is a minor adjustment, but it will catch the muscle
memory of every C, C++, Java, C#, and JavaScript programmer. This FAQ
explains why.


## What happens in other languages

### C and C++

`i++` (postfix) and `++i` (prefix) are distinct expressions with
different values: postfix returns the old value, prefix returns the
new value. Both modify the variable as a side effect. The distinction
is useful in compact idioms (`*p++ = *q++`) but is also a well-known
source of bugs when the evaluation order interacts with other side
effects in the same expression. C++ additionally allows `++` to be
overloaded for user-defined types (iterators), where the prefix/postfix
distinction has performance implications.

### Java, C#, JavaScript

`i++` and `++i` exist with the same prefix/postfix semantics as C.
They are commonly used in `for` loops (`for (int i = 0; i < n; i++)`)
and occasionally in standalone statements. The prefix/postfix
distinction is available but rarely exploited outside of C-style
idioms.

### Python

Python has no `++` or `--`. You write `i += 1`. This has been
Python's position since the beginning, and the Python community has
not found it to be a practical limitation. Guido van Rossum's
rationale was simplicity: `++` is a special case of `+=` that does
not earn its syntax.

### Go

Go has `i++` and `i--` as statements, not expressions. You cannot
write `x = i++` — the increment does not produce a value. There is
no prefix form (`++i`). This eliminates the prefix/postfix confusion
and the evaluation-order bugs while keeping the familiar shorthand
for the most common case.

### Rust

Rust has no `++` or `--`. You write `i += 1`. The Rust community
accepted this without friction, following the same reasoning as
Python.


## What Brava does

```brava
index += 1         # increment
index -= 1         # decrement
total += stride    # increment by a variable amount
totals[day] += 1   # update one element of a list
```

`+=` and `-=` belong to a small family of compound assignments (`+=`,
`-=`, `*=`, `**=`, `&=`), each pure shorthand: `x op= e` means exactly
`x = x op (e)`. The target is anything a plain assignment accepts, a
variable or an element `xs[i]`, and the short form is typed and
range-checked exactly as its long form. Compound assignments are
statements, not expressions: they do not produce a value.


## Why Brava omits `++` and `--`

### 1. `+= 1` does the same job

`i += 1` and `i++` have identical semantics when used as a statement
(which is the vast majority of uses). The `+=` form generalises to
any increment: `i += stride`, `i += batch_size`. The `++` form handles
only the special case of incrementing by one. One operator instead of
two, with strictly more capability.

### 2. No prefix/postfix ambiguity

The distinction between `i++` (return old value, then increment) and
`++i` (increment, then return new value) is a source of subtle bugs
in C and C++. Expressions like `a[i++] = b[++j]` combine side effects
with evaluation in ways that require careful reasoning. By not
providing `++` at all, Brava eliminates the question.

Go took a middle path — `i++` as a statement only, no prefix form.
Brava takes Python and Rust's path — no `++` at all.

### 3. Brava has no C-style `for` loop

The most common use of `i++` is in `for (int i = 0; i < n; i++)`.
Brava's `for i in 1..n` does not need an update expression — the
iteration is implicit, and `for i in 1..n step -1` counts down.
Without C-style `for`, the primary consumer of `++` does not exist.

### 4. One fewer operator to learn

`++` and `--` are syntactic sugar for `+= 1` and `-= 1`. Removing
them means one fewer pair of operators in the language, one fewer
question about whether they are expressions or statements, and one
fewer debate about prefix vs postfix. The cost is typing two extra
characters; the benefit is a smaller language.


## What changes in practice

### Muscle memory adjusts in a day

If you type `i++` out of habit, you get a compile error. You change
it to `i += 1`. After a few corrections, the habit shifts. This is
the same adjustment Python and Rust programmers have already made.

### Loop counters are rarely needed

Most loops in Brava iterate over ranges or collections:

```brava
for item in items            # no counter needed
    process(item)
end for

for i in 1..100              # counter provided by the range
    process(i)
end for
```

When a manual counter is needed (e.g., counting matches in a loop),
`matches += 1` reads clearly. The counter has a named range type, like
every integer variable in Brava:

```brava
type MatchCount is 0..10_000

matches: MatchCount = 0
for item in items
    if item.score >= THRESHOLD
        matches += 1
    end if
end for
```

Because `matches += 1` is checked exactly as `matches = matches + 1`,
binding the sum back to `MatchCount` is range-checked like any other
assignment, and the compiler must prove that the check passes.


## Summary

| Language | `++`/`--` | Expression or statement? | Prefix/postfix? |
|----------|----------|-------------------------|-----------------|
| C/C++ | yes | expression | both |
| Java/C# | yes | expression | both |
| JavaScript | yes | expression | both |
| Go | yes | statement only | postfix only |
| Python | no | N/A | N/A |
| Rust | no | N/A | N/A |
| Brava | no | N/A | N/A |

Brava follows Python, Rust, and (partially) Go in treating increment as
an ordinary compound assignment rather than a dedicated operator. The
adjustment is small — `i += 1` instead of `i++` — and it removes the
prefix/postfix distinction, the expression-vs-statement question, and
one pair of operators from the language.
