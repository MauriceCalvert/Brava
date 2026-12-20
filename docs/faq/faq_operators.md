# FAQ 09 — Why `=` for binding, `==` for equality and `<>` for inequality?

Brava uses `=` for every kind of binding: declaration, assignment, named
arguments, and key-value pairs in map literals. It uses `==` for
equality and `<>` for inequality. If you come from C, Java, C#, Python,
Rust, or JavaScript, the `<>` will look unfamiliar — you expect `!=`.
If you come from Ada, you expect `/=`, which Brava rejects. This FAQ
explains the choices.


## What happens in other languages

### C, C++, Java, C#, Rust, JavaScript

`=` is assignment. `==` is equality. `!=` is inequality. This convention
dates back to C (1972) and is arguably the most widely known operator
set in programming. The `=` vs `==` confusion — accidentally writing
`if (x = 5)` instead of `if (x == 5)` — is a well-known hazard in C
and C++. Modern languages mitigate it: Java and C# require boolean
expressions in `if` conditions, and Rust's `if x = 5` is a compile
error because assignment does not produce a boolean. In the same
family, `/=` means divide-and-assign: `x /= 2` halves `x`.

### Python

`=` is assignment. `==` is equality. `!=` is inequality. Python also
uses `=` for keyword arguments: `print("hello", end="")`. The dual
role of `=` (assignment and keyword argument) is the same as Brava's —
Python programmers will find this aspect familiar.

### Pascal, SQL, BASIC

`<>` is inequality: "less than or greater than". Pascal uses `:=` for
assignment and `=` for equality; SQL and BASIC use `=` for both,
distinguished by context. `<>` has been the inequality of these
languages for half a century, and it is the spelling most database
programmers type every day.

### Ada

`:=` is assignment. `=` is equality. `/=` is inequality, an ASCII
rendering of ≠. Ada separated assignment from equality at the syntactic
level, eliminating the `=` vs `==` confusion entirely.


## What Brava does

### One meaning of `=`: binding

```brava
type Points is 0..1_000

# 1. Declaration and assignment
total: Points = 42
total = 43

# 2. Named arguments
log("disk full", level = Warning)

# 3. Key-value pairs in map literals
scores: Map(String, Points) = Map("alice" = 10, "bob" = 20)
```

### Equality and inequality

```brava
if x == y          # equality
    ...
end if

if x <> y          # inequality
    ...
end if
```

`/=` is rejected in every position with `E_NEQ_OPERATOR`, whose message
points to `<>`. The lexer keeps `/=` as a token only to give that
diagnostic.


## Why `=` serves every binding

### The contexts are syntactically distinct

A declaration has a colon before the `=`: `total: Points = 42`. An
assignment is a bare `name = value` where `name` is already declared.
A named argument appears inside a call's parentheses:
`log("disk full", level = Warning)`. A key-value pair appears inside a
map literal: `Map("alice" = 10)`. The parser always knows which form
it is reading because the surrounding syntax is different in each
case, and in every case `=` means the same thing: this name (or key)
is bound to this value.

Python uses `=` for both assignment and keyword arguments with the
same approach — context determines meaning — and it works well.

### Using `=` for named arguments reads naturally

`log("disk full", level = Warning)` reads as "log this message, with
the level bound to Warning." A map literal reads the same way:
`"alice" = 10` is "the value at key alice is 10". An alternative like
`level: Warning` would conflict with Brava's declaration syntax;
`level => Warning` would add another operator for a narrow purpose.


## Why `<>` for inequality

### 1. `!` has no role in Brava

In C-family languages, `!` is the logical NOT operator, so `!=`
naturally reads as "not equal." In Brava, the logical NOT operator is
the keyword `not`, and the `!` character has no meaning anywhere in the
language. Using `!` in one operator while it means nothing elsewhere
would be inconsistent.

### 2. `/=` would carry C's divide-assign reading

Brava has compound assignment: `+=`, `-=`, `*=`, `**=` and `&=`, each
pure shorthand for the long form (`x += e` means `x = x + (e)`). A
programmer from the C family reads `x /= y` as "divide `x` by `y`";
an Ada programmer reads it as "is `x` different from `y`". A token
with two plausible readings is a trap whichever one the language
picks. Brava therefore gives `/=` no meaning at all: it is a compile
error that names `<>`. Compound assignment deliberately stops short of
division, because integer division is a function (`Math.quotient`)
and a fixed-point quotient must name its precision; a division update
is written out, `x = x / y` or `x = Math.quotient(x, y)`. The
reasoning is in
[rationale chapter 7, §6](../rationale/07_syntax_and_operators.md).

### 3. `<>` is established and unambiguous

`<>` is the inequality of Pascal, SQL, BASIC and their descendants. It
reads as "less than or greater than", which is exactly what inequality
means for ordered values, and it collides with nothing else in Brava:
`<` and `>` are comparisons, and `<>` sits in the same precedence tier
as `==`, `<`, `>`, `<=` and `>=`.


## What changes in practice

### Muscle memory adjusts quickly

If you have typed `!=` or `/=` for years, you will type it once or
twice in Brava and get a compile error that tells you to write `<>`.
After a few corrections, `<>` becomes automatic. This is the same
adjustment any programmer makes when switching between languages with
different syntax — Python's `and` vs C's `&&`, for example.

### No `=` vs `==` bugs

Assignment is a statement, never an expression, so writing `if x = 5`
is a compile error. The classic C bug of `if (x = 5)` cannot occur.
This is the same protection that Rust and Go provide, and it is a
natural consequence of separating assignment from expressions.

### Comparisons do not chain

`==`, `<>`, `<`, `>`, `<=` and `>=` are non-chaining: `a < b < c` is a
compile error, written `a < b and b < c`. Equality on IEEE-float
(`digits`) types is rejected as well; compare those with a tolerance.


## Summary

| Aspect | C-family | Python | Pascal / SQL | Ada | Brava |
|--------|----------|--------|--------------|-----|-------|
| Assignment | `=` | `=` | `:=` / `=` | `:=` | `=` |
| Equality | `==` | `==` | `=` | `=` | `==` |
| Inequality | `!=` | `!=` | `<>` | `/=` | `<>` |
| Named arguments | varies | `=` | N/A | `=>` | `=` |
| `/=` | divide-assign | divide-assign | N/A | inequality | compile error |
| `=` in conditions | possible (C/C++) | syntax error | equality | N/A | compile error |

Brava borrows `=` for assignment and `==` for equality from C, `<>` for
inequality from Pascal and SQL, and `=` for named arguments from
Python. The combination is internally consistent: `=` is for binding
(declarations, assignments, named arguments, key-value pairs), `==` is
for testing equality, and `<>` is for testing inequality. `/=` has no
meaning, so neither the C nor the Ada reading can mislead.
