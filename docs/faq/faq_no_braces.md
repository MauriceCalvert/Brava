# FAQ 08 — Why `is` … `end` instead of braces?

Brava closes every block with a keyword — `end if`, `end for`,
`end while`, `end case`, or `end` followed by the name of the function,
class or package — where C-family languages use `}`. Statements end at
line breaks, not at semicolons. This FAQ explains the reasoning.


## What happens in other languages

### C, C++, Java, C#, Rust, JavaScript

Curly braces delimit blocks; semicolons terminate statements. This
syntax family has been dominant since C (1972) and is familiar to the
majority of working programmers. Its strengths are well known:
compact, unambiguous, tool-friendly. The brace style (K&R, Allman,
GNU) is a matter of taste, and teams standardise through formatters.

### Python

Indentation delimits blocks; no braces, no end markers. Statements
end at line breaks. Python showed that significant whitespace is viable
for a mainstream language. The approach eliminates brace-style debates
and ensures that visual indentation matches logical structure. The
trade-off is that invisible characters (tabs vs spaces) carry meaning,
and copy-pasting code can break indentation.

### Go

Braces delimit blocks; semicolons are inserted by the lexer at line
endings. `gofmt` enforces a single brace style. Go took the C syntax
family and removed the semicolons and style debates simultaneously.

### Ada and Pascal

Keywords delimit blocks: `begin`/`end`, `is`/`end`, `then`/`end if`,
`loop`/`end loop`. Statements end with semicolons. This tradition
predates C and remains in active use in safety-critical systems. Ada
is the primary language for aviation and defence software in many
jurisdictions, so the keyword-delimited style has decades of
real-world validation.


## What Brava does

Brava uses keyword delimiters with line-break-terminated statements:

```brava
function distance(a: Vector, b: Vector) return Coordinate is
    DX: Coordinate = b.east - a.east
    DY: Coordinate = b.north - a.north
    return DX * DX + DY * DY
end distance

if temperature > MAX_TEMP
    activate_cooling()
elsif temperature < MIN_TEMP
    activate_heating()
else
    idle()
end if

for i in 1..100
    process(i)
end for
```

A block opens with its construct (`function … is`, `if`, `for`,
`while`, `case … is`, `with`, `try`) and closes with the matching
`end`. There are no opening keywords such as `begin`, `then` or `loop`:
the construct's first line already says what kind of block follows.
Declarations and statements share one sequence inside a body.

There are no semicolons. The lexer inserts an implicit statement
terminator at a line break when the last token on the line can end a
statement — an identifier, a literal, `)`, `]`, `end`, `TRUE`, `FALSE`
or `NONE`. A statement continues across lines when the last token on a
line is an operator, comma, or opening parenthesis.


## Why Brava chose this syntax

### 1. End markers name what they close

`end if`, `end for`, `end distance` — each closing marker names the
construct it belongs to. In deeply nested code, this makes it clear
what each `end` closes:

```brava
            end if
        end for
    end with
end search
```

The compiler checks the names: `end` followed by the wrong function
name is an error, so a misplaced block is caught where it happens
rather than at the end of the file.

With braces, four consecutive `}` require the reader to count nesting
levels or rely on indentation. This matters less in well-formatted
short functions (where braces work perfectly well) and more in longer
or deeply nested code.

### 2. No brace-style debates

K&R, Allman, GNU, Whitesmiths, Horstmann — the brace placement debate
has consumed uncountable hours of engineering time. Go solved this with
`gofmt` and a single enforced style. Brava solves it by not having
braces. There is one way to write a function, an `if`, and a loop.
There is nothing to configure and nothing to debate.

### 3. No dangling-else ambiguity

In C-family languages, this is ambiguous:

```c
if (a) if (b) f(); else g();   // which if does else belong to?
```

The language resolves it (else binds to the nearest if), but the
resolution is not visually obvious. Brava's `end if` makes nesting
explicit — there is no ambiguity because every `if` has a matching
`end if`.

### 4. Line-break termination reduces noise

Semicolons at the end of every statement add visual noise without
carrying information — the line break already signals the end. Go
demonstrated that lexer-level semicolon insertion works reliably.
Brava follows the same approach: the lexer examines the last token on
each line and decides whether to insert an implicit terminator.


## What changes in practice

### The Ada/Pascal heritage is visible

If you have worked with Ada, Modula-2, or Pascal, Brava's syntax will
feel natural. If you have worked exclusively with C-family languages,
the keywords will feel verbose at first. The adjustment typically takes
a few days of writing code.

### Indentation is for humans, not the compiler

Unlike Python, Brava does not use significant whitespace. Indentation is
for readability — the compiler uses the `end` keywords to determine
block structure. Mis-indented code compiles (though an IDE
formatter would fix it on save), and copy-pasting code does not risk
breaking the programme.

### Long lines continue naturally

When a line ends with an operator, comma, or opening parenthesis, the
next line is a continuation:

```brava
total: Score = first_score +
               second_score +
               third_score

result = some_function(
    argument_one,
    argument_two,
    argument_three)
```

The operator goes at the end of the line, not at the start of the
next: a line that ends in `first_score` is a complete statement, and a
following line that starts with `+` is a syntax error. No backslash, no
special syntax. The rules match Go's lexer model.


## Summary

| Aspect | C-family | Python | Go | Ada | Brava |
|--------|----------|--------|----|-----|-----|
| Block delimiters | `{ }` | indentation | `{ }` | keywords | keywords |
| Statement terminator | `;` | line break | lexer-inserted `;` | `;` | lexer-inserted |
| End marker names construct | no | no | no | yes | yes |
| Brace style debates | yes | N/A | no (gofmt) | N/A | N/A |
| Dangling-else ambiguity | yes | no | yes | no | no |

Brava's syntax comes from the Ada/Pascal tradition rather than the C
tradition. Both have long track records in production software. The
keyword style trades compactness for explicitness — each closing marker
says what it closes, there is no brace-style variation, and there is no
dangling-else ambiguity.

For the full reasoning, see
[Syntax and operators](../rationale/07_syntax_and_operators.md).
