# FAQ 26 — Why are there no regular expressions?

Every mainstream language has regex. Brava does not. It has Parse
instead — a library of typed combinator functions that build patterns
from ordinary Brava code. This will surprise any programmer who has used
regex for the past 20 years. This FAQ explains what Parse is, why it
replaces regex, and what it looks like in practice.


## What happens in other languages

### JavaScript, Python, Ruby, Perl

Regex is a first-class feature with dedicated syntax (`/\d+/` or
`re.compile(r"\d+")`). The pattern is a string containing a
mini-language — character classes, quantifiers, groups, backreferences,
lookahead, flags. The host compiler cannot check it; errors appear at
runtime.

### Java, C#, Go, Rust

Regex is a library, not syntax, but the pattern is still a string.
`Pattern.compile("\\d{4}-\\d{2}-\\d{2}")` in Java requires doubled
backslashes because `\d` is not a valid Java escape. Rust's raw
strings (`r"\d{4}"`) help, but the pattern is still unchecked until
runtime.

### All of the above

Regex has two fundamental problems:

1. **It's a second language inside a string.** The host compiler sees
   an opaque string. A typo (`[a-z` missing the close bracket) is not
   a compile error — it's a runtime exception. The pattern's structure
   is invisible to tools, IDE completion, and type checking.

2. **Performance is unpredictable.** Most regex engines backtrack.
   Certain patterns take exponential time on adversarial input — the
   ReDoS (Regular Expression Denial of Service) vulnerability class.
   The programmer has no practical way to predict which patterns are
   safe.


## What Brava does

Brava has no regex syntax, no regex strings, and no regex library. It
has the Parse package ([§17.22](../spec/library/parse.md)), which
provides the same matching power through typed functions.

### Building a parser

```brava
use Parse

type Digit is "0".."9"

DATE: Parser(Match) = member_of(Digit).repeat(4).capture("year") &
      char("-") &
      member_of(Digit).repeat(2).capture("month") &
      char("-") &
      member_of(Digit).repeat(2).capture("day")
```

Compare with the regex: `(\d{4})-(\d{2})-(\d{2})`

Every part of the parser is a typed function call. The compiler checks
arities, types, and preconditions: `member_of(Digit).between(5, 2)`
breaks the `min <= max` precondition of `between` and is rejected at
compile time. A duplicate capture name in a constant parser is a
compile-time error. There are no built-in character classes: the
program states what a digit is (`type Digit is "0".."9"`), so there is
no hidden question of whether `\d` means ASCII or every numeral system.

### Using a parser

```brava
found: @Match = find(line, DATE)
if found?
    year: @String = group(found, "year")
    ...
end if
```

`find` returns `NONE` when nothing matches; `if found?` narrows `found`
to a `Match` inside the branch. `group` returns `@String`, because a
capture inside an alternative the match did not take has no text.

### How it compiles

A parser assigned to a constant is evaluated at compile time to a
deterministic finite automaton ([§12.9](../spec/12_packages.md)). At
runtime, `find(line, DATE)` runs the automaton — a state-machine
traversal that is linear in the length of the input, with no
backtracking, and no ReDoS vulnerability. A parser built from run-time
values is compiled once by `build(p)`, which reports its defects as a
`Result` rather than a panic.


## Why Brava has no regex

### 1. Patterns are values, not strings

A regex is a string containing an untyped mini-language. A parser is a
value built from typed functions. The compiler checks it. The IDE can
autocomplete it. Refactoring tools can rename captures. A parser can
be stored in a constant, passed as a parameter, and returned from a
function. This is the difference between "a string that happens to
contain a pattern" and "a pattern."

### 2. Compile-time verification

`member_of(Digit).repeat(4)` is checked at compile time: `member_of`
takes a declared glyph subset and returns a `Parser(Match)`, and
`repeat` takes a `Parser(Match)` and an integer count. If any part is
wrong, the compiler reports it. A regex string like `"\d{4"` (missing
close brace) is not checked until runtime.

### 3. Linear-time guarantee

Rule-free parsers compile to finite automata. Matching is always O(n)
in the input length. There is no backtracking, no exponential blowup,
no ReDoS. The programmer cannot accidentally write a parser that takes
hours on adversarial input. Grammars (parsers with recursive rules)
run on a chart parser with its own stated cost bound.

### 4. Composability

Patterns are values. They compose with `&` (sequence) and `either`
(alternation). Complex patterns are built from named parts:

```brava
type Letter    is "A".."z" except "[".."`"
type WordGlyph is "0".."z" except (":".."@", "[".."^", "`")

LOCAL_CHAR: Parser(Match) = either(member_of(WordGlyph), one_of("._%+-"))
DOMAIN_CHAR: Parser(Match) = either(member_of(WordGlyph), one_of(".-"))
TLD: Parser(Match) = member_of(Letter).between(2, 63)

EMAIL: Parser(Match) = one_or_more(LOCAL_CHAR).capture("local") &
      char("@") &
      one_or_more(DOMAIN_CHAR).capture("domain") &
      char(".") &
      TLD.capture("tld")
```

Each sub-parser has a name that documents its purpose. Each can be
tested independently. Compare with the equivalent regex:
`[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,63}`

The `map` combinator goes one step further: it turns a `Parser(Match)`
into a `Parser(T)` that yields a typed value, such as an
`EmailAddress` group, instead of text to be taken apart again.

### 5. Readability

`member_of(Digit).repeat(4) & char("-") & member_of(Digit).repeat(2)`
is longer than `\d{4}-\d{2}` but clear to any programmer, including one
who has never seen the code before. Regex requires memorising a
symbol vocabulary (`\d`, `\w`, `\s`, `\b`, `(?=`, `(?:`, `(?!`, ...)
that varies slightly between languages.

### 6. Minimality

Pattern matching can be expressed with functions, types, and operator
overloading, all of which Brava already has. Parse is therefore an
ordinary library: it adds no syntax and embeds no sublanguage. Adding
regex would mean adding a second language to Brava for a capability
that Brava itself expresses.


## What Parse cannot do

Parse omits the features that require backtracking:

- **Lazy quantifiers.** Every parser matches leftmost-longest. State
  what the repetition accepts: `zero_or_more(none_of(">"))` instead of
  `.*?>`.
- **Lookahead/lookbehind.** Match the full context and keep the part
  needed through a capture, or check the match afterwards. A negative
  lookahead that excludes a word, `(?!end\b)\w+`, is an exclusion:
  `boundary_of(Letter) & except(WORD, text("end")) &
  boundary_of(Letter)`.
- **Backreferences.** Extract with a parser, then compare with
  ordinary equality.
- **Mode flags** (`(?i)`, `(?m)`, `(?s)`). Each mode is a choice of
  atom (`line_start()`, `any_char_all()`), or normalise the input
  first.
- **Recursive patterns.** Write a grammar from named rules
  ([§17.22.3](../spec/library/parse.md)).

Each omission eliminates a class of performance pathology and leads to
a solution that is more readable and more robust. See §17.22.8 of the
[Parse specification](../spec/library/parse.md) for detailed
alternatives, `examples/parsing/` for worked examples, and
`examples/ebnfparse/` for grammars written in W3C EBNF.


## What changes in practice

### The first day: where's my regex?

You will reach for `/\d{4}-\d{2}-\d{2}/` out of habit. The replacement
is `member_of(Digit).repeat(4) & char("-") & member_of(Digit).repeat(2)
& char("-") & member_of(Digit).repeat(2)`. It's more verbose. After a
few patterns, the verbosity feels like clarity.

### The migration table

§17.22.8 of the [Parse specification](../spec/library/parse.md)
provides a complete mapping from regex constructs to Parse equivalents.
The most common mappings:

| Regex | Parse |
|-------|-------|
| `.` | `any_char()` |
| `\d` | `member_of(Digit)` with `type Digit is "0".."9"` |
| `\w` | `member_of(WordGlyph)` (the program's own subset) |
| `\s` | `whitespace()` |
| `[abc]` | `one_of("abc")` |
| `[^abc]` | `none_of("abc")` |
| `[a-z]` | `char_range("a", "z")` |
| `X?` | `optional(X)` |
| `X*` | `zero_or_more(X)` |
| `X+` | `one_or_more(X)` |
| `X{3}` | `repeat(X, 3)` |
| `X{2,5}` | `between(X, 2, 5)` |
| `X\|Y` | `either(X, Y)` |
| `(X)` | `capture(X, "name")` |
| `^`, `$` | `start()`, `finish()` |

### For structured text, use a parser

Regex is often used to parse HTML, XML, or JSON. This is famously
unreliable — regex cannot handle nesting. Brava provides dedicated
parsers ([chapter 20](../spec/20_structured_text.md)) that handle these
formats correctly, with proper error reporting. Use Parse for flat
patterns and your own grammars; use `Html`, `Xml` and `Json` for those
formats. The reasoning is in
[rationale chapter 14](../rationale/14_structured_text.md).


## Summary

| Feature | Regex | Parse |
|---------|-------|-------|
| Syntax | Embedded string | Typed functions |
| Compile-time checking | No | Yes |
| Performance guarantee | No (ReDoS) | Yes (automaton, O(n)) |
| Composability | String concatenation | Named, typed values |
| Readability | Dense symbols | Explicit function names |
| Captures | Numbered or named | Named only |
| Character classes | Built in, engine-defined | Declared by the program |
| Lazy quantifiers | Yes | No (state what is accepted) |
| Lookahead | Yes | No (capture or check post-match) |
| Backreferences | Yes | No (extract, then compare) |

Brava trades regex brevity for compile-time checking, guaranteed linear
performance, and code that reads as prose. The learning curve is one
table lookup. The payoff is patterns that the compiler checks, that
colleagues can read, and that never surprise you at 3 AM with
exponential backtracking.
