# 14. Structured text

Brava provides a uniform approach to parsing structured text: a
value-oriented typed-combinator library called `Parse` at its core,
with domain-specific packages (`Json`, `Xml`, `Html`) layered on top.
This chapter explains the design, why it rejects string-based regular
expressions and backtracking engines, and why one unified model
replaces what other languages distribute across regex libraries,
parser generators, and ad-hoc string manipulation.


## 1. One parser, three layers

**The problem.** Text processing crosses a wide spectrum: checking
whether a string is a valid Swiss phone number (regex-scale),
validating and extracting values from a JSON document (parser-
library scale), and walking a complete XML document with namespaces
(full parser scale). Most languages give these different tools: regex
engines, parser libraries, hand-written tokenisers. Each has its own
syntax, error model, and performance characteristics.

**The chosen solution.** One core and a family of applications,
sharing concepts and types:

- **`Parse`** (spec §17.22) — the core. Values, not strings. The
  single parameterised type `Parser(T)` covers regular languages
  (rule-free parsers, compiled to automata) and context-free grammars
  (parsers built from named rules, matched by a chart parser), with one
  matching semantics for both.
- **`Json`, `Xml`, `Html`** (spec §20) — format-specific parsers built
  on `Parse`: a Parse-pattern tokeniser under a plain-Brava structure
  builder.
- **`Utf8`** (spec §17.30) — the pure codec between bytes and
  strings (`decode`, `decode_replacing`, `encode`), plus byte-level
  validation for the occasional protocol-level byte scan.

**Why one system.** Sharing machinery eliminates mental mode-switching.
When a programmer understands `Parse`, `Json` and `Xml` follow as
applications. Error reporting uses one set of types (`TextPosition`,
`Severity`, `ParseError`, `format_error` — spec §17.22.5) across all
of them. Character classes are the program's own glyph subsets
(`member_of(Digit)`), one mechanism for every script. Composition
across levels is natural: the structured-text tokenisers are ordinary
Parse patterns, and a recursive parser delegates to DFA-compiled
sub-parsers for its flat tokens.


## 2. Parse: values, not strings

**The problem.** Regular-expression libraries typically construct
patterns from strings at runtime: `regex.compile("^[A-Z][a-z]+$")`.
The pattern is text; its meaning is hidden behind regex-engine
conventions (what does `[:alpha:]` mean here? is `\d` Unicode or ASCII?).
Errors surface at runtime. Refactoring is fragile — changing the anchor
character means editing string literals.

**The chosen solution.** Parsers are Brava values, built with named
function calls and sequenced with `&` — the same operator the
programmer already knows from string concatenation:

```brava
use Parse

type Digit  is "0".."9"
type Letter is "A".."z" except "[".."`"

# Match a Swiss postcode: four digits
POSTCODE: Parser(Match) = member_of(Digit).repeat(4)

# Match a Swiss phone number: optional +41 country code, 9 digits
SWISS_PHONE: Parser(Match) =
    optional(either(text("+41 "), text("+41")))
    & member_of(Digit).repeat(9)

# Match a Swiss IBAN: "CH" + 2 digits + 17 alphanumeric
IBAN_CH: Parser(Match) =
    text("CH") & member_of(Digit).repeat(2)
    & either(member_of(Letter), member_of(Digit)).repeat(17)
```

Every expression is a value of type `Parser(Match)`. Pattern
composition is ordinary function composition. A parser can be stored
in a constant, passed as a parameter, returned from a function, and
reused across call sites. The `map` combinator goes further: it
transforms a `Parser(Match)` into a `Parser(T)` producing a typed
domain value directly, so a parser can yield an `EmailAddress`
group rather than text to be re-dissected.

**Why.** Pattern values have the usual benefits of values: they are
introspectable (the compiler can analyse them), refactorable (renames
propagate), composable (combine two parsers to build a third), and
testable (each parser is an isolated unit).

The function-call syntax (`member_of(Digit) & member_of(Digit)`
instead of `\d\d`) is verbose for short patterns but linear in
complexity — a 10-element pattern is 10 tokens, not a cryptographic
puzzle. There is no string-pattern back door, and no built-in
character class either (chapter 15 §9.44): whether `\d`
means ASCII or every numeral system is exactly the hidden convention
the problem statement names. A program states its classes as glyph
subsets — `type Digit is "0".."9"`, `type Uppercase is "A".."Z"` —
and matches them with `member_of`; `one_of`, `none_of`,
`char_range` and `whitespace()` cover the rest.


## 3. Compile-time DFA construction

**The problem.** Regex engines evaluate patterns at runtime, often
with backtracking that leads to catastrophic performance (the
classic `(a|aa)*b` on "aaaaaaaab…" — exponential time on malformed
input). Backtracking is a known attack surface; ReDoS (regex denial
of service) has broken production systems at Slack, Stack Overflow,
and others.

**The chosen solution.** A non-recursive parser assigned to a
constant is a pure value; the compiler evaluates it at compile time
(spec §12.9) and stores the resulting deterministic finite automaton.
At runtime, matching is a table-driven state-machine traversal. No
backtracking. Match time is linear in input length, regardless of
pattern complexity.

```brava
# Compile-time constant: DFA built at compile time.
URL_CHAR: Parser(Match) = none_of(" " & Tab
                            & LineFeed & CarriageReturn)
URL: Parser(Match) = text("http") & optional(char("s")) & text("://")
    & one_or_more(URL_CHAR)

# Applied at runtime: linear-time table dispatch.
found: @Match = find(input, URL)
if found?
    process(matched(found))
end if
```

A parser built from runtime values is compiled explicitly by
`build(p)`, which returns `Result(BuiltParser(T),
ParseBuildError)` — the same linear-time guarantee, paying the
construction cost once. Its defects (a duplicate capture name, a DFA
too large to build) depend on the input that built it, so they are
values the program handles, not panics: a logic panic must be proven
absent, and nothing can prove a property of input not yet read. A constant parser has the same defects reported at compile time. A
grammar (a parser that contains `rule`) is matched by a chart parser
instead (section 4). The programmer never chooses the strategy, and the
choice cannot change a result.

**Why linear time for rule-free parsers.** Linear-time matching is the right
default for a systems language. Predictable performance matters more
than compact syntax. Applications handling external input (network
protocols, user uploads, log processing) cannot afford pattern-
dependent performance cliffs.

Quantifiers are deterministic. `optional`, `zero_or_more`,
`one_or_more`, `repeat(p, n)`, and `between(p, min, max)` have
leftmost-longest semantics and are greedy only, with no non-greedy variants — to
limit a match's extent, state what you accept (`none_of(delimiter)`,
`char_range`) rather than hoping the engine guesses correctly. The
use cases that regex solves with lookahead and lookbehind — "match X
only if followed by Y" — are expressed as compound parsers that match
the full context and extract the wanted part through captures, or as
post-match predicates on the captured value. Chapter 15 lists the
backtracking-engine features Brava does not adopt, and why.


## 4. Grammars: named rules, one semantics

**The problem.** A regular language cannot count: no rule-free parser
matches arbitrarily nested brackets. Nested formats need a context-free
grammar. One alternative is a `lazy(f)` combinator, which defers
building a parser until match time, with any parser containing it
matched by recursive descent with ordered choice. That makes the engine
part of the meaning:

- `either(text("a") & lazy(nothing), text("ab"))` fails on `"ab"`,
  while the same parser without the empty `lazy(nothing)` matches it.
  Adding a parser that matches only the empty text changes the
  language.
- Left recursion loops, so grammars have to be rewritten into a
  right-recursive form.
- Nesting depth is bounded only by the machine stack, so deeply
  nested input ends in `StackExhausted` instead of a defined outcome.

**The chosen solution.** A grammar is written from named rules, and its
meaning is its language:

- `rule(f)` refers to the parser that a top-level, parameterless,
  effect-free function returns. Such a function has a fixed identity,
  so `build` calls each rule once and links a finite graph: the
  grammar's closure. Capture names, size and cyclic rules are checked
  over the closure, at compile time for a constant grammar.
- Every parser, grammar or not, matches leftmost-longest. When several
  derivations span the match, a fixed order chooses one: the first
  written alternative, then the longest extent for each part from left
  to right. Results depend on the parser and the text, never on the
  engine.
- Left recursion is allowed, because the meaning is the language and
  the language does not depend on the order of evaluation.
- A rule that can derive exactly itself without consuming input (a
  cyclic rule) gives a span infinitely many derivations. It is
  rejected when the grammar is built (`E_PARSER_CYCLIC_RULE`), where
  the defect is decidable, instead of being detected during a match.
- `combine(a, b, f)` sequences two typed parsers into one value, so a
  grammar builds its typed result directly without going through
  captures.

**Why this cost bound.** General context-free recognition takes
m·(n + 1)³ time in the worst case, and no algorithm is known that
recognises every context-free language in linear time. Brava states
that bound and gives it two limits with defined outcomes:
`MAX_RULE_DEPTH` for nesting and `MAX_CHART_ITEMS` for the chart. An
Earley chart parser meets the bound with a stack depth that does not
depend on the text. Leo's optimisation would make it linear on every
deterministic grammar, right recursion included; the engine does not
apply it yet (a known, recorded performance gap), so a long
right-recursive chain costs quadratic time. A grammar written in W3C
EBNF loses most of that cost when `examples/ebnfparse` translates it,
since it rewrites tail right recursion into repetition. A program that
needs a linear bound for every input keeps its parser rule-free.

**Why the excluded operand of `except` is rule-free.** Exclusion is the
difference of two languages. A context-free language minus a regular one
is context-free, so `except(a, b)` with a rule-free `b` keeps every
grammar a grammar, with the same cost bound. A context-free language
minus another context-free one need not be context-free at all, and no
chart parser recognises it in general. The W3C grammars that use `A - B`
(XML's `CharData`, `Comment`, `PITarget`, `CData`) exclude regular
languages, so the restriction costs them nothing.

**Why one error, at the longest viable prefix.** `parse` reports the
first position at which no continuation of the input can succeed. That
is the character that is wrong, whichever engine runs. Recovery
strategies differ by format, so Parse does not choose one: a program
that reports several errors drives `match_in` itself and resynchronises
where its format allows. The structured-text parsers of chapter 20 are
built this way.

## 5. Named captures

**The problem.** Regex captures are positional (`\1`, `\2`, `$1`,
`$2`). Reading `$3.substring(2, 5)` tells the reader nothing about
what was captured.

**The chosen solution.** Captures are named:

```brava
DATE: Parser(Match) = member_of(Digit).repeat(4).capture("year")
    & char("-")
    & member_of(Digit).repeat(2).capture("month")
    & char("-")
    & member_of(Digit).repeat(2).capture("day")

found: @Match = find("2026-04-23", DATE)
if found?
    year: @String = group(found, "year")
    month: @String = group(found, "month")
    day: @String = group(found, "day")
    ...
end if
```

Captures are accessed by name with `group(m, name)`, returning
`@String` — a capture inside an unmatched branch of `either`
produces `NONE` in its slot. There are no numbered groups at all.

**Why.** Named captures are self-documenting and survive refactoring.
Adding a new captured group in the middle does not shift positional
numbers. Duplicate capture names within one parser are a compile
error when the parser is a constant; referencing a name the parser
never defines panics rather than silently returning nothing.


## 6. Json: structured data without ceremony

**The problem.** JSON parsing libraries in most languages either
return a dynamic value the programmer unwraps at every access (with
runtime errors on type mismatches), or reflect over user types (with
runtime errors on missing fields), or eagerly convert numbers to a
binary float type (silently corrupting a 20-digit integer).

**The chosen solution.** `Json` parses to an explicit union,
`JsonValue`, with `@T`-returning access helpers for safe navigation:

```brava
use Json

result: ParseResult = parse(input_string)
if not is_empty(result.errors)
    for e in result.errors
        log(format_error(e))
    end for
end if

name: @String = get_string(result.value, "name")
if name?
    process(name)
end if
```

Two decisions stand out. First, **numbers are strings**: `JsonNumber`
stores the number's textual representation, and the caller converts
to the Brava numeric type whose precision and range fit the use case
— no silent precision loss from premature conversion to IEEE float64.
Second, **the parser never panics on malformed input**: it records an
error, applies a recovery strategy, and continues, so the caller
receives a partial tree plus the complete error list in one pass.

For the boundary into typed domain values, the access helpers
(`get_member`, `get_string`, `get_number`, `get_bool`,
`get_element`) all return `@T` — `NONE` when the key is absent or
the value has the wrong shape — so the conversion code is ordinary
checked Brava, not a reflection layer.


## 7. Xml and Html: two parsers, two strictness profiles

**Xml** parses well-formed XML 1.0 with namespace extraction from
`xmlns` attributes. It checks syntactic well-formedness only — no
DTD or schema validation. It is the stricter of the two: duplicate
attributes, unquoted values, misnested elements, and unclosed
elements are errors, and exactly one root element is required.

**Html** parses well-formed HTML5 with the conventions real HTML
needs: void elements (`br`, `img`, …), auto-closing siblings
(`<p><p>` closes the first `p`), unquoted and boolean attributes,
and case-insensitive tags. It is *not* a browser-grade
error-recovery engine — it does not implement the WHATWG adoption
agency algorithm or the dozens of special-case rules browsers use to
interpret broken markup. It parses correct HTML correctly and
reports clear errors for incorrect HTML, recovering enough to keep
collecting diagnostics.

**Why the asymmetry.** XML is supposed to be well-formed — a
violation is a meaningful error, so Xml reports it as one. HTML's
*grammar* legitimately includes omitted close tags and bare
attributes, so Html accepts those by rule while still reporting
genuine malformations. Both return the same shape: a `ParseResult`
carrying the (possibly partial) document and the full error list.


## 8. Tokeniser plus structure builder

**The problem.** A DFA can recognise flat patterns efficiently but
cannot count — it cannot match a `<div>` to its `</div>` across
arbitrary nesting. Plain code can count, recurse, and maintain
state, but is verbose for character-level pattern matching.

**The chosen solution.** Every structured-text parser has two layers
(spec §20.1). Layer 1 is a tokeniser made of Parse patterns: tags,
strings, numbers, comments, entities — flat lexical elements,
recognised by DFAs via `find_after` walking a position cursor.
Layer 2 is a structure builder in plain Brava: a stack for the
markup languages (open tags push, close tags pop), recursive descent
for JSON.

The same division is available to user code directly: rule-free
`Parser` constants compile to automata, and a grammar (or an ordinary
recursive function) handles the nesting. A grammar's rule-free parts
are tokens for its chart parser, so each layer does what it is good
at.

**Why not one grammar formalism for everything.** A Yacc-style
grammar DSL is productive for large grammars but overkill for the
80% case of validating small patterns, and it would be a second
language inside the language. Composing two layers of ordinary
values and ordinary functions keeps the whole stack inspectable.


## 9. Error model

The Parse package defines the error-reporting types once, and every
structured-text parser imports them (spec §17.22.5, §20.2):

```brava
group TextPosition is Equatable, Formattable
    line: TextOffset                # 1-based
    column: TextOffset              # 1-based
    offset: TextOffset              # 0-based byte offset
end TextPosition

type Severity is (Error, Warning)

group ParseError is Formattable
    severity: Severity
    position: TextPosition
    message: String
end ParseError
```

Design rules: every error carries the exact source position; the
message says what was expected and what was found (`expected tag
name after </, found ">"`); severity distinguishes structural
violations (`Error`) from recoverable issues (`Warning` — duplicate
HTML attributes, implicitly closed elements); and the parsers never
panic on malformed input — they recover and keep collecting, so the
programmer fixes all the errors in one pass rather than one per run.

**Why a shared model.** A program that parses a request (JSON) and
validates nested fields (each with its own Parse pattern) reports
errors through one type and one `format_error` rendering
(`line:column: severity: message`), regardless of which parser
produced them.


## 10. What a complete parse looks like

A small example: parsing a Swiss postcode line from a CSV file.

```brava
use Parse

# "1204 Genève" — postcode, space, city name
CITY_LINE: Parser(Match) =
    member_of(Digit).repeat(4).capture("postcode")
    & char(" ")
    & one_or_more(none_of(",")).capture("city")      # to the next field

function parse_city_line(line: String) return @CityEntry
    require none
    ensure  none
is
    found: @Match = find(line, CITY_LINE)
    if not found?
        return NONE
    end if
    postcode_text: String = group_or_empty(found, "postcode")   # user helper: `if g?` … else ""
    city: String = group_or_empty(found, "city")
    return CityEntry(
        postcode = Discrete.parse(Postcode, postcode_text),
        city = city)
end parse_city_line
```

The pattern is a constant, so its DFA is built at compile time;
`find` applies it in linear time. For whole-input structured parsing
where failure detail matters, `parse(s, p)` returns
`Result(T, ParseError)` with line, column, and offset.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Core pattern matching | `Parser(T)` values, named atoms, automaton compilation | §17.22 |
| Sequencing / alternation | `&`, `combine`, `either`, `choice` | §17.22.1 |
| Quantifiers | `optional`, `zero_or_more`, `one_or_more`, `repeat(p, n)`, `between(p, min, max)` — deterministic, no backtracking | §17.22.1 |
| Named captures | `.capture("name")`; `group(m, "name")` returns `@String` | §17.22.1, §17.22.4 |
| Typed results | `map` and `combine` to domain types | §17.22.1 |
| Grammars | `rule(f)` over named rule functions; one semantics; left recursion; cyclic rules rejected | §17.22.3 |
| JSON parsing | `Json.parse` → `ParseResult`; numbers kept as strings | §20.6 |
| XML parsing | `Xml.parse`; well-formedness, strict errors | §20.5 |
| HTML parsing | `Html.parse`; HTML5 conventions, not browser recovery | §20.4 |
| Byte-level work | `Utf8` package | §17.30 |
| Error types | `TextPosition`, `Severity`, `ParseError`, `format_error` — shared | §17.22.5, §20.2 |
| Performance | Rule-free: at most m·(n+1)², linear for most parsers; grammars: m·(n+1)³, linear for deterministic grammars; limits with defined outcomes | §17.22.1, §17.22.3 |
