## 17.22 Parse

*Normative specification of the Parse package. Sections 17.22.8 and
17.22.9 are non-normative guidance. Worked programs are collected in
`examples/parsing/`. The design reasoning is in
[`rationale/14_structured_text.md`](../../rationale/14_structured_text.md).*

<!-- R-17-PARSE-1, normal -->
Parse provides typed combinators for recognising and parsing text, and
replaces regular expressions and hand-written parsers. One
parameterised type, `Parser(T)`, covers both regular languages and
context-free grammars.

<!-- R-17-PARSE-2, normal -->
A `Parser(T)` describes how to recognise a span of text and produce a
value of type `T`.
- **Atoms** such as `member_of(Digit)` and `char("x")` return
  `Parser(Match)`. They match text and produce a `Match`, which records
  what was matched and where (§17.22.4).
- **`map`** transforms the result type: `p.map(f)` is a `Parser(R)`,
  where `R` is the return type of `f`.
- **`combine`** joins two typed parsers in sequence into one value.
- **`rule`** refers to a parser by the function that returns it. This
  makes recursive grammars possible (§17.22.3).

Parse is a pure library: it adds no syntax and embeds no
sublanguage. Its functions build immutable parser values. UFCS (§0.4)
gives them dot-chain syntax, and compile-time evaluation of pure
constants (§12.9) builds constant parsers when the program is
compiled.

Design principles:

<!-- R-17-PARSE-3, robust -->
- **Parsers are values, not strings.** Every parser-building operation
  is a typed function call, so the compiler checks arities, types,
  ranges and capture names. A malformed parser constant is a compile
  error. A parser built from run-time values reports its defects as a
  `Result` (R-17-PARSE-24), never as a panic.
- **Composition uses ordinary operators and functions:**
  - `&` sequences `Parser(Match)` values;
  - `either` and `choice` are alternation;
  - `combine`, `skip_left` and `skip_right` sequence typed parsers;
  - `map` transforms a result;
  - `except` removes the spans another parser matches;
  - `rule` refers to a named grammar rule.
- **Captures are named.** A capture's name documents its purpose, and
  `group(m, name)` retrieves it.
- **Every parser matches leftmost-longest (R-17-PARSEBEH-1).** A program
  limits a match's extent by stating what it accepts, for example
  `none_of(delimiter)`. Quantifiers are greedy only; regular
  expressions' non-greedy quantifiers have no equivalent and are not
  needed.
- **The meaning of a parser is the set of texts it matches.** Matching
  is a function of the parser and the text alone, so its cost is
  bounded (R-17-PARSE-26, R-17-GRAMMAR-6). Lookahead, lookbehind and
  backreferences (which need backtracking) are written as post-match
  checks in ordinary Brava (§17.22.8).

<!-- R-17-PARSE-4, normal -->
**Rule-free parsers and grammars.** A parser that contains no `rule`
is **rule-free**. It denotes a regular language. A parser that contains
a `rule` is a **grammar**. It denotes a context-free language
(§17.22.3).
- One matching semantics (§17.22.2) applies to both kinds.
- The implementation chooses how to match: a rule-free parser through
  a finite automaton, a grammar through a chart parser. The program
  never chooses.
- The choice is observable only through the cost bounds
  (R-17-PARSE-26, R-17-GRAMMAR-6).


### 17.22.1 Parser(T)

```brava
class Parser(T) is Formattable
public

    # Atoms: match a single character or fixed text.
    # All return Parser(Match). Character classes are the program's
    # own glyph subsets, matched with member_of (R-17-PARSE-7).

    function char(c: String) return Parser(Match)
        require none
        ensure  none
    function text(s: String) return Parser(Match)
        require none
        ensure  none
    function any_char() return Parser(Match)
        require none
        ensure  none
    function any_char_all() return Parser(Match)
        require none
        ensure  none
    function member_of(of: type Glyphs: Discrete) return Parser(Match)
        require none
        ensure  none
    function whitespace() return Parser(Match)
        require none
        ensure  none
    function one_of(chars: String) return Parser(Match)
        require count(chars) >= 1
        ensure  none
    function none_of(chars: String) return Parser(Match)
        require count(chars) >= 1
        ensure  none
    function char_range(low: String, high: String) return Parser(Match)
        require low <= high
        ensure  none

    # Quantifiers: repetition of a parser.
    # Preserve the result type when T = Match.

    function optional(p: Parser(Match)) return Parser(Match)
        require none
        ensure  none
    function zero_or_more(p: Parser(Match)) return Parser(Match)
        require none
        ensure  none
    function one_or_more(p: Parser(Match)) return Parser(Match)
        require none
        ensure  none
    function repeat(p: Parser(Match), n: Integral) return Parser(Match)
        require none
        ensure  none
    function between(p: Parser(Match), min: Integral, max: Integral)
        return Parser(Match)
        require min <= max
        ensure  none

    # Sequence: parse a then b.

    function "&"(a: Parser(Match), b: Parser(Match))
        return Parser(Match)
        require none
        ensure  none

    # Alternation: parse a or b.

    function either(a: Parser(T), b: Parser(T)) return Parser(T)
        require none
        ensure  none
    function choice(options: List(Parser(T))) return Parser(T)
        require count(options) >= 1
        ensure  none

    # Anchors (zero-width position assertions).

    function start() return Parser(Match)
        require none
        ensure  none
    function finish() return Parser(Match)
        require none
        ensure  none
    function line_start() return Parser(Match)
        require none
        ensure  none
    function line_end() return Parser(Match)
        require none
        ensure  none
    function boundary_of(of: type Glyphs: Discrete) return Parser(Match)
        require none
        ensure  none

    # Captures (Parser(Match) only).

    function capture(p: Parser(Match), name: String)
        return Parser(Match)
        require none
        ensure  none

    # Exclusion (R-17-PARSE-28): what a matches, except a span b
    # matches exactly. b is rule-free.

    function except(a: Parser(T), b: Parser(S)) return Parser(T)
        require none
        ensure  none

    # Type transformation.

    function map(p: Parser(T), f: function(T) return R panics any)
        return Parser(R)
        require none
        ensure  none

    # Typed sequence.

    function combine(a: Parser(A), b: Parser(B),
                     f: function(A, B) return R panics any)
        return Parser(R)
        require none
        ensure  none
    function skip_left(a: Parser(A), b: Parser(B))
        return Parser(B)
        require none
        ensure  none
    function skip_right(a: Parser(A), b: Parser(B))
        return Parser(A)
        require none
        ensure  none
    function separated_by(p: Parser(T), separator: Parser(S))
        return Parser(List(T))
        require none
        ensure  none

    # Grammar rules (§17.22.3).

    function rule(f: function() return Parser(T)) return Parser(T)
        require none
        ensure  none

    # Display.

    function format(p: Parser(T), spec: String) return String
        require none
        ensure  none

end Parser
```

<!-- R-17-PARSE-5, normal -->
**Chained overloads.** Every atom `atom(args) return Parser(Match)` has a
chained overload `atom(p: Parser(Match), args) return Parser(Match)`
equivalent to `p & atom(args)`. This enables dot-chain syntax:

```brava
DATE: Parser(Match) = member_of(Digit).repeat(4)
    .char("-").member_of(Digit).between(1, 2)
    .char("-").member_of(Digit).between(1, 2)
```

which is equivalent to:

```brava
DATE: Parser(Match) = member_of(Digit).repeat(4) &
      char("-") & member_of(Digit).between(1, 2) &
      char("-") & member_of(Digit).between(1, 2)
```

**Notes:**

<!-- R-17-PARSE-6, normal -->
- **Atoms.**
  - `char(c)` matches the one character `c`.
  - `text(s)` matches the string `s`. `text("")` matches the empty
    string.
  - `any_char()` matches any one character except `LineFeed` and
    `CarriageReturn`.
  - `any_char_all()` matches any one character.
<!-- R-17-PARSE-7, robust, E_TYPE -->
- `member_of(Glyphs)` matches one code point that is a member of
  `Glyphs`, which must be `CodePoint` or a subset of it (§2.5.4,
  otherwise `E_TYPE`); `boundary_of(Glyphs)` matches the zero-width
  position between a member and a non-member (or the input's start or
  end). Parse has no built-in character classes (R-03-OPS_GLYPH-1):
  the program declares the subsets it means, and the examples of
  §17.22 use these:

  ```brava
  type Digit     is "0".."9"
  type Uppercase is "A".."Z"
  type Lowercase is "a".."z"
  type Letter    is "A".."z" except "[".."`"                       # ASCII letters
  type WordGlyph is "0".."z" except (":".."@", "[".."^", "`")      # letters, digits, "_"
  ```

  `whitespace()` matches one of `Space`, `Tab`, `LineFeed`,
  `CarriageReturn` — four named members, not a category.
<!-- R-17-PARSE-9, robust, E_UNPROVEN -->
- **Character sets.** `one_of(chars)` matches any one character of
  `chars`, and `none_of(chars)` matches any one character not in
  `chars`. Each treats its argument as a set of characters. Each
  requires a non-empty string, a logic obligation: unproven calls are
  `E_UNPROVEN`. `char_range(low, high)` matches one character whose
  code point lies from `low` to `high`.
<!-- R-17-PARSE-10, robust, E_UNPROVEN -->
- `char_range` requires `low <= high` (unproven, `E_UNPROVEN`).
<!-- R-17-PARSE-11, robust, E_UNPROVEN -->
- `between` requires `min <= max` (unproven, `E_UNPROVEN`).
<!-- R-17-PARSE-12, boundary -->
- `repeat(p, 0)` matches the empty string.
<!-- R-17-PARSE-13, normal -->
- **Sequence.** `a & b` matches `a` followed immediately by `b`,
  combining their spans into a single `Match`. Both operands must be
  `Parser(Match)`. `&` is associative: `a & b & c` matches `a`, then
  `b`, then `c`. To keep individual parts, use named captures
  (`.capture("name")`, then `group(m, "name")`), or the typed sequence
  `combine` (R-17-PARSE-27).
<!-- R-17-PARSE-14, normal -->
- `skip_left(a, b)` parses `a` then `b`, discards `a`'s result,
  returns `b`'s result. `skip_right(a, b)` is the mirror.
<!-- R-17-PARSE-27, normal -->
- **`combine(a, b, f)`** parses `a` then `b`. Its value is `f` applied
  to their two values, and its span is the two spans together. It
  completes the family of sequencing operations:
  - `&` sequences `Parser(Match)` values into one `Match`;
  - `combine` sequences any two typed parsers into one value;
  - `skip_left` and `skip_right` keep one of two values.

  A longer typed sequence nests: `combine(combine(a, b, f), c, g)`,
  where `f` builds a group the program declares for the partial
  result. `f` is called once, on the chosen derivation, after
  recognition (§17.22.2).
<!-- R-17-PARSE-15, normal -->
- `either(a, b)` matches `a` or `b`. Both must produce the same type
  `T`. Which alternative's result is kept, when both match, is fixed
  by §17.22.2.
<!-- R-17-PARSE-16, robust, E_UNPROVEN -->
- `choice(options)` is multi-way alternation over a `List` of
  parsers, as in `choice(List(text("if"), text("then")))`. It requires
  a non-empty list, a logic obligation: unproven calls are
  `E_UNPROVEN`.
<!-- R-17-PARSE-17, normal -->
- **Anchors** do not consume characters.
  - `start()` matches at the beginning of the input, and `finish()` at
    its end.
  - `line_start()` matches at the beginning of the input or after a
    `LineFeed`.
  - `line_end()` matches before a `LineFeed` or at the end of the
    input.
  - A `CarriageReturn` is an ordinary character to the line anchors.
<!-- R-17-PARSE-18, robust, E_NAME_AMBIGUOUS -->
- `capture(p, name)` wraps `p` in a named capture group. Capture names
  within one parser, its grammar closure included (R-17-GRAMMAR-3),
  must be distinct. A duplicate is a compile error when the parser is
  compile-time evaluable, and an `Err` of `build` (`DuplicateCapture`)
  when it is built from run-time values (R-17-PARSE-24). Captures exist
  only on `Parser(Match)`.
<!-- R-17-PARSE-28, robust, E_PARSER_RULE_IN_EXCEPT -->
- **Exclusion.** `except(a, b)` matches a span when `a` matches it and
  `b` does not match exactly that span. Its value is `a`'s value. It is
  the exception `A - B` of W3C EBNF: "an identifier, but not a
  keyword", "a name, but not `xml`", "text that does not contain
  `]]>`".
  - **`b` is rule-free.** A context-free language minus a regular one
    is context-free, so every grammar bound and check stays as stated.
    A rule in `b`, directly or through a rule's body, is
    `E_PARSER_RULE_IN_EXCEPT` when the parser is compile-time
    evaluable, and an `Err` of `build` with kind `RuleInExcept` when it
    is built from run-time values. `a` may be a grammar.
  - **The whole span is tested.** `b` is matched against the exact
    span `a` produced, never a prefix of it. On `"end"`,
    `except(one_or_more(member_of(Letter)), text("end"))` therefore
    matches `"en"`: that span is not `"end"`. To exclude a keyword as a
    whole word, state what surrounds the word, as in
    `boundary_of(Letter) & except(WORD, KEYWORD) & boundary_of(Letter)`,
    or use the exclusion where a grammar's neighbouring tokens already
    fix the word's extent.
  - **Derivation.** A derivation of `except(a, b)` is a derivation of
    `a` over the same span (§17.22.2). Captures inside `b` never report
    a value: `group` gives `NONE` for them. Their names still count for
    distinctness (R-17-PARSE-18).
  - **Analysis.** The closure checks treat an exclusion as its first
    operand (R-17-GRAMMAR-4, R-17-GRAMMAR-9). A rule whose every text
    some `b` removes is not reported as unproductive; it matches
    nothing. An exclusion counts as able to match the empty text when
    `a` can, so a cycle through an exclusion whose `b` removes only the
    empty text is still reported as cyclic.
  - **Error position.** A prefix read inside `a` is viable as it is for
    `a`; the exclusion applies once `a`'s span is complete
    (R-17-PARSEERR-4). One case is decided early. When `b` ends in an
    open repetition of a class (`zero_or_more`, `one_or_more`, or
    `between(p, n, …)` with no maximum, through sequences and captures)
    and that class holds every character `a` can read, then once `b`
    matches the span `a` has read, it matches every longer span `a`
    can read: the exclusion can never finish, and that read no longer
    makes a prefix viable. `Char* - (Char* ']]>' Char*)` is refused
    at the `>` that completes `]]>`, not at the end of the input.
  - **Cost.** A rule-free matcher reads an exclusion once for each
    start position that reaches it (R-17-PARSE-26). A grammar matches
    `b` once for each span that `a` completes (R-17-GRAMMAR-6).
<!-- R-17-PARSE-19, normal -->
- `map(p, f)` transforms the parsed result. Returns `Parser(R)` where
  `R` is the return type of `f`. This is the mechanism for producing
  typed values from text. `f` is called once on the chosen derivation
  after recognition.
<!-- R-17-PARSE-21, normal -->
- `separated_by(p, separator)` parses zero or more occurrences of `p`
  separated by `separator`. Returns the parsed values as a sequence,
  discarding the separators.
<!-- R-17-PARSE-22, structural -->
- Parsers are pure immutable values. They may be shared freely between
  tasks with no synchronisation.
<!-- R-17-PARSE-23, normal -->
- **Quantifiers operate on `Parser(Match)`.**
  - To repeat a typed parser, use `separated_by`.
  - To sequence typed parsers, use `combine`, `skip_left` or
    `skip_right`.
  - To transform a result, use `map`.

<!-- R-17-PARSE-24, robust, E_TYPE -->
**Built parsers.** The searching, replacing, splitting and full-parse
operations (§17.22.6) take a `BuiltParser(T)`: a parser that has been
checked and compiled.
- **Constant parsers.** A `Parser(T)` expression that is compile-time
  evaluable (§12.9) is accepted wherever a `BuiltParser(T)` is
  expected. The compiler builds it at compile time, and a defect is a
  compile error:
  - a duplicate capture name, `E_NAME_AMBIGUOUS`;
  - a parser too large to compile, `E_PARSER_TOO_LARGE`;
  - a cyclic rule, `E_PARSER_CYCLIC_RULE` (R-17-GRAMMAR-4);
  - an unproductive rule, `E_PARSER_UNPRODUCTIVE_RULE` (R-17-GRAMMAR-9).
- **Run-time parsers.** A parser built from run-time values is built
  explicitly with `build(p)`, which returns
  `Result(BuiltParser(T), ParseBuildError)` (§17.22.5). Every defect is
  an `Err`, never a panic.
- **Unbuilt parsers.** A `Parser(T)` that is not compile-time
  evaluable, passed where a `BuiltParser(T)` is expected, is a type
  error (`E_TYPE`).

<!-- R-17-PARSE-25, normal -->
**Prepared subjects.** Every search on a `String` (`find`, `find_after`,
`contains`, `matches`, `find_all`) prepares the whole text for the
parser, so its time is at least the length of the text. A scanner that
searches at many positions of one text prepares it once:
- `subject_of(s)` returns a `Subject`.
- `find_in(subject, built, start)` is `find_after` on it. `start` runs
  from 1 to `subject_size(subject) + 1`; a start outside that range
  finds nothing.
- `match_in(subject, built, at)` returns the match that starts exactly
  at `at`, or `NONE`. It does not look at the text after the match, so
  its time depends on the match and not on the text (R-00-INPUT-3).

<!-- R-17-PARSE-26, normal -->
**Matching cost of a rule-free parser.** The matcher propagates the
set of reachable text positions through the parser, node by node. It
does not backtrack, so a nested repetition such as `(a*)*b` or an
overlapping alternation such as `(a|aa)*b` costs a bounded number of
set steps and never grows exponentially (R-00-INPUT-3).
- **Time.** Let m be the parser's size in nodes, where a counted
  repetition counts once per round (the size that `build` limits to
  `MAX_PARSER_SIZE`, R-17-PARSE-24), and n the text's length in
  characters. A match takes at most m·(n + 1)² steps. A parser whose
  repetitions reach one position per round takes m·(n + 1) steps for
  the repetitions that run to the end of the text. An exclusion
  (R-17-PARSE-28) reads its operands once for each start position that
  reaches it, so a parser with exclusions takes at most m·(n + 1)³
  steps.
- **Repetition rounds.** A repetition takes at most one round per step
  of its count. A round that leaves the reachable set unchanged ends
  the count, so a zero-width operand with a count of 20000 takes one
  round.
- **Stack.** The stack depth of a match depends on the parser and not
  on the text: a run of 6000 repetitions needs the same stack as a run
  of 6.
- **Recovering captures.** This follows one path through the match.
  A repetition without a bound recovers its path in time proportional
  to the number of positions it spans. A counted repetition (`repeat`,
  `between`) that holds a capture recovers at most
  `MAX_CAPTURE_ROUNDS = 1000` rounds. A match that needs more has no
  match (`NONE`, or `Err` from `parse`).

Grammars have their own bounds (R-17-GRAMMAR-6).

```brava
class BuiltParser(T) is Formattable
public
    # The parser it was built from, for further composition.
    function source(b: BuiltParser(T)) return Parser(T)
        require none
        ensure  none
    function format(b: BuiltParser(T), spec: String) return String
        require none
        ensure  none
end BuiltParser

function find_word(input: String, word: String) return @Match
    require none
    ensure  none
is
    built: Result(BuiltParser(Match), ParseBuildError)
        = build(text(word).capture("word"))
    case built is
        when Ok
            return find(input, built.value)
        when Err
            return NONE
    end case
end find_word
```


### 17.22.2 Matching

<!-- R-17-PARSEBEH-1, normal -->
**Leftmost-longest, for every parser.** A parser denotes a language: the
set of texts it matches, with anchors evaluated against the whole
input. Matching is defined on that language alone, so it is the same
for rule-free parsers and grammars:
- **Ends.** At a start position `i`, the ends of `p` are every `j` such
  that the text from `i` up to `j - 1` is in the language of `p`.
- **Search.** `find` takes the leftmost `i` with at least one end, and
  the longest end there. `matches` requires `i = 1` and
  `j = count(s) + 1`. `find_all`, `split` and `replace_all` repeat the
  search after each match (§17.22.6).
- **Unobservable engine.** The engine affects cost only. Every result
  (match, captures, values, error position) is the same whichever
  engine runs.

<!-- R-17-PARSESEM-1, normal -->
**Disambiguation.** When several derivations span the chosen match,
exactly one is chosen, and its captures and values are the result
(R-00-INPUT-5). The choice is made top-down:
- **Alternation** (`either`, `choice`) takes the first alternative, in
  written order, that can derive its span. For example,
  `either(text("x").capture("left"), text("x").capture("right"))` on
  `"x"` reports the capture `left`.
- **Sequence** (`&`, `combine`, `skip_left`, `skip_right`,
  `separated_by`) gives each component, left to right, the longest
  extent that still lets the rest derive the remaining span.
- **Repetition** takes its rounds left to right, each round the longest
  such extent.
- **A rule reference** is its rule's body.

<!-- R-17-PARSESEM-2, normal -->
**Repeated captures.** A capture node can match more than once in the
chosen derivation: in a repetition's rounds, or in a rule that nests
itself. It then reports the **last instance to finish**: the last round
of a repetition, or the outermost of nested instances. A capture in an
alternative that the chosen derivation does not take reports `NONE`
(R-17-MATCH-4).


### 17.22.3 Grammars

<!-- R-17-GRAMMAR-1, normal -->
**Rules.** `rule(f)` refers to the parser that `f` returns.
- A **rule** is the function `f`, and a parser that contains `rule`
  references is a **grammar**.
- The grammar's **closure** is the set of rules reachable from it.
- `build`, or the compiler for a constant grammar, calls each rule in
  the closure exactly once and links the references into a finite
  graph. The built parser is that graph, so matching calls no rule
  function.
- A rule may refer to itself, directly or through other rules. This is
  how recursive structure is expressed:

```brava
function nested() return Parser(Match) require none ensure none is
    return either(member_of(Digit), char("(") & rule(nested) & char(")"))
end nested

NESTED: Parser(Match) = rule(nested)    # built at compile time
```

<!-- R-17-GRAMMAR-2, robust, E_TYPE -->
**Rule functions.** The argument of `rule` is a top-level or
package-level function (R-11-FNARG-2) with no parameters, whose
function type carries no effects (§11.7.1). Each condition is enforced:
- **Nested functions:** passing one is `E_TYPE`. A nested function
  cannot be stored in a parser node (R-11-NEST-2).
- **Effects:** passing a function whose type carries an effect is
  `E_TYPE`.

So a rule has a fixed identity, the closure is finite, and calling a
rule once is the same as calling it at every use.

<!-- R-17-GRAMMAR-3, normal -->
**Closure checks.** `build` checks every node of the closure, not only
the nodes written in the expression it receives:
- capture-name distinctness (R-17-PARSE-18);
- the size limit `MAX_PARSER_SIZE` (R-17-PARSE-24);
- rule-free excluded operands (R-17-PARSE-28);
- cyclic rules (R-17-GRAMMAR-4);
- unproductive rules (R-17-GRAMMAR-9).

<!-- R-17-GRAMMAR-4, robust, E_PARSER_CYCLIC_RULE -->
**Cyclic rules are rejected.** A rule is **cyclic** when it can derive
exactly itself: `A` ⇒⁺ `A`, with everything beside `A` on that path
able to match the empty text. An anchor counts as able to match the
empty text. Examples:
- `A = either(rule(A), text("x"))`;
- `A = text("") & rule(A)`;
- `A = rule(B)` with `B = optional(char("-")) & rule(A)`.

A cyclic rule gives a span infinitely many derivations, so
disambiguation (R-17-PARSESEM-1) would not terminate. A compile-time
evaluable grammar with a cyclic rule is `E_PARSER_CYCLIC_RULE`, naming
the rule. `build` of a run-time grammar returns `Err` with kind
`CyclicRule`. `build` decides cyclicity exactly over the closure,
treating an exclusion as its first operand (R-17-PARSE-28).
Recursion that consumes input on the way back to the same rule is not
cyclic: `nested` above is not, and neither is the left recursion of
R-17-GRAMMAR-5.

<!-- R-17-GRAMMAR-5, normal -->
**Left recursion.** A rule may call itself as its first element, as
long as each step consumes input:

```brava
type Num is 0..1_000_000

function add(left: Num, right: Num) return Num require none ensure none is
    return left + right
end add

function sum() return Parser(Num) require none ensure none is
    return either(combine(rule(sum), skip_left(char("+"), rule(term)), add),
                  rule(term))
end sum
```

The meaning is the language and its disambiguation (§17.22.2), so the
grammar needs no rewriting into a right-recursive form. Repetition adds
no rule depth (R-17-GRAMMAR-7), so a chain longer than `MAX_RULE_DEPTH`
uses `separated_by` and a fold instead.

<!-- R-17-GRAMMAR-6, normal -->
**Matching cost of a grammar.** Let m be the number of nodes in the
closure and n the text's length in characters.
- **Time and space.** A match takes at most m·(n + 1)³ steps and
  m·(n + 1)² space.
- **Exclusions.** Each span that the first operand of an exclusion
  completes adds one rule-free match of its excluded operand `b`
  (R-17-PARSE-26, R-17-PARSE-28) to that bound.
- **Why this bound** (R-00-INPUT-3): this is general context-free
  recognition. No algorithm is known that recognises every
  context-free language in linear time. A program that needs linear
  time keeps its parser rule-free (R-17-PARSE-26) or limits recursion
  to the nesting it needs.
- **Stack.** The stack depth of a match depends on the closure and not
  on the text. Recognition proceeds position by position, and values
  are built from the chosen derivation with an explicit stack.
  Deeply nested input reaches a limit (R-17-GRAMMAR-7), never
  `StackExhausted`.

*Non-normative.* An Earley recogniser with the Aycock–Horspool
treatment of empty matches meets these bounds. With Leo's
right-recursion optimisation it is linear for every LR-regular grammar,
which covers every deterministic grammar.

<!-- R-17-GRAMMAR-7, boundary -->
**Rule depth limit.** `MAX_RULE_DEPTH = 1000` limits the nesting of rule
references in the chosen derivation. A match that needs more has no
match: the search operations return `NONE`, and `parse` returns `Err`
(R-17-PARSEERR-5). Left recursion nests once per step; repetition adds
no depth.

<!-- R-17-GRAMMAR-8, boundary -->
**Chart limit.** `MAX_CHART_ITEMS = 16_777_216` limits the chart that
one grammar match may build. A match that would exceed it has no
match: the search operations return `NONE`, and `parse` returns `Err`
(R-17-PARSEERR-5). The size needed is checked before the space is
used.

<!-- R-17-GRAMMAR-9, robust, E_PARSER_UNPRODUCTIVE_RULE -->
**Unproductive rules are rejected.** A rule is **unproductive** when it
derives no finite string: none of its alternatives can finish. For
example, `A = char("x") & rule(A)` matches nothing, and neither does
`B` when `B = rule(C)` and `C = char("(") & rule(B)`. Every reference to
an unproductive rule is dead, even one beside a productive alternative,
as in `either(rule(A), text("y"))`, so the rule is a defect.
- A compile-time evaluable grammar with an unproductive rule is
  `E_PARSER_UNPRODUCTIVE_RULE`, naming the rule.
- `build` of a run-time grammar returns `Err` with kind
  `UnproductiveRule`.
- `build` decides productivity exactly, by a fixpoint over the closure,
  treating an exclusion as its first operand (R-17-PARSE-28).

Every rule of a built grammar is therefore productive and not cyclic.


### 17.22.4 Match

```brava
class Match is Formattable
public

    function matched(m: Match) return String
        require none
        ensure  none
    function position(m: Match) return Integral
        require none
        ensure  position'result >= 1 and position'result <= MAX_LENGTH + 1
    function length(m: Match) return Integral
        require none
        ensure  length'result >= 0 and length'result <= MAX_LENGTH
    function group(m: Match, name: String) return @String
        require none
        ensure  none
    function groups(m: Match) return Map(String, String)
        require none
        ensure  none

    function format(m: Match, spec: String) return String
        require none
        ensure  none

end Match
```

<!-- R-17-MATCH-1, normal -->
- `matched` returns the full text that the parser matched.
<!-- R-17-MATCH-2, normal -->
- `position` returns the **1-based character position** at which the
  match starts in the input.
  - `input[position(m)]` is the match's first character, and a match
    is sliced with the ordinary Brava idiom
    `slice(input, position(m) .. position(m) + length(m) - 1)`.
  - It is a *position* (which character?), not an *offset* (how far
    from the start?). Brava positions are 1-based by convention (§0,
    §3). Distances from the start, such as byte offsets and addresses,
    are the only 0-based quantities (see `TextPosition.offset` in
    §17.22.5).
  - `position(m)` lies in `1..MAX_LENGTH + 1` (an empty match at the
    end of the input is at position `count(input) + 1`), and
    `length(m)` lies in `0..MAX_LENGTH`. Both results carry those
    `ensure` ranges, so a caller converts them to a wider named range
    without a guard.
<!-- R-17-MATCH-3, normal -->
- `length` returns the number of characters in the matched text.
<!-- R-17-MATCH-4, robust, E_UNPROVEN -->
- `group` returns the text captured under `name`, or `NONE` if the
  capture did not participate (for example, inside an alternative the
  match did not take). It requires `name` to be a capture name defined
  in the parser (unproven, `E_UNPROVEN`).
<!-- R-17-MATCH-5, normal -->
- `groups` returns all captures that participated, as a Map
  mapping name to captured text.


### 17.22.5 ParseError

```brava
type TextOffset is 0..MAX_LENGTH + 1

group TextPosition is Equatable, Formattable
    line: TextOffset
    column: TextOffset
    offset: TextOffset
end TextPosition

type Severity is (Error, Warning)

group ParseError is Formattable
    severity: Severity
    position: TextPosition
    message: String
end ParseError

function format_error(e: ParseError) return String
    require none
    ensure  none

type ParseBuildErrorKind is (DuplicateCapture, TooLarge, CyclicRule, UnproductiveRule,
                             RuleInExcept)

group ParseBuildError is Formattable
    kind: ParseBuildErrorKind
    capture: @String = NONE     # the duplicated name, for DuplicateCapture
end ParseBuildError
```

<!-- R-17-PARSEERR-3, normal -->
- `ParseBuildError` is the error of `build` (R-17-PARSE-24):
  - `DuplicateCapture` names a capture name used twice in one parser or
    its closure;
  - `TooLarge` reports a parser larger than `MAX_PARSER_SIZE`, for
    example `between(p, 0, n)` with an astronomically large `n`;
  - `CyclicRule` reports a cyclic rule in the closure
    (R-17-GRAMMAR-4);
  - `UnproductiveRule` reports an unproductive rule in the closure
    (R-17-GRAMMAR-9);
  - `RuleInExcept` reports an exclusion whose excluded operand refers
    to a rule (R-17-PARSE-28).

<!-- R-17-PARSEERR-1, structural -->
- `TextPosition` records line (1-based), column (1-based), and byte offset
  (0-based) in the input string. `TextOffset` reaches `MAX_LENGTH + 1`
  because lines and columns are 1-based: the end of an input of
  `MAX_LENGTH` characters on one line is column `MAX_LENGTH + 1`.
- `ParseError` is used by `parse()` and by the structured text parsers
  in §20 (Html, Xml, Json). All share the same error type.
<!-- R-17-PARSEERR-2, normal -->
- `format_error` produces a string of the form
  `"line:column: severity: message"`.

<!-- R-17-PARSEERR-4, normal -->
**Error position.** `parse` (R-17-PARSEOP-8) reports exactly one
`ParseError`, of severity `Error`, at the end of the longest viable
prefix.
- A **viable prefix** is a prefix of the input that the parser can
  read: some derivation of the parser consumes it, with every anchor met
  on the way holding at its position in the input. For a parser
  without anchors, it is a prefix that some text in the parser's
  language begins with.
- The error is at position `p` such that the input up to `p - 1` is a
  viable prefix and the input up to `p` is not. It is the earliest
  point where no continuation can succeed, so it names the character
  that is wrong. For `DATE` (§17.22.9) on `"2024-1x-05"`, the error is
  at column 7, the `x`.
- When the whole input is a viable prefix but not in the language, the
  error is at `count(s) + 1`.
- The position is the same whichever engine runs (R-17-PARSEBEH-1).

<!-- R-17-PARSEERR-5, normal -->
**Error messages** (R-00-INPUT-7). A message is one of these fixed
forms:
- `unexpected end of input`;
- `unexpected character U+XXXX`, with four to six uppercase hex
  digits. A printable ASCII character is followed by its glyph in
  double quotes: `unexpected character U+0078 "x"`. Every other
  character, control characters and line feeds included, appears only
  as its code;
- `rule nesting exceeds MAX_RULE_DEPTH`, at the position where the
  limit was reached (R-17-GRAMMAR-7);
- `parse exceeds MAX_CHART_ITEMS`, at the position where the limit was
  reached (R-17-GRAMMAR-8).

<!-- R-17-PARSEERR-6, normal -->
**One error per parse.** `parse` returns at most one error and stops
there. A program that reports several errors writes its own driver over
`match_in` (R-17-PARSE-25), resynchronising at positions it chooses.
Such a driver records errors, so it keeps at most
`MAX_RECORDED_ERRORS` of them (R-00-INPUT-4). The structured-text
parsers of §20 are built this way and share that limit.



### 17.22.6 Operations

```brava
package Parse is

    use Collections
    use Pseudorandom                 # Seed and the seeded generator (sample)
public

    # Building a parser from run-time values (R-17-PARSE-24)

    function build(p: Parser(T))
        return Result(BuiltParser(T), ParseBuildError)
        require none
        ensure  none

    # Searching

    function matches(s: String, p: BuiltParser(T)) return Boolean
        require none
        ensure  none
    function contains(s: String, p: BuiltParser(T)) return Boolean
        require none
        ensure  none
    function find(s: String, p: BuiltParser(T)) return @T
        require none
        ensure  none
    function find_after(s: String, p: BuiltParser(T), start: Integral)
        return @T
        require start >= 1 and start <= count(s) + 1
        ensure  none
    function find_all(s: String, p: BuiltParser(T)) return List(T)
        require none
        ensure  none

    # Replacing (any Parser — the implementation knows match boundaries)

    function replace_first(s: String, p: BuiltParser(T), with: String)
        return String
        require none
        ensure  none
    function replace_all(s: String, p: BuiltParser(T), with: String)
        return String
        require none
        ensure  none
    function replace_first(s: String, p: BuiltParser(T),
                           with: function(T) return String panics any)
        return String
        require none
        ensure  none
    function replace_all(s: String, p: BuiltParser(T),
                         with: function(T) return String panics any)
        return String
        require none
        ensure  none

    # Splitting

    function split(s: String, p: BuiltParser(T)) return List(String)
        require none
        ensure  count(split'result) >= 1
    function split(s: String, p: BuiltParser(T), limit: Integral)
        return List(String)
        require limit >= 1
        ensure  count(split'result) >= 1

    # Full parse (expects entire string to match)

    function parse(s: String, p: BuiltParser(T))
        return Result(T, ParseError)
        require none
        ensure  none

    # Sampling (R-17-SAMPLE-1..4)

    type SampleCount is 0..MAX_SAMPLES
    type SampleLength is 0..MAX_SAMPLE_LENGTH

    function sample(p: BuiltParser(T), wanted: SampleCount,
                    seed: Pseudorandom.Seed, max_length: SampleLength)
        return List(String)
        require none
        ensure  count(sample'result) <= wanted
            and all found in sample'result: count(found) <= max_length
            and all found in sample'result: matches(found, p)

    # Convenience constants (rule-free Parser(Match))

    DIGITS: Parser(Match) = one_or_more(char_range("0", "9"))
    SPACES: Parser(Match) = one_or_more(whitespace())
    SIGN: Parser(Match) = optional(either(char("+"), char("-")))
    INTEGER: Parser(Match) = SIGN & DIGITS
    FRACTION: Parser(Match) = char(".") & DIGITS
    DECIMAL: Parser(Match) = SIGN & DIGITS & optional(FRACTION)
    LINE: Parser(Match) = zero_or_more(any_char())

    # Limits (R-00-INPUT-3)

    MAX_PARSER_SIZE = 1_000_000          # R-17-PARSE-24
    MAX_RECORDED_ERRORS = 100            # R-17-PARSEERR-6
    MAX_RULE_DEPTH = 1000                # R-17-GRAMMAR-7
    MAX_CHART_ITEMS = 16_777_216         # R-17-GRAMMAR-8
    MAX_SAMPLES = 10_000                 # R-17-SAMPLE-4
    MAX_SAMPLE_LENGTH = 4096             # R-17-SAMPLE-4
    SAMPLE_DRAWS = 64                    # R-17-SAMPLE-2

end Parse
```

<!-- R-17-PARSEOP-1, normal -->
- `matches(s, p)` returns TRUE if the entire string matches. It is
  equivalent to searching with `start() & p & finish()`. The other
  search operations do not anchor: they find `p` anywhere in the
  input.
<!-- R-17-PARSEOP-2, normal -->
- `contains` returns TRUE if the parser matches anywhere in the string.
<!-- R-17-PARSEOP-3, normal -->
- `find` returns the first (leftmost) match, or `NONE`. The return type
  is `@T`: when T = Match, it is `@Match`; when T = EmailAddress (via
  `map`), it is `@EmailAddress`.
<!-- R-17-PARSEOP-4, robust, E_UNPROVEN -->
- `find_after` returns the first match at or after character position
  `start`. It requires `1 <= start <= count(s) + 1`, which is 1-based
  and allows a zero-width match at `count(s) + 1`. A start outside that
  range would be an `IndexOutOfRange`, a logic panic, so an unproven
  call is `E_UNPROVEN`.
<!-- R-17-PARSEOP-5, normal -->
- `find_all` returns all non-overlapping matches, left to right.
<!-- R-17-PARSEOP-6, normal -->
- `replace_first` and `replace_all` substitute matched text. The string
  form inserts a literal replacement. The function form receives the
  parsed value of type T and computes the replacement (for
  `Parser(Match)`, captures are read through the `Match`). Both return
  the input unchanged if no match exists.
<!-- R-17-PARSEOP-7, robust, E_UNPROVEN -->
- `split` divides the string on non-overlapping matches. Adjacent matches
  or matches at boundaries produce empty strings. The `limit` variant
  splits into at most `limit` pieces, the last holding the unsplit
  remainder. It requires `limit >= 1` (unproven, `E_UNPROVEN`). The
  result has at least one piece (`ensure count(split'result) >= 1`,
  R-17-LIST-13).
<!-- R-17-PARSEOP-8, normal -->
- `parse` attempts to match the entire string. It returns
  `Ok(value)` on success, or `Err(error)` with the error of
  R-17-PARSEERR-4. Use it for structured parsing, where the whole input
  must conform.
<!-- R-17-PARSEOP-9, normal -->
- The convenience constants are rule-free and are built at compile
  time. `LINE` uses `any_char` (which excludes line breaks), so it
  matches a single line.

<!-- R-17-SAMPLE-1, normal -->
**Sampling.** `sample(p, wanted, seed, max_length)` returns up to
`wanted` distinct strings in the language of `p`, each at most
`max_length` characters long and each satisfying `matches(found, p)`.
Programs use it to test a parser against its own language, to generate
inputs for code that consumes the format, and to show what a grammar
accepts:

```brava
for found in sample(DATE, 100, 42, 20)
    assert parse(found, DATE) is Ok
end for
```

- **Texts, not values.** `sample` returns strings and never calls a
  `map` or `combine` function, so it raises no panic of theirs.
- **Deterministic.** The draws come from `Pseudorandom.generator(seed)`
  (§17.16), so the result depends only on the arguments and the Core
  version, and is the same on every target. `sample` uses no entropy.
  A program that wants a different sample on each run passes a seed it
  drew from `Random.entropy_generator()`.
- **Order.** The strings appear in the order the draws first produced
  them.
- **Characters.** An atom draws uniformly among the code points it
  accepts. A program that wants printable samples declares a printable
  glyph subset (R-17-PARSE-7).

<!-- R-17-SAMPLE-2, normal -->
**Draw budget.** `sample` draws candidates until it holds `wanted`
distinct strings or has spent `SAMPLE_DRAWS · wanted` draws, whichever
comes first. A result shorter than `wanted` means the budget ran out:
the language has fewer strings of length at most `max_length`, or its
strings kept repeating. A draw always terminates, because every rule of
a built grammar is productive and none is cyclic (R-17-GRAMMAR-4,
R-17-GRAMMAR-9).

<!-- R-17-SAMPLE-3, normal -->
**Checked candidates.** Every candidate is checked with `matches`, and
one that fails is discarded and counts against the budget.
- **Parsers without anchors.** The generator chooses only among parts
  that still fit in the remaining length. The first draw therefore
  succeeds whenever the language has a string of length at most
  `max_length`, and the result is empty exactly when it has none. A
  candidate can still fail `matches` when its chosen derivation
  (R-17-PARSESEM-1) nests rules deeper than `MAX_RULE_DEPTH`.
- **Parsers with anchors.** Anchors (`start`, `finish`, `line_start`,
  `line_end`, `boundary_of`) constrain neighbouring characters. The
  generator treats them as zero-width, and `matches` rejects candidates
  that violate them, so such a parser can yield fewer strings than its
  language holds, or none.

An implementation may skip the check for a candidate it can show to
match.

<!-- R-17-SAMPLE-4, boundary -->
**Cost.** `wanted` is at most `MAX_SAMPLES = 10_000`, and `max_length`
at most `MAX_SAMPLE_LENGTH = 4096`. Let m be the closure's size and L
the value of `max_length`.
- Preparation costs m·(L + 1)² time and m·(L + 1) space.
- Each draw costs m·(L + 1) steps to build, plus one `matches`
  (R-17-PARSE-26, R-17-GRAMMAR-6).
- There are at most `SAMPLE_DRAWS · wanted` draws.

The arguments are the program's own, not untrusted input, so this
bound stands in place of the linear default of R-00-INPUT-3.

*Non-normative.* An implementation draws a length uniformly among the
lengths up to `max_length` that the parser can produce. It then draws
a derivation of that length, weighting each choice by the number of
derivations it leads to. For an unambiguous rule-free parser, this
gives every string of the chosen length the same probability. An
ambiguous grammar favours strings with many derivations. To test inputs
outside the language, mutate sampled strings and keep the mutants that
`matches` rejects.



### 17.22.7 Behavioural notes

<!-- R-17-PARSEBEH-2, normal -->
- **Compile-time building.** A parser assigned to a constant
  (package-level or local UPPERCASE name) is a pure value. When it is
  compile-time evaluable, the compiler builds it at compile time
  (§12.9). A constant grammar is built with its whole closure
  (R-17-GRAMMAR-1).
<!-- R-17-PARSEBEH-3, normal -->
- **Runtime parsers.** A parser built from run-time values is checked
  and compiled by `build` (R-17-PARSE-24), which returns its defects as
  an `Err`. This is the only case where building happens at run time.
<!-- R-17-PARSEBEH-5, boundary -->
- **Empty matches.** `text("")` matches at every position, and so does
  `zero_or_more(p)`. Use anchors to constrain where an empty match
  occurs.
<!-- R-17-PARSEBEH-6, normal -->
- **Unicode.** Character operations work on Unicode code points. Parse
  pins no Unicode tables (§17.3) and classifies no characters. A
  character set is one of:
  - `member_of` over a glyph subset the program declares
    (R-17-PARSE-7);
  - `char_range`;
  - `one_of` or `none_of`.

  Text in other scripts is matched with a subset that names its code
  points.


### 17.22.8 From regular expressions

*Non-normative.* Regular expressions embed a sublanguage in a string
literal that the host compiler cannot check: a typo is a run-time
error, and a miscounted backslash is a silent logic bug. Parse
expresses the same intent with typed calls. The table maps each regex
construct to its Parse form.

| Regex | Parse | Notes |
|-------|-------|-------|
| `.` | `any_char()` | Excludes line breaks; `any_char_all()` includes them |
| `\d` | `member_of(Digit)` | `type Digit is "0".."9"`, declared by the program |
| `\w` | `member_of(WordGlyph)` | The program's own subset (R-17-PARSE-7) |
| `\s` | `whitespace()` | Space, tab, LF, CR |
| `\D` | `none_of("0123456789")` | |
| `[abc]` | `one_of("abc")` | |
| `[^abc]` | `none_of("abc")` | |
| `[a-z]` | `char_range("a", "z")` | Or `member_of(Lowercase)` |
| `X?` | `optional(X)` | |
| `X*` | `zero_or_more(X)` | |
| `X+` | `one_or_more(X)` | |
| `X{3}` | `repeat(X, 3)` | |
| `X{2,5}` | `between(X, 2, 5)` | |
| `XY` | `X & Y` | Sequence |
| `X\|Y` | `either(X, Y)` | Alternation; `choice` for several |
| `(X)` | `capture(X, "name")` | Captures are named |
| `^`, `$` | `start()`, `finish()` | Or `line_start()`, `line_end()` |
| `\b` | `boundary_of(WordGlyph)` | Boundary of the program's own subset |
| `(?m)`, `(?s)` | `line_start()` / `line_end()`, `any_char_all()` | Each mode is a choice of atom |
| `(?i)` | normalise case first with the program's own mapping, or use explicit sets | R-03-OPS_GLYPH-1 |

How Parse expresses the remaining regex features:
- **Non-greedy quantifiers (`X*?`).** State what the repetition
  accepts: `zero_or_more(none_of(">"))` instead of `.*?>`. Every
  parser matches leftmost-longest, so the extent follows from the
  language.
- **A lookahead that excludes** (`(?!end\b)\w+`, "a word that is
  not `end`"). Write the exclusion, with the boundaries that make it a
  whole word: `boundary_of(Letter) & except(WORD, text("end")) &
  boundary_of(Letter)` (R-17-PARSE-28).
- **Lookahead and lookbehind.** Match the full context and keep the
  part needed through a capture, or check the match afterwards in
  ordinary Brava. Several independent requirements, such as a password
  policy, are several `contains` checks, and each can report its own
  failure.
- **Backreferences (`\1`).** Extract with a parser, then compare with
  ordinary equality.
- **Possessive quantifiers and atomic groups.** These tune
  backtracking engines. Parse's matcher does not backtrack, so it
  needs no tuning.
- **Nested structure** (brackets, JSON, XML). Write a grammar
  (§17.22.3).


### 17.22.9 Worked examples

*Non-normative.* The programs in `examples/parsing/` show Parse on
real-world formats (CSV, logs, configuration files, URLs, dates). The
examples below illustrate the pieces specified above.

**A date (rule-free):**

```brava
use Parse

type Digit is "0".."9"

DATE: Parser(Match) = member_of(Digit).repeat(4).capture("year") &
      char("-") &
      member_of(Digit).repeat(2).capture("month") &
      char("-") &
      member_of(Digit).repeat(2).capture("day")

function date_year(line: String) return @String
    require none
    ensure  none
is
    found: @Match = find(line, DATE)
    if found?
        return group(found, "year")
    end if
    return NONE
end date_year
```

**Typed email addresses with `map`:**

```brava
use Parse

type Letter    is "A".."z" except "[".."`"
type WordGlyph is "0".."z" except (":".."@", "[".."^", "`")

LOCAL_CHAR: Parser(Match) = either(member_of(WordGlyph), one_of("._%+-"))
DOMAIN_CHAR: Parser(Match) = either(member_of(WordGlyph), one_of(".-"))

group EmailAddress is Equatable, Formattable
    local: String
    domain: String
    tld: String
end EmailAddress

function group_or_empty(found: Match, name: String) return String
    require none
    ensure  none
is
    captured: @String = group(found, name)
    if captured?
        return captured
    end if
    return ""
end group_or_empty

function make_email(found: Match) return EmailAddress
    require none
    ensure  none
is
    return EmailAddress(
        local = group_or_empty(found, "local"),
        domain = group_or_empty(found, "domain"),
        tld = group_or_empty(found, "tld"))
end make_email

EMAIL: Parser(EmailAddress) = (one_or_more(LOCAL_CHAR).capture("local") &
      char("@") &
      one_or_more(DOMAIN_CHAR).capture("domain") &
      char(".") &
      member_of(Letter).between(2, 63).capture("tld"))
    .map(make_email)
```

**Replacing with captures (named function, R-11-NOLAMBDA-1):**

```brava
use Parse

COMMA_NAME: Parser(Match) = one_or_more(member_of(Letter)).capture("last") &
      text(", ") &
      one_or_more(member_of(Letter)).capture("first")

function first_last(found: Match) return String
    require none
    ensure  none
is
    return group_or_empty(found, "first") & " " & group_or_empty(found, "last")
end first_last

function normalise(name: String) return String
    require none
    ensure  none
is
    return replace_all(name, COMMA_NAME, first_last)
end normalise
```

**A JSON grammar (rules, `combine`, typed values):**

```brava
use Parse

# Tokens (rule-free)
LBRACK: Parser(Match) = char("[").whitespace().zero_or_more()
RBRACK: Parser(Match) = whitespace().zero_or_more().char("]")
LBRACE: Parser(Match) = char("{").whitespace().zero_or_more()
RBRACE: Parser(Match) = whitespace().zero_or_more().char("}")
COMMA: Parser(Match) = whitespace().zero_or_more()
    .char(",")
    .whitespace().zero_or_more()
COLON: Parser(Match) = whitespace().zero_or_more()
    .char(":")
    .whitespace().zero_or_more()
# a doubled quote is one "
JSON_STRING: Parser(Match) = char("""") &
      zero_or_more(none_of("""")) &
      char("""")

type JsonValue is
    (StringValue(value: String),
     NumberValue(value: String),
     ArrayValue(elements: List(JsonValue)),
     ObjectValue(members: List(JsonMember)))

group JsonMember is Formattable
    key: String
    value: JsonValue
end JsonMember

function make_string(found: Match) return JsonValue
    require none
    ensure  none
is
    return StringValue(value = matched(found))
end make_string

function make_number(found: Match) return JsonValue
    require none
    ensure  none
is
    return NumberValue(value = matched(found))
end make_number

function make_array(elements: List(JsonValue)) return JsonValue
    require none
    ensure  none
is
    return ArrayValue(elements = elements)
end make_array

function make_member(key: Match, value: JsonValue) return JsonMember
    require none
    ensure  none
is
    return JsonMember(key = matched(key), value = value)
end make_member

function make_object(members: List(JsonMember)) return JsonValue
    require none
    ensure  none
is
    return ObjectValue(members = members)
end make_object

function json_value() return Parser(JsonValue)
    require none
    ensure  none
is
    return choice(List(JSON_STRING.map(make_string),
                       DECIMAL.map(make_number),
                       rule(json_array),
                       rule(json_object)))
end json_value

function json_array() return Parser(JsonValue)
    require none
    ensure  none
is
    return LBRACK
        .skip_left(separated_by(rule(json_value), COMMA))
        .skip_right(RBRACK)
        .map(make_array)
end json_array

function json_member() return Parser(JsonMember)
    require none
    ensure  none
is
    return combine(skip_right(JSON_STRING, COLON), rule(json_value), make_member)
end json_member

function json_object() return Parser(JsonValue)
    require none
    ensure  none
is
    return LBRACE
        .skip_left(separated_by(rule(json_member), COMMA))
        .skip_right(RBRACE)
        .map(make_object)
end json_object

JSON: Parser(JsonValue) = rule(json_value)     # built at compile time
```

The tokens are rule-free. `json_value`, `json_array`, `json_member` and
`json_object` are the rules of one grammar, built once with its closure
(R-17-GRAMMAR-1).

**Splitting a log line:**

```brava
use Parse

SEPARATOR: Parser(Match) = one_or_more(whitespace())

function fields(line: String) return List(String)
    require none
    ensure  none
is
    return split(line, SEPARATOR)
end fields
```
