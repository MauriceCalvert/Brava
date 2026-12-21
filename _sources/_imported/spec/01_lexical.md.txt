# 1. Lexical elements

*Normative specification. For design rationale, see [`rationale/08_naming_and_conventions.md`](../rationale/08_naming_and_conventions.md).*

## 1.1 Naming conventions

Naming conventions carry semantic meaning. The compiler enforces them.
Every name of two or more characters belongs to one of three
**categories**, read from its letters alone. A single capital letter is a
type parameter (R-01-IDENT_CASE-13).

<!-- R-01-IDENT_CASE-1, normal -->
- **Variables, functions and parameters** contain no uppercase letter —
  `counter`, `c1`, `utf8_length`, `half_way_point`.

<!-- R-01-IDENT_CASE-2, normal -->
- **Constants** contain no lowercase letter — `PI`, `RATE_44100`,
  `D2`, `HALF_WAY_POINT`.

<!-- R-01-IDENT_CASE-10, normal -->
- **Type-category names** — types, classes, groups, contracts,
  packages, gateways, union variants, enumeration literals, units and
  scales (§2.14) — begin
  with an uppercase letter, contain a lowercase letter and contain no
  underscore — `HalfWayPoint`, `HTTPServer`, `D435Camera`, `Utf8`.

<!-- R-01-IDENT_CASE-11, normal -->
**Classification is by letters.** The category is decided by the
name's letters (A–Z, a–z) only. Digits have no case and never affect
classification: `c1` is a variable name, `RATE_44100` and `D2`
constants, `D435Camera` and `Utf8` type-category names. A name
with no letters is not an identifier (`_`, §1.1.1).

<!-- R-01-IDENT_CASE-12, normal -->
**Consecutive capitals are allowed** in type-category names:
`HTTPServer` and `HttpServer` are both legal. The skeleton rule
(R-01-SKELETON-2) stops the two coexisting.

<!-- R-01-IDENT_CASE-13, robust, E_LEX_CASE -->
**A single capital letter names a type parameter, and nothing else**:
`T`, `K`, `V`, `E`, `U`. A class, group or type lists its
parameters after its name (`class List(T)`, `type Result(T, E)`,
`Map(K, V)`); in a function signature, writing the letter introduces
the parameter (`function first(items: List(T)) return T`,
R-11-TYPEPARAM-3), optionally with a contract at its first occurrence
(`x: T: Comparable`, R-07-PARAM-5) or as a `type` parameter (`to: type
U: Numeric`, R-11-TYPEPARAM-1). Every type-category name has two or
more characters, so a type parameter never collides with a type name,
and its spelling marks it at every use. `I` and `O` are excluded
(R-01-SHORT_NAME-2). A word in a parameter list (`class List(Element)`)
is rejected with `E_LEX_CASE`: it is a type name, not a parameter.

```brava
current_count   # variable (no uppercase letter)
half_way_point  # variable
c1              # variable (digits have no case)
utf8_length     # function
PI              # constant (no lowercase letter)
MAX_SIZE        # constant
RATE_44100      # constant
D2              # constant (digits have no case)
Index           # type
HalfWayPoint    # type
HTTPServer      # type (consecutive capitals)
D435Camera      # type (digits have no case)
T               # type parameter (a single capital letter)
```

<!-- R-01-IDENT_CASE-7, robust, E_LEX_CASE -->
A name that fits no category is rejected at its definition site: a
lowercase initial with an uppercase letter (`myVector`), or a
type-category spelling with an underscore (`Half_way_point`,
`Half_Way_Point`).

<!-- R-01-IDENT_CASE-8, robust, E_LEX_CASE -->
A name of two or more characters with no lowercase letter (e.g.
`D435`, `D2`, `UI`) used in a type, type-parameter, package, contract
or variant position is rejected: it is a constant.

<!-- R-01-UNDERSCORE-1, robust, E_LEX_CASE -->
**Underscore hygiene.** In variable, function and constant names an
underscore appears only singly, between two letters or digits:
`__x`, `_x`, `x_` and `half__way` are rejected. (`_` on its own is
the discard sink, §1.1.1.)

<!-- R-01-SHORT_NAME-1, robust, E_NAME_SINGLE_CHARACTER -->
**Single-character names** are of two kinds: a lowercase letter names a
`for` loop variable or a function parameter (`for i in 1..10`,
`function sqrt(x: Coordinate)`, `atan2(y, x)`), and a capital letter
names a type parameter (R-01-IDENT_CASE-13). Every other name — local,
field, constant, function, type, variant or package — has two or more
characters; a single character there is rejected (`E = 2.718…` as a
constant, `x: Score = 0` as a local).

<!-- R-01-SHORT_NAME-2, robust, E_NAME_SINGLE_CHARACTER -->
`l`, `I` and `O` are never legal names, not even as loop variables,
parameters or type parameters: they read as `1`, `l` and `0`.

*Notation.* In signatures, a single capital letter is Brava: it is the
type parameter of R-01-IDENT_CASE-13 (`List(T)`, `Map(K, V)`). In the
syntax schemas of this specification, a few single letters are instead
metavariables of the notation, which a program replaces with a real
name: `X` for the type being declared (`type X is a..b`,
`layout X is … end X`), `D` and `N` for the `delta` and `digits`
parameters, `a` and `b` for bounds, `A | B` for union members, `P` and
`Q` for packages, `f` for the function named in `f'result` (§11.1.4).
Inline code in prose is Brava like a code block: its names obey
R-01-SHORT_NAME-1 — lowercase single characters only as parameters and
`for` variables, capitals only as type parameters — and only the
metavariables listed here are notation.

Illegal names:

```brava
Half_way_point  # type-category spelling with an underscore
Half_Way_Point  # likewise
myVector        # lowercase initial with an uppercase letter
D435            # as a type: no lowercase letter, so a constant
E               # as a constant: a single capital letter is a type parameter
half__way       # doubled underscore
x_              # trailing underscore
```

Documentation and example code use **descriptive identifiers**. Single
letters such as `x`, `i`, `n`, `c` are not used in spec or
rationale examples outside loop variables and the parameters of
formulas — `position_x`, `bucket_index`, `current_count`, `character`
are the canonical forms.

## 1.1.1 The discard sink `_`

<!-- R-01-DISCARD-1, normal -->
A single underscore `_` is a reserved lexical token meaning "discard
this value". It is not an identifier — it has no letters and is not
classified by the rules of §1.1.

Legal positions:

<!-- R-01-DISCARD-2, normal -->
`_` is legal as the left-hand side of an assignment:
`_ = compute_side_effect()`.

<!-- R-01-DISCARD-3, normal -->
`_` is legal as any target in a destructuring assignment:
`_, second = pair()`, `_, _, third = triple()`.

<!-- R-01-DISCARD-4, normal -->
`_` is legal as the variable in a `for` loop when the index is not
used: `for _ in 1..10 Io.print_line("tick") end for`.

<!-- R-01-DISCARD-5, robust, E_LEX_RESERVED -->
Reading `_` in any expression position is a compile error. `_` is not
a variable, not a constant, not a type-parameter name.

## 1.1.2 Name skeletons

<!-- R-01-SKELETON-1, normal -->
A name's **skeleton** is its letters and digits, lowercased, with
underscores removed. `HalfWayPoint`, `half_way_point` and
`HALF_WAY_POINT` share the skeleton `halfwaypoint`, so tools can find
one concept across the three categories.

<!-- R-01-SKELETON-2, robust, E_NAME_SKELETON -->
**One skeleton per category in a scope.** Two different names of the
same category (R-01-IDENT_CASE-1/-2/-10) whose skeletons are equal
may not both be visible in one scope: `Database` and `DataBase`,
`HTTPServer` and `HttpServer`, `half_way` and `halfway` are rejected
with `E_NAME_SKELETON`, naming both declarations. A scope's visible
names are its own declarations, those of every enclosing scope, the
package's zones and the public names of the packages it uses.
Fields are compared within their group or class, and variants and
enumeration literals within their union. Names of different
categories may share a skeleton: `point: Point` and
`max_size: Size = MAX_SIZE` are legal.

<!-- R-01-SKELETON-3, robust, E_NAME_SKELETON -->
**Packages: the whole build.** For packages the scope is the whole
build. A package's skeleton is the skeleton of each segment of its
full path (§12.11.7), and two different packages whose paths have
equal skeletons segment by segment are rejected with
`E_NAME_SKELETON`, naming both directories: `Net.HttpServer` and
`Net.HTTPServer` clash; `Net.Http` and `Web.Http` do not. Because the
check reads names, not the file system, the same tree means the same
packages on a case-sensitive and a case-insensitive file system
(R-12-DISK-6).

<!-- R-01-SKELETON-4, normal -->
**Bare glyphs have no skeleton.** A bare-glyph variant (`"A"`,
R-02-GLYPH-2) is named by its quoted literal, which is not an
identifier: the category, underscore and single-character rules do
not apply to it, and it takes no part in the skeleton rule. Glyphs
are compared exactly, code point by code point — unique within their
type (R-02-GLYPH-1) — so `"a"` and `"A"` are distinct members of
`CodePoint`, and a glyph never clashes with an identifier. A named
variant with a glyph (`Clubs as "♣"`) obeys every naming rule through
its name.

## 1.2 Comments

<!-- R-01-COMMENT-1, normal -->
Comments use the `#` token and extend to the end of the line.

<!-- R-01-COMMENT-2, normal -->
There is no block-comment syntax.

```brava
# this is a comment
count: Index = 42  # this is an inline comment
```

<!-- R-01-COMMENT-3, normal -->
`#` has no other parse in Brava (no operator role; integer remainder
is `Math.remainder`, integer quotient is `Math.quotient`). The single
character has no arithmetic interpretation to be confused with.

## 1.3 Numeric literals

<!-- R-01-NUMLIT_GROUP-1, normal -->
Underscores group digits in numeric literals for readability. They
carry no semantic meaning.

<!-- R-01-NUMLIT_GROUP-2, robust, E_LEX_NUM_UNDERSCORE -->
Underscore grouping is **strict and base-aware** — non-conforming
literals are compile errors.

### 1.3.1 Decimal literals

<!-- R-01-NUMLIT_DEC-1, normal -->
Decimal integers and reals group their digits in **threes**,
right-aligned from the units (or from the decimal point, on each
side). The leftmost (or rightmost-fractional) group may be 1–3
digits; every other group is exactly 3 digits.

```brava
1_000_000
999_999_999
3.141_592
1_234.567_890
```

<!-- R-01-NUMLIT_DEC-2, robust, E_LEX_NUM_UNDERSCORE -->
A decimal literal with a non-leftmost group whose length is not
exactly three digits (e.g. `1_0_00_000`, `12_3_456`) is rejected.

<!-- R-01-NUMLIT_DEC-3, robust, E_LEX_NUM_UNDERSCORE -->
A decimal literal with consecutive underscores (e.g. `1__000`) is
rejected.

<!-- R-01-NUMLIT_DEC-4, robust, E_LEX_NUM_UNDERSCORE -->
A decimal literal beginning or ending with an underscore (e.g.
`_999`, `999_`) is rejected.

Illegal: `1_0_00_000` (mixed-size groups), `12_3_456` (group of 1 in
the middle), `1__000` (consecutive underscores), `_999`, `999_`.

### 1.3.2 Hexadecimal literals

<!-- R-01-NUMLIT_HEX-1, normal -->
Hexadecimal literals use the `0x` prefix and group their digits in
**fours**, right-aligned from the least-significant nibble. The
leftmost group may be 1–4 digits.

```brava
MASK_BYTE:   Byte    = 0xFF
HEADER:      Word32 = 0x1A2B_3C4D
FULL_WORD:   Word64 = 0xFFFF_FFFF_FFFF_FFFF
```

<!-- R-01-NUMLIT_HEX-2, normal -->
Hex digits are case-insensitive (`0xff ≡ 0xFF`).

<!-- R-01-NUMLIT_HEX-3, robust, E_LEX_NUM_UNDERSCORE -->
A hexadecimal literal with a non-leftmost group whose length is not
exactly four digits (e.g. `0xFFFF_FFF`) is rejected.

<!-- R-01-NUMLIT_HEX-4, robust, E_LEX_NUM_UNDERSCORE -->
A hexadecimal literal with an underscore immediately following the
`0x` prefix (e.g. `0x_FF`) is rejected.

Illegal: `0xFFFF_FFF` (non-leftmost group of 3 in hex), `0x_FF`.

### 1.3.3 Binary literals

<!-- R-01-NUMLIT_BIN-1, normal -->
Binary literals use the `0b` prefix and group their digits in
**fours**, right-aligned from the LSB nibble. The leftmost group may
be 1–4 digits.

```brava
FLAGS:    Byte = 0b1010_0101
SIGN_BIT: Byte = 0b1000_0000
PATTERN:  Word16 = 0b1111_0000_1010_0101
```

### 1.3.4 Octal literals

<!-- R-01-NUMLIT_OCT-1, normal -->
Octal literals use the `0o` prefix and group their digits in
**threes**, right-aligned from the LSB. The leftmost group may be 1–3
digits. The grouping mirrors decimal's reading of 3-digit Unix
permission triples.

```brava
PERMS_RWX:   OctalWord = 0o755
PERMS_SETUID: OctalWord = 0o4_755
```

### 1.3.5 Literal typing

<!-- R-01-NUMLIT_TYPE-1, normal -->
Numeric literals carry no inherent type. They acquire one from
context — the declared type of the binding, the expected parameter
type, the type of the other operand in mixed arithmetic.

<!-- R-01-NUMLIT_TYPE-2, normal -->
With no context, an integer literal is a static `Integral` (§2.2):
exact, folded, and never stored.

<!-- R-01-NUMLIT_TYPE-3, robust, E_TYPE -->
A real literal that lands in no context is a compile error.

<!-- R-01-NUMLIT_TYPE-4, robust, E_NAME_AMBIGUOUS -->
Ambiguous overload resolution on a literal (`process(0)` where
`process` exists with parameter types `Index` and `Score`) is a
compile error; the user disambiguates with `process(Index(0))` or
`process(Score(0))`.

<!-- R-01-NUMLIT_TYPE-5, normal -->
Real-typed range bounds in `delta D a..b` and `digits N a..b`
declarations accept real literals in decimal-point or exponent
form. A leading `-` at the bound position is preserved.

<!-- R-01-NUMLIT_TYPE-6, normal -->
Every real-typed position accepts a real literal — initialisers,
group member defaults, operands, arguments, returns.

## 1.4 Character values

<!-- R-01-CHAR_STR-5, normal -->
**No character literals.** Brava has one quoted literal form,
`"..."`, and no escapes. A literal of one glyph is a `String` or a
single member of a glyph type, as its context decides (R-02-GLYPH-4):
`letter: CodePoint = "A"` is a member, `word: String = "A"` a string
of one code point. A code point is a member of the `Core` enumeration
`CodePoint` (R-02-CODE-2). The single quote is only the attribute
tick (§2.9).

```brava
letter: CodePoint = "A"
space:  CodePoint = " "        # the member Space
word:   String     = "A"        # a String of one code point
quote:  String     = """"       # doubled double quote embeds a literal "
```

<!-- R-01-CHAR_STR-2, normal -->
A doubled double quote `""""` inside a string literal embeds a
single literal `"` character.

<!-- R-01-CHAR_STR-6, normal -->
A code point that cannot be written in a literal (R-03-LITERAL-4) is
named (`Tab`, `LineFeed`) or given by number with `CodePoint'code(n)`
(R-02-CODE-3), which is checked at compile time for a static `n`:

```brava
newline: CodePoint = LineFeed
emoji:   CodePoint = CodePoint'code(0x1F600)
```

## 1.5 Operators and symbols

### 1.5.1 Assignment and comparison

- `=` — assignment, named arguments, key-value pairs in collection literals
- `==` — equality comparison
- `<>` — inequality comparison

<!-- R-01-OP_ASSIGN-1, normal -->
`=` appears in declarations, assignment statements, named arguments
in function calls, and key-value pairs in collection construction.
`==` and `<>` appear only in expressions.

<!-- R-01-NEQ-1, robust, E_NEQ_OPERATOR -->
Inequality is spelled `<>`. The Ada/C-style `/=` used in a comparison
(expression) position is rejected with `E_NEQ_OPERATOR`, directing the
programmer to `<>`. `/=` has this one meaning in every position: as a
statement (`x /= y`) it is rejected with `E_NEQ_OPERATOR` too. The lexer
keeps `/=` as a token only to give that diagnostic.

### 1.5.2 Arithmetic

<!-- R-01-OP_ARITH-1, normal -->
`+`, `-`, `*` are applicable to integers, range subtypes, delta
(fixed-point exact-decimal), and digits (IEEE-float) reals.

<!-- R-01-OP_ARITH-2, normal -->
`/` is **real division only** — applicable to digits (float) and
delta (exact-decimal) operands.

<!-- R-01-OP_ARITH-3, robust, E_TYPE -->
`/` applied to integer or range operands produces a compile error
directing the programmer to `Math.quotient` or `Math.remainder`.
Division by a unit operand is not a division of numbers and is defined
for every numeric type (R-02-UNIT-5).

<!-- R-01-OP_ARITH-4, normal -->
`**` is exponentiation; right-associative.

<!-- R-01-OP_ARITH-5, normal -->
Integer quotient and remainder are functions in package `Math`
(§17.4) — `Math.quotient(a, b)` and `Math.remainder(a, b)`.

<!-- R-01-OP_ARITH-6, robust, E_UNPROVEN -->
`Math.quotient(a, b)` and `Math.remainder(a, b)` require `b <> 0`, a
proof obligation at the call site (R-09-DIV-2): a zero divisor would
be a `DivisionByZero`, a logic panic.

<!-- R-01-OP_ARITH-7, normal -->
`Math.remainder` is Euclidean (result always in `0..|b|-1`).

### 1.5.3 Compound assignment

<!-- R-01-OP_COMPOUND-6, normal -->
`+=`, `-=`, `*=`, `**=` and `&=` are shorthand for the plain
assignment: `target op= e` means exactly `target = target op (e)`,
where `target` is anything a plain assignment accepts — a variable or
an element update `xs[i]`. The shorthand has no rules of its own: it is
accepted, typed and checked exactly as its long form, so an update the
long form rejects is rejected in the short form too (a `delta` product
must name its precision, R-02-DELTA-3, so `amount *= rate` is written
`amount = Currency(amount * rate)`).

```brava
total += score                  # total = total + score
counter += 1
output_text &= suffix           # output_text = output_text & suffix
counts[day] += 1                # counts[day] = counts[day] + 1
scale *= 2 + margin             # scale = scale * (2 + margin)
amount = Currency(amount * rate)      # delta: result precision named
```

There is no `/=`: `/=` is the rejected inequality in every position,
including as a statement (R-01-NEQ-1). A division update is written
`x = x / y`, or `x = Math.quotient(x, y)` for integers.

### 1.5.4 Comparison

- `==`, `<>`, `<`, `>`, `<=`, `>=`

<!-- R-01-OP_FLOAT_EQ-1, robust, E_FLOAT_EQUALITY -->
`==` and `<>` are not permitted on IEEE-float (`digits N`) types
(see §2.4.2) — use `Real.is_close(a, b, tolerance = ...)` from
package `Math`.

<!-- R-01-OP_CHAIN-1, robust, E_COMPARE_CHAIN -->
Comparisons are **non-chaining**: `a < b < c` is a syntax error;
write `a < b and b < c`.

### 1.5.5 Logical

- `not`, `and`, `or`, `xor`, `implies`

<!-- R-01-OP_BOOL-1, normal -->
`not` is a unary prefix operator. `and`, `or`, `xor`, `implies` are
binary infix operators sitting at a single precedence tier. Same-
operator chains of `and`, `or`, `xor` are left-associative; `implies`
does not chain (R-09-IMPLIES-2).

<!-- R-01-OP_BOOL-2, robust, E_TYPE -->
**Mixing** two of `{and, or, xor}` in one expression without
explicit parentheses is a syntax error.

```brava
a and b and c                # legal
(a and b) or c               # legal — parens force order
a and b or c                 # syntax error
not a and b                  # syntax error; write (not a) and b
                             # or not (a and b)
```

<!-- R-01-OP_BOOL-3, normal -->
`and` and `or` short-circuit (left to right). `xor` does **not**
short-circuit — both operands always evaluate. `implies` short-circuits:
its right operand is evaluated only when its left operand is TRUE
(R-09-IMPLIES-1).

<!-- R-01-OP_BOOL-4, robust, E_TYPE -->
The operands of `not`, `and`, `or`, `xor` and `implies` are Boolean.
A number, character, string or enumeration operand is `E_TYPE`, and so
is a value of a type parameter: a generic body is checked for the
parameter itself (R-11-TYPEPARAM-4), and no contract makes every type
it admits Boolean. A comparison (`n <> 0`) states the intent.

### 1.5.6 Other

<!-- R-01-OP_SYMBOL-1, normal -->
- `&` — concatenation of ordered sequences (String, List,
  Parser-sequence). Set and Map use named functions (`merge`,
  `intersect`, `difference`).
- `[]` — indexing (single element or range slice).
- `@` — reference (requires `use Memory`).
- `?` — reference existence check (comes with `@`).
- `|` — union type separator and case value separator.
- `.` — member access, query chain dot notation, hierarchical package names.
- `..` — range.
- `'` — type attribute enquiry.
- `to` — conversion of a quantity to another unit, or of a point to
  another scale (R-02-UNIT-9, R-02-SCALE-4); a contextual word
  (R-01-CONTEXTUAL-1), specified with §2.14 and not yet implemented.

### 1.5.7 Bitwise operations: package `Bits`

<!-- R-01-BITS_PKG-1, normal -->
Bit-level operations are not operators in Brava. They are functions
in package `Bits` (§17.4a):

```brava
use Bits

bit_and(flags, MASK)        # bitwise AND
bit_or(flags, PRESENT)      # set bits
bit_xor(flags, TOGGLE)      # flip bits
bit_not(flags)              # complement all bits
shift_left(value, 3)        # multiply by 8 (shift left 3)
shift_right(value, 1)       # divide by 2  (shift right 1)
```

<!-- R-01-BITS_PKG-2, normal -->
Applicable types are `Byte` and bounded integer range types.

<!-- R-01-BITS_PKG-3, robust, E_UNPROVEN -->
The shift amount passed to `shift_left` or `shift_right` must be a
non-negative `Integral` and strictly less than the bit width of the
left operand (`require`). A violation would be a `RangeOverflow`, a
logic panic, so a call whose shift amount is not proven in range is
rejected with `E_UNPROVEN` (R-00-VERIFY-4).

<!-- R-01-BITS_PKG-4, normal -->
`shift_right` is logical (zero-fill) on a type whose lower bound is
non-negative (`Byte` included) and arithmetic (sign-extend) on a type
with a negative lower bound; the dispatch is by left-operand type.

<!-- R-01-BITS_PKG-5, normal -->
Results on bounded range subtypes are range-checked. `shift_left(a, n)`
is the exact value `a * 2 ** n`: a set bit shifted out of the type is
`RangeOverflow`, never dropped; wrap-around is an explicit mask first
(R-17-BITS-5).

<!-- R-01-BITS_PKG-6, normal -->
Compound bitwise-assignment forms are gone. Rewrite as a plain
assignment over a `Bits.*` call:

```brava
flags = bit_and(flags, MASK)
count = shift_left(count, 2)
```

### 1.5.8 Overloadable operators

<!-- R-01-OP_OVERLOAD-1, normal -->
Classes may define these operators as functions:

- Arithmetic: `+`, `-`, `*`, `/`, `**`
- Concatenation: `&`
- Indexing: `[]`

A class's comparison operators `==`, `<>`, `<`, `>`, `<=`, `>=` are
derived by the compiler from its key projections, `equality_key` and
`order_key` (§6.4.2, R-06-HASH-3/4), so equality is always an
equivalence and ordering a consistent total order. A class function
named after a comparison operator is rejected with
`E_HANDWRITTEN_OPERATOR` (R-06-HASH-5).

<!-- R-01-OP_OVERLOAD-2, robust, E_FLOAT_EQUALITY -->
IEEE-float types have no `==` or `<>` (§2.4.2), so an approximate value
cannot be a class's `equality_key`, nor an `order_key` that also gives
the class its equality; the derived `==` is rejected with
`E_FLOAT_EQUALITY`. Ordering an approximate `order_key` is permitted.

## 1.6 Reserved words

<!-- R-01-RESERVED-1, normal -->
The following are reserved words: `and`, `assert`, `callback`,
`case`, `class`, `constructor`, `contract`, `delta`, `digits`, `else`, `elsif`,
`end`, `ensure`, `exit`, `external`, `for`, `from`, `function`,
`gateway`, `group`, `if`, `in`, `internal`, `is`, `layout`, `mutable`,
`not`, `or`, `package`, `panic`, `private`, `public`, `require`,
`respond`, `return`, `select`, `step`, `timeout`, `try`, `type`,
`use`, `when`, `while`, `with`, `xor`, `yield`, `implies`.

<!-- R-01-CONTEXTUAL-1, normal -->
**Contextual keywords** are words with a keyword meaning only in one
syntactic position; elsewhere they are ordinary identifiers and are not
reserved: `all` and `some` (the quantifier expressions `all x in xs: p` /
`some x in xs: p`, §9.4.2 — a quantifier is the word followed by an
identifier and `in`; elsewhere both are ordinary names), `next` (the loop-control statement `next` / `next when
<cond>`, §10.3.3 — as the first word of a statement followed by `when`
or by the end of the statement; elsewhere `next` names the iterator
advance `next(mutable it)`, §6.4.1, the position step `next(p)`,
R-02-POS-4, or any user declaration), `provides` (in a package or gateway header before `is`,
§12.14), `separate` and `exported` (after `is` in a function
declaration, §11.1.3, §16.8), `panics` (after a function's or a
function type's return type, §11.1.3, §11.7.1), `impure` (in a function
type, before its `panics` clause, §11.7.1), `invariant` (on a loop header, after the `while`
condition or the `for` range and `step`, §10.3.4), `code` (after `is`
or `Comparable` in a type declaration, R-02-CODE-1), `as` (between a
variant's name and its glyph or number, R-02-GLYPH-2, and between the
name of a unit or a scale and its symbol, R-02-UNIT-1), `except` (after
a run or a subset range, R-02-EXCEPT-1), `unit` (as the first word of a
unit declaration, and before the unit expression that ends a numeric
type declaration, follows the name or symbol of a scale, or follows a
type parameter's contract; §2.14, R-11-TYPEPARAM-5), `scale` (as the
first word of a scale declaration, and before the scale name that ends a
numeric type declaration, R-02-SCALE-2), `modulo` and `centred` (after the unit of a scale
declaration, R-02-MOD-1), `ahead`, `nearest` and `within` (the operations
of a modular scale and of a cyclic enumeration, called with a point or a
cyclic value first, R-02-MOD-4, R-02-MOD-5; elsewhere ordinary names), `to` (between a complete
operand and a unit expression, R-02-UNIT-9; in every other position,
the argument name of `round(x, to = T, mode = m)` included, `to` is an
ordinary name), `pi` (in the definition of a unit, R-02-UNIT-2), and the words of a layout body (§16.11.2: `bits`,
`bit`, `signed`, `each`, `times`, `to end`, `until`, `count`, `size`,
`present`, `tag`, `unless`, `peek`, `varint`, `per byte`, `reserved`,
`align`, `variant`, `big_endian`, `little_endian`, `msb_first`,
`lsb_first` — provisional pending the layout syntax review).

<!-- R-01-RESERVED-2, robust, E_LEX_RESERVED -->
A reserved word used as an identifier (variable, parameter, function,
type, package, contract name) is rejected.

<!-- R-01-REMOVED-1, robust, E_LEX_REMOVED_KEYWORD -->
The following words were removed from the language. A source token whose
spelling matches one of these is rejected at scan time with
`E_LEX_REMOVED_KEYWORD`, naming the replacement form. The token is
still tokenised (so the parser can continue and surface secondary
diagnostics) but the lexical rejection is the canonical signal.

- `div`, `mod`, `rem` — use `Math.quotient` and `Math.remainder`.
- `subtype`, `range` — unified under `type X is …` (`..` carries range).
- `band`, `bor`, `bxor`, `bnot`, `shl`, `shr` — use the `Bits` package
  (`Bits.bit_and`, `Bits.bit_or`, `Bits.bit_xor`, `Bits.not`,
  `Bits.shift_left`, `Bits.shift_right`).
- `spawn` — use the `Task` package (`Task.start`, `Task.detach`).
- `derives`, `implements` — replaced by `is <base>` and `is <contract>`
  for contract satisfaction; a provider unit's header uses the
  contextual `provides` (§12.14).
- `begin` — the function decl-section / body separator was removed;
  the body starts immediately after the signature's `is`.
- `loop`, `do` — replaced by `while` and `for` loop forms.
- `then` — removed; case arms are `when <pattern>` followed by
  the arm body (no separator), per §10.
- `approximate` — retired.
  `digits N a..b` is now the IEEE-float surface; `delta D a..b` is
  the Ada-style fixed-point surface (R-02-DELTA-1, R-02-FLOAT-1).
- `?.` — the removed safe-navigation operator is not a token
  (R-08-ONE-1); the spelling is rejected the same way, naming the `?`
  guard (`if x? ... end if`, guards joined with `and`) that replaces it.

Added: `layout` (the
introducer of a layout declaration, §16.11).

Added: `implies` (boolean implication, §9.4.1).

Added: `ensure` (postconditions, mandatory pair with `require` in the
Brava environment; see §11.1.4); `xor` (boolean exclusive-or,
non-short-circuit); `delta` (Ada-style fixed-point declaration head;
see §2.4).

Moved from reserved to contextual: `next`, so that the
library functions keep their names — the `Iterator(T)` advance
`next(mutable it)` (§6.4.1) and the position step `next(p)` (R-02-POS-4)
— while `next` / `next when` remain the loop-control statement
(R-01-CONTEXTUAL-1, §10.3.3).

## 1.7 Statement boundaries

<!-- R-01-STMT_BOUND-1, normal -->
Brava uses no semicolons.

<!-- R-01-STMT_BOUND-2, normal -->
The lexer inserts an implicit terminator when the last token on a
line *can* end a statement — an identifier, literal, `)`, `]`,
`end`, `TRUE`, `FALSE`, `NONE`.

<!-- R-01-STMT_BOUND-3, normal -->
Operators that cannot end a statement (binary `+`, `*`, `&`, `==`,
`and`, etc.) keep the next physical line continuing the same
statement.

<!-- R-01-STMT_BOUND-4, robust, E_TYPE -->
Continuation operators must appear at the **end** of the previous
line, not at the start of the next; an operator at the start of a
line whose predecessor already terminated is rejected at parse.

```brava
total: Price = first_value
      + second_value      # WRONG — implicit terminator fired after first_value;
                          #         the `+` on the next line fails to parse.

total = first_value +
        second_value      # correct.
```
