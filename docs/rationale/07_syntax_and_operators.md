# 07. Syntax and operators

Brava's surface is small: one shape for every compound statement, a
fixed ten-tier precedence table with complete rules for
associativity and chaining, and a lexer that rejects every removed
spelling with a diagnostic naming the replacement (§1.6). The
reserved words and symbols other languages rely on for separators
are catalogued in Chapter 15. This chapter explains the resulting
language shape.


## 1. One pattern for every compound statement

**The problem.** Ada, Pascal, and their descendants use different
separators for different compound statements. `case` uses `=>`. `if`
uses `then`. `while` uses `loop` as a body marker. `for` also uses
`loop`. `with` uses `do`. Functions use `begin`. Each separator was
justified in isolation; in aggregate, they were noise. A reader
encountering a new construct had to remember which separator went with
which keyword.

**The chosen solution.** Every compound statement now has the same
shape: a header, a newline, an indented body, and an `end KIND` closer.

```brava
if load >= 0.9
    status = "critical"
elsif load >= 0.7
    status = "high"
elsif load >= 0.5
    status = "normal"
else
    status = "low"
end if

case cmd is
    when Move
        handle_move(cmd.dx, cmd.dy)
    when Resize
        handle_resize(cmd.w, cmd.h)
    when Quit
        shutdown()
end case

while position < total
    process(items[position])
    position = position + 1
end while

for item in items
    log(item)
end for

for kind, tally in counts          # Map iteration destructures
    Io.print_line(f"{kind}: {tally}")
end for

for d in Mon..Fri                  # enums are ordered (§2.5)
    schedule(d)
end for

with handle: File = open("data.txt")
    content: String = read(handle)
    process(content)
end with

try
    content: String = open("/etc/config")
    parse(content)
when panic(e, info: PanicInfo)
    log(f"failed at {info.source}:{info.line}")
end try

select
    when reading: Reading = receive(meter_rx)
        process(reading)
    when command: Command = receive(control_rx)
        handle(command)
end select
```

**The full table.**

| Construct | Header | End |
|---|---|---|
| `if` / `elsif` / `else` | expression | `end if` |
| `case` / `when` | pattern | `end case` |
| `try` / `when panic` | pattern | `end try` |
| `while` | condition | `end while` |
| `for` | iterator (+ optional `step`) | `end for` |
| `with` | binding | `end with` |
| `select` / `when` | channel op | `end select` |

Concurrency has no statement form at all: `Task.start`,
`Task.detach`, `Task.join` are ordinary function calls (§13), and
the historical `spawn` keyword is in the removed-word list with a
diagnostic directing to the `Task` package (§1.6).

**Why this uniformity.** Uniformity gives the reader one rule across
every compound statement. The header sits on its own line, the body is
indented, and `end KIND` closes the construct — that pattern reads the
same for `if`, `case`, `try`, `while`, `for`, `with`, `select`, and
function bodies.

Conditional exits and continues (`exit when c`, `next when c`) are
retained because they are genuine conditional dispatchers, parallel to
`case when` and `try when panic`. Brava uses the `when` keyword for every
conditional dispatch, which gives the reader one place to look when
reading any selection construct.

**Infinite loops.** `while TRUE` is the infinite loop.


## 2. Declarations at point of use

Declarations are valid anywhere a statement is valid, typically at the
point of first use. The transition from "declaration section" to "body"
no longer exists, and the `begin` keyword that marked it is gone. Chapter
05 §6 covers the motivation.

Inside a compound statement, declarations are scoped to that body:

```brava
type Tally is 0..1_000_000

function summarise(transactions: List(Transaction)) return Summary
    require none
    ensure  none
is
    total: Currency = 0.0
    count_by_type: Map(TransactionType, Tally) = Map()

    for t in transactions
        total = total + t.amount                   # mutates function scope
        kind: TransactionType = categorise(t)     # scoped to for body
        seen: @Tally = get(count_by_type, kind)
        tally: Tally = 0
        if seen?
            tally = seen
        end if
        count_by_type = put(count_by_type, kind, tally + 1)
    end for

    return Summary(total = total, by_type = count_by_type)
end summarise
```

The for-body `kind` goes out of scope at `end for`. The function-scope
`total` and `count_by_type` persist until `end summarise`.


## 3. No conditional expressions

**The problem.** Most languages provide an expression form of
selection — C's `?:`, Python's `a if c else b`, Rust's
if-expression — so that a conditional value can be produced without
a statement. Two candidates were considered for Brava: an
if-expression (`if c then a else b end if`) and a prelude function
`choose(condition, when_true, when_false)`.

**Why both were set aside.** The guarded-division idiom
(`denominator = if n <> 0 then n else 1`) was the strongest argument
for an expression form, and it is exactly the case both candidates
handle badly. A `choose` function evaluates both arguments eagerly —
`choose(n <> 0, total / n, 0.0)` panics on the very division the
guard was meant to prevent. An if-expression evaluates lazily but
hides a genuine safety decision inside pretty syntax, in a language
whose discipline is that guards are visible control flow. For the
safe cases that remain, the saving over a statement is two lines.

**The chosen solution.** `if` and `case` are statements only — as are
`for`, `while`, `try`, `with`, and `select` (R-09-PREC-4). A
conditional value is produced by a plain local binding plus an `if`
statement — locals reassign freely (R-00-IMMUT-2) — which states the
default and makes the guard explicit:

```brava
denominator: Divisor = 1
if n <> 0
    denominator = n
end if
```


## 4. Operators: the complete precedence table

**The problem.** A language that does not state its precedence
explicitly forces every reader to guess. Inherited precedence from C
carries fifty years of foot-guns: `a & b == c` parses as `a & (b == c)`,
`! a == b` parses as `(!a) == b`, `a >> 1 + 2` parses as
`a >> (1 + 2)`. The defaults are wrong often enough that experienced
programmers parenthesise everything and the precedence rules become
ornamental.

**The chosen solution.** Ten tiers, tightest to loosest, with
explicit associativity and non-associativity rules (§9.1):

| Tier | Operators | Notes |
|---|---|---|
| 14 CALL | function / constructor call | |
| 13 POSTFIX | `.` `[]` `?` `'` | left |
| 12 EXP | `**` | right-associative |
| 11 UNARY | prefix `+`, `-` | |
| 10 MUL | `*` `/` | left; real `/` only — no `mod`, no `div`, no integer `/` |
|  9 ADD | `+` `-` | left |
|  8 TO | `to` | non-associative; the right operand is a unit expression (§2.14) |
|  7 CONCAT | `&` | left |
|  6 RANGE | `..` | non-associative |
|  5 COMPARE | `==` `<>` `<` `>` `<=` `>=` `in` | non-chaining |
|  4 NOT | `not` | cannot mix with binary boolean without parens |
|  3 BOOL | `and` \| `or` \| `xor` | single tier; mixing requires parens; `xor` non-short-circuit |

The table is short because two whole operator families are not in it.
Integer division and remainder are functions —
`Math.quotient` / `Math.remainder` (§17.4, Chapter 26) — and bit
operations are functions in package `Bits` (§1.5.7, §17.4a). Both
families have semantics the industry genuinely disagrees about, and
Brava's rule is that contested semantics get a name, not a symbol.

Parentheses always override.

**Rule B.1 — Left-associativity is the default.** `a + b + c` parses as
`(a + b) + c`. `a and b and c` parses as `(a and b) and c`.

**Rule B.2 — `**` is right-associative.** `2 ** 3 ** 2` is
`2 ** (3 ** 2) = 512`, matching school mathematics.

**Rule B.3 — Comparisons do not chain.** `a < b < c` is a compile error.
Write `a < b and b < c`, or `b in a..c` for range membership. Same rule
for `==`, `<>`, `<=`, `>=`, mixed forms like `a <= b < c`, and `in`,
which sits on the COMPARE tier.

**Rule B.4 — Range is non-associative.** `a..b..c` is a compile error.

**Rule B.5 — The binary booleans are one tier, and mixing them
requires parentheses.** `and`, `or`, and `xor` sit on a single tier.
`a and b or c` is a compile error; so is `a or b xor c`. Write
`(a and b) or c` or `a and (b or c)`. `not` may not meet a binary
boolean without parentheses either: `not a and b` is a compile
error — write `(not a) and b` or `not (a and b)`.

This is Brava's most visible departure from convention. Every other
mainstream language gives `and` tighter precedence than `or`. The
algebraic argument for that is correct; the human-reading argument is
the counter-weight. A reader seeing
`if user_active and is_admin or is_owner` cannot tell without
consulting the precedence table whether the author meant "an active
admin, or an owner" or "an active user who is an admin or owner". The
two meanings produce different access grants. A parenthesis mistake
fails silently. Brava's discipline — already applied to comparison
chaining — is to require parens where intuition is uncertain.
Same-operator chains remain associative:

```brava
a and b and c        # legal — same-operator chain
a or b or c          # legal

a and b or c         # compile error: mixed and/or
a or b xor c         # compile error: mixed or/xor
not a and b          # compile error: write (not a) and b
                     # or not (a and b)
(not a) and (not b)  # legal — parens settle it
```

`xor` does not short-circuit — both operands always evaluate — which
is one more reason it must never be mixed unparenthesised with the
short-circuiting `and` / `or` (§9.3).

**Where `not` sits, and why.** `not` is looser than the comparisons,
so `not a == b` parses as `not (a == b)` — the reading the author
almost always intends, and the exact reverse of C, where `!a == b`
parses as `(!a) == b` and is a classic defect. Against `and` / `or` /
`xor`, `not` refuses to pick a side: parentheses are mandatory.

**Rule B.6 — User-defined operators inherit the symbol's tier and
associativity.** A class defining `"+"` gets the ADD tier,
left-associative. A class defining `"**"` gets the EXP tier,
right-associative. Programmers cannot declare custom precedence.
Languages that allow this (Haskell, Swift) produce code whose parse
tree depends on import order.

**Rule B.7 — Parentheses always override.** `(a + b) * c` is
unambiguous at every level. Adding parens is always valid.


## 5. Which operators are user-overloadable

**Overloadable by classes** (§1.5.8):

| Operator | Governing |
|---|---|
| `+`, `-`, `*`, `/`, `**` | by convention, no gating contract |
| `==`, `<>` | `Equatable` (`<>` derived from `==`) |
| `<`, `>`, `<=`, `>=` | `Comparable` (`>`, `<=`, `>=` derived from `<`) |
| `&` | by convention (concatenation of ordered sequences) |
| `[]` | by convention (indexing) |

One restriction is absolute: `==` and `<>` may not be defined on
IEEE-float (`digits`) types, by anyone (R-01-OP_OVERLOAD-2,
§2.4.2) — bit-exact float equality is unreliable, so approximate
reals are `Comparable` but never `Equatable`.

**Fixed by the language**, each with one well-defined home:

| Category | Operators | Where defined |
|---|---|---|
| Boolean | `and`, `or`, `xor`, `not` | Boolean type only |
| Membership | `in` | ranges and collections, COMPARE tier |
| Binding | `=` | statement-level binding |
| Structural | `.`, `..`, `?`, `'`, `\|`, `@` | grammar |

**Not operators at all**, by design rather than omission:

| Operation | Home | Why |
|---|---|---|
| Integer quotient / remainder | `Math.quotient`, `Math.remainder` (§17.4) | contested semantics across languages; the name carries the Euclidean contract — Chapter 26 |
| Bit operations | `Bits.bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shift_left`, `shift_right` (§17.4a) | shift and mask semantics vary by language; functions state width, sign, and panic behaviour at a definition site (§1.5.7) |

**Why these contracts.** `Equatable` and `Comparable` exist because
equality and ordering are semantic claims a type must opt into, with
derivation rules that keep the operator family coherent (`<>` from
`==`; `>`, `<=`, `>=` from `<` — §6.4). `Comparable` deliberately
does not extend `Equatable`: approximate reals can be ordered but
not compared for equality. The arithmetic operators and `[]` take
the by-convention route — the index type varies too widely (`Integral`
ordinals for List, arbitrary `K` for Map, ranges for slicing) for a
single-signature contract to capture, and classes typically overload
`[]` with multiple signatures.


## 6. Compound assignment as shorthand

**The chosen solution** (reversing an earlier removal of compound
assignment). `+=`,
`-=`, `*=`, `**=` and `&=` are pure shorthand: `target op= e` means
exactly `target = target op (e)`, for any target a plain assignment
accepts — a variable or an element `xs[i]` (spec §1.5.3,
R-01-OP_COMPOUND-6). `/=` is not one of them; it stays the rejected
Ada inequality (R-01-NEQ-1).

**Why.** The update idiom (`count += 1`, `line &= piece`,
`totals[key] += n`) is in every language a Brava programmer comes from,
and spelling it out repeats the target — for an element or a long name,
a source of copy-paste slips (`totals[key] = totals[kye] + n`). The
earlier removal answered real problems with the *old* design, and
the shorthand definition answers each of them without taking the
operators away:

- *Four rules and a caveat* (five operators on locals only, `/=` only on
  `delta` and `digits`): one rule replaces them — the short form is its
  long form.
- *A hidden conversion* (`amount *= rate` on a `delta`): the short form
  is checked as the long form, so it is rejected exactly where
  `amount = amount * rate` is; the programmer writes
  `amount = Currency(amount * rate)`. Nothing is hidden and no special
  case exists.
- *`/=` with two meanings*: `/=` is excluded, so it keeps one meaning
  everywhere, the rejected inequality. Integer division is already a
  function (`Math.quotient`) and a `delta` quotient names its precision.

The two earlier positions are recorded in [chapter 15](15_what_was_rejected.md)
§9.29 and §9.49.


## 7. Unary operator rules

The unary set is exactly three:

- **Prefix `+` and `-`** — numeric sign, UNARY tier (tier 9), binding
  tighter than every binary arithmetic operator.
- **`not`** — Boolean negation, NOT tier (tier 4), binding looser
  than the comparisons (so `not a == b` is `not (a == b)`) and
  unmixable with `and` / `or` / `xor` without parentheses (§4,
  Rule B.5).

Bitwise complement is not a unary operator; it is `Bits.bit_not`
(§1.5.7), for the same reason the rest of the bit family are
functions.


## 8. Contracts on types: position unified

**The problem.** Contracts attach to two kinds of declaration —
groups (compiler-derived implementations) and classes
(programmer-provided implementations). Different syntaxes — a
trailing `derives` clause on groups and a leading `implements`
clause on classes — were considered.

**The chosen solution.** Contracts always appear after `is` and
before the body, as a comma-separated list of MixedCase names. The
`derives` and `implements` keywords do not exist (§1.6). The
declaration keyword itself tells the compiler what kind of
implementation to expect:

```brava
type Serial is 1..1_000_000_000

# Group with compiler-derived contracts
group Vector is Equatable, Formattable
    dx: Coordinate
    dy: Coordinate
end Vector

# Comparable on a group takes a mandatory field list;
# ordering is lexicographic in the LISTED order, not
# declaration order (§4.5)
group TransactionId is Equatable, Comparable(timestamp, serial)
    timestamp: Time
    serial: Serial
end TransactionId

# Class: comparisons derived from a programmer-provided key projection
class Account is Equatable, Comparable
private
    holder: String
    balance: Currency
public
    function order_key(item: Account) return String is ... end order_key
    ...
end Account
```

Enumerations carry no contract list: they are discrete, ordered, and
satisfy `Equatable` and `Comparable` automatically (§2.5, §9 below).

**Why.** Every "what mechanism produces the contract implementation"
question is already answered by the declaration keyword: `group` means
compiler-generated, `class` means programmer-provided. Labelling it a
second time with `derives` or `implements` adds noise without
information. The unified rule: "contracts, if any, come after `is`,
before the body, as a comma-separated Initial_capital list."


## 9. Enumerations: ordered, navigated by name

An enumeration is a discrete, **ordered** type whose values are names
(§2.5); declaration order is the order. Every enum automatically
supports:

| Capability | Form |
|---|---|
| Equality, formatting, exhaustive `case` | `==`, `<>`, f-strings, `case … when` |
| Ordering | `<`, `>`, `<=`, `>=`, `min`/`max`, `order_by` keys |
| Bounds and cardinality | `T'first`, `T'last`, `T'range`, `T'count` |
| Range iteration | `for d in Mon..Fri` |
| Navigation and conversion | package `Discrete` (§17.6): `succ`, `pred`, `ordinal`, `val`, `image`, `parse` |

Arithmetic on enums (`+`, `-`, `*`, …) is not provided. Structural
navigation uses the `Discrete` functions:

```brava
next:  Rank = succ(r)                        # requires r <> Rank'last
prev:  Rank = pred(r)                        # requires r <> Rank'first
third: Rank = val(Rank, ordinal(r) + 3)
first: Rank = Rank'first
```

**Why `succ` and `pred` rather than `+ 1`.** The named function makes
the structural operation visible and names the failure mode —
`succ(Rank'last)` panics, loudly, where arithmetic would have to
invent an answer. Arithmetic (`Nine + 1`) was the alternative
considered: it suggests `Nine` is interchangeable with the integer 9,
which it is not — enum↔ordinal conversion is deliberately confined to
`Discrete.ordinal` / `Discrete.val` (§2.10), and the type-name
conversion form does not apply to enums at all.

**Why ordering is automatic.** Declaration order always exists:
`'first`, `'last`, `succ`, `pred`, and range iteration all expose it,
for every enum. Withholding `<` while providing `succ` would protect
nothing — any ordering judgement the programmer should not make with
`<` could already be made with `ordinal`. Where declaration order is
semantically arbitrary (`Suit`, `DayOfWeek`), the discipline is the
author's: order the variants deliberately, because the order is part
of the type's interface.


## 10. What was removed

The operator- and statement-related entries from the removed-word
list. Every removed spelling is rejected at scan time with a
diagnostic naming the replacement (`E_LEX_REMOVED_KEYWORD`, §1.6) —
the strongest form of removal: a reader's old habits produce directed
errors, never silently different behaviour.

| Removed | Replacement |
|---|---|
| `div`, `mod`, `rem` | `Math.quotient`, `Math.remainder` (Chapter 26) |
| `band`, `bor`, `bxor`, `bnot`, `shl`, `shr` | package `Bits` (§1.5.7) |
| `subtype`, `range` | unified `type X is …`; `..` carries the range |
| `then`, `loop`, `do`, `begin` | the uniform header / newline / body / `end KIND` shape (§1) |
| `derives`, `implements` | contracts after `is` (§8) |
| `spawn` | package `Task` (`Task.start`, `Task.detach`) |
| `approximate` | `digits N a..b` (IEEE float) / `delta D a..b` (exact decimal) |

**Symbol removed:**

| Symbol | Replacement |
|---|---|
| `=>` | newline + indent after the `when` pattern |

**Reserved words added:** `ensure` (mandatory postconditions, §11.1.4),
`xor` (non-short-circuit boolean exclusive-or), `delta` (fixed-point
declaration head, §2.4).

**Net effect.** The surface is meaningfully smaller and more uniform
than a naive superset of Brava's inspirations would be, and every
removal is enforced by a directing diagnostic rather than by
documentation.


## 11. Total if-chains; `case` where it fits

**The problem.** A multi-way `if … elsif` chain silently falls
through when no arm matches, and a chain over an enumeration silently
reaches its `else` when a literal is added. Capping the number of arms,
the usual style-guide remedy, is arbitrary.

**The chosen solution** (spec §10.1–§10.2). `elsif` stays. A plain `if` is a
guard and needs no `else`. An `if` with `elsif` arms must be total: it
ends in `else`, or the compiler proves its conditions cover the tested
variable's declared range by interval arithmetic. A chain that tests
one discrete or union expression against constants is a compile error:
write `case`. An `else` believed unreachable says so with an explicit
`panic` or `assert`. Length limits are review-tool policy.

**Why.** `elsif` earns its place: with block closers, `else if` nests
and every arm adds an `end if`; every closer- or indentation-based
language (Ada, Modula-2, Eiffel, Ruby, Lua, Python) has the construct
for this reason, and it translates trivially to nested `if`. Length is
the wrong target: what makes a chain bad is that a better construct
exists (`case`) or that it silently falls through. `case` is safer, not
just tidier — adding a literal breaks every non-exhaustive `case` at
compile time. Brava's declared ranges make coverage of single-variable
threshold chains exactly decidable, so totality costs the programmer
nothing where it can be checked and one `else` where it cannot.
Continuous thresholds are often better as data — a table of bounds and
labels — than as code.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Compound-statement shape | Header, newline, indented body, `end KIND` | §10 |
| Declaration placement | At point of use, anywhere in a function body | §11.3 |
| Conditional expressions | None; `mutable` binding + `if` statement | §9.1 (R-09-PREC-4) |
| Operator precedence | 8-tier fixed table | §9.1 |
| Comparison chaining | Compile error | §9.1, §1.5.4 |
| Mixed `and` / `or` / `xor`, unparenthesised `not` | Compile error | §1.5.5 |
| Integer division, bit operations | Functions: `Math` (Chapter 26), `Bits` | §17.4, §17.4a |
| Operator overloading | Fixed list; `Equatable` / `Comparable` govern comparisons | §1.5.8, §6.4 |
| Compound assignment | Shorthand: `x op= e` is `x = x op (e)`; no `/=` (`E_NEQ_OPERATOR`) | §1.5.3 |
| Unary operators | prefix `+`, `-`; `not`; no `bnot` | §9.1, §1.5.7 |
| Contract position | After `is`, before body | §4.5, §7 |
| Enumerations | Ordered; navigation via `Discrete` | §2.5, §17.6 |
