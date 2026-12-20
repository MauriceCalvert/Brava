# Brava — TL;DR

A dense tour of the language for readers who know Ada, Rust or a proof
tool. Section marks (`§2`) and rule ids (`R-02-DELTA-1`) refer to the
normative specification in [docs/spec/](spec/README.md); the reasoning behind each
choice is in [docs/rationale/](rationale/README.md). The grammar is
[tree-sitter-brava/brava.ebnf](../tree-sitter-brava/brava.ebnf).

## Principles ([§0](spec/00_general.md), [rationale 01](rationale/01_philosophy.md))

1. **No undefined behaviour; logic panics are proven absent.** Every
   operation yields a value or a defined panic. A program is accepted only
   if the compiler proves that no *logic* panic (`RangeOverflow`,
   `IndexOutOfRange`, `DivisionByZero`, `EmptyCollection`, `StepZero`,
   `AssertError`) can occur: every binding to a range type, every index,
   divisor, `require`, `ensure`, `assert` and loop `invariant`. An
   unproven site is the compile error `E_UNPROVEN`, naming the check and
   the worst case found. *Resource* panics (`AllocationFailure`,
   `StackExhausted`, ...) remain as defined run-time outcomes; *fatal*
   ones (`ForeignFault`, `KillTimeout`) end the process.
2. **The analysis is fixed, not best effort.** Acceptance is defined by
   one specified analysis (path-sensitive intervals, linear facts between
   a function's integer quantities, presence of optionals, trip counts,
   invariants), so every conforming compiler accepts exactly the same
   programs. A stronger argument is written in the source: a guard, a
   `require`, an `invariant`, or the total narrowing `T'try(x)`. Proof is
   modular: a body proves its `ensure` from its `require`; a caller proves
   the callee's `require`.
3. **Purity is a place.** All contact with the outside world goes through
   `gateway` declarations. The compiler computes purity from the call
   graph: a function that reaches a gateway is impure, every other is
   pure. Declarations carry no purity annotations.
4. **Gateways are where proof stops and review begins.** Brava's
   guarantees hold under one stated premise about gateway code (below).
   Application-supplied foreign code runs in its own process and is
   reached over IPC; direct foreign calls are limited to specified host
   operating-system interfaces.
5. **Values, not shared state.** Collections are values; tasks share no
   mutable data and talk through channels; references are immutable and
   acyclic, so reference counting needs no collector.
6. **The programmer states intent, the compiler picks representation.**
   Range, precision, collection kind; never bit widths outside gateways.
7. **Wirth/Ada lineage.** English keywords, `end` closers that repeat the
   name, range types, public/internal/private package zones.

A Lean 4 reference interpreter of the core calculus, with machine-checked
theorems, is described in
[rationale 27](rationale/27_featherweight_brava.md).

## Lexical ([§1](spec/01_lexical.md))

Naming is enforced and read from the letters only (digits have no case):

- `lower_snake`: variables, functions, parameters (`half_way`, `c1`)
- `UPPER_SNAKE`: constants (`PI`, `RATE_44100`)
- `MixedCase` (capital first, at least one lowercase letter, no `_`):
  types, classes, groups, contracts, packages, gateways, variants
  (`HalfWayPoint`, `HTTPServer`, `Utf8`)
- one capital letter: a type parameter, and nothing else (`T`, `K`, `V`)

`myVector` and `Half_way_point` are errors. Underscores stand singly
between letters or digits. Two visible names of one category whose
skeletons (lowercased, `_` removed) match are an error (`DataBase` beside
`Database`). `_` discards a value.

Comments: `#` to end of line. No block comments.

Numbers: grouping is checked (decimal and octal by 3, hex and binary by
4): `1_000_000`, `3.141_592`, `0xFFFF_FFFF`, `0b1010_0101`, `0o4_755`.
Literals take their type from context.

Operators: `+ - *`; `/` on real types only (integer quotient and
remainder are `Math.quotient` / `Math.remainder`, Euclidean); `**`
(right-associative); `== <>` (`/=` is an error); `< > <= >=` (no
chaining); `not and or xor implies` (Boolean only; mixing two of the
binary ones needs parentheses); `&` (concatenation of ordered
sequences); `[]` (one element); `@` and `?` (optional references); `..`
(range); `'` (type attribute). Compound `+= -= *= **= &=` are exactly
`x = x op (e)`. Bit operations are functions in `Bits`.

No semicolons. A line ends a statement when its last token can end one
(identifier, literal, `)`, `]`, `end`, `TRUE`, `FALSE`, `NONE`), so a
continuation operator goes at the end of the line, not the start of the
next.

## Types ([§2](spec/02_types.md))

```brava
type Index    is 0..999                       # integer range
type Slot     is Index 1..999                 # subtype of Index
type Currency is delta 0.01 0.0..999_999.0    # exact decimal
type Coord    is digits 6 -1e38..1e38         # IEEE binary32
type Day      is (Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday)
type Weekday  is Monday..Friday               # subset of an enumeration
type Digit    is "0".."9"                     # subset of CodePoint
```

- **Integers are exact.** Intermediates hold the mathematical value and
  are not range-checked; only the value *bound* to a type (assignment,
  parameter, return, `T(x)`) is, and that check is proven at compile
  time. The compiler picks the width (up to 128 bits) from the declared
  ranges; a wider worst case is `E_INTEGER_CEILING`.
- **`Integral`** is the implicit supertype of all integers: legal as a
  parameter or result type, never stored. `count(xs)` returns one; bind
  it to a named range (`size: Size = count(items)`).
- **`delta` decimals** are exact (`Currency(0.10) + Currency(0.20) ==
  Currency(0.30)`). `delta` is a power of ten. A product or quotient of
  two decimals names its precision and rounding:
  `round(total / parts, to = Currency, mode = HalfEven)`.
- **`digits` floats** must declare a finite range. `==` / `<>` on them
  are errors. NaN and ±∞ are proven absent. Strict IEEE: no
  reassociation, no FMA contraction, round-to-nearest-even, one zero;
  bit-identical results on every target. `sqrt`, `exp`, `ln` and the
  trigonometric functions are correctly rounded.
- **Enumerations** are ordered by declaration for `'first`, `'last`,
  ranges and `for`; `<` only if declared `type Rank is Comparable (...)`.
  `case` over one must be exhaustive.
- **Position types** ([§2.13](spec/02_types.md)): `Position(xs)` holds
  the valid positions of a list's current value; `for i in xs'range`
  makes `xs[i]` need no proof.
- **Conversions** are explicit and exact: `T(x)` only where no precision
  is lost and the value is proven to fit; `T'try(x)` returns `@T` (`NONE`
  if it does not fit); rounding is always named
  (`round(x, mode = HalfEven)`; modes `HalfEven`, `HalfUp`, `HalfDown`,
  `Floor`, `Ceiling`, `TowardZero`, `AwayFromZero`).
- **Named numbers**: `MAX = 2_000` (an untyped constant) takes the type
  of each use and must fit it exactly.
- **Attributes**: `T'first`, `T'last`, `T'range`, `T'count`, `T'digits`,
  `T'bits`, `T'try(x)`.
- `Byte` is the ordinary range `0..255`; `Boolean` is `TRUE` / `FALSE`.
- Parameterised types are invariant: `List(Dog)` is not `List(Animal)`.
- **Units of measure** (§2.14): `unit Metre as "m"`,
  `type Altitude is delta 0.1 -500.0..20_000.0 unit Metre`; units are
  checked at compile time and cost nothing at run time; `x to Foot` is
  the only construct that changes a unit, with an exact ratio. Partly
  implemented; the status note in §2.14 lists what remains.

## Strings ([§3](spec/03_strings.md))

`String` is `List(CodePoint)`: every list rule applies, indexing is
1-based and O(1), `slice(name, 2..4)` takes a run. Literals are
`"..."` with no escape sequences: `""` embeds a quote, and other code
points are named `CodePoint` members joined with `&`
(`"a" & Tab & "b" & LineFeed`) or `CodePoint'code(0x1F600)`. Literals
must be printable and NFC. A one-glyph literal is a `String` or a
`CodePoint` by context; there are no character literals.

Format strings `f"total = {sum}"` print exactly the same text on every
platform (shortest round-trip floats, decimals at their own scale); fewer
digits is an explicit `fixed(x, places, mode)`. Multi-line `"""..."""`
strips the indent of the closing `"""`. Bytes enter through the `Utf8`
codec, which returns a `Result`.

## Groups ([§4](spec/04_groups.md))

```brava
group Date is
    year: Year
    month: Month = 1
    day: Day = 1
end Date

start: Date = Date(year = 2025)           # named members only
later: Date = Date(from start, day = 16)  # copy with changes
```

Public data, no operations. Contracts listed after `is` are generated
by the compiler: `group Vector is Equatable, Comparable(dx, dy),
Formattable` (`Comparable` orders by the listed members, in list order).
An `@T` member is omittable only if it declares `= NONE`.

## Declarations and mutation ([§0.3](spec/00_general.md), [§4](spec/04_groups.md))

Every declaration is initialised and annotated: `home: Location =
Location(...)`. Only `for` variables are inferred. A statement without
`:` assigns an existing variable. Locals reassign freely; UPPERCASE
locals are single-assignment.

Mutation is rebinding: `items = append(items, item)`. `mutable` makes a
binding lendable and guarantees in-place updates:
`fill(mutable table)` passes it in and out. A `mutable` collection cannot
be aliased (no capture, store, send or copy). Discarding a pure call's
result is an error.

## Union types ([§5](spec/05_union_types.md))

```brava
type Measure is Tally | Coordinate | Voltage    # existing types
type Command is
    (Move(dx: Coord, dy: Coord),
     Resize(width: Coord, height: Coord),
     Quit)                                       # new variants
```

Each value carries one tag. `case` must cover every member; adding a
variant breaks every incomplete `case` at compile time. Inside `when X`
the value is narrowed to `X`. `when others` is allowed only in `try`
handlers and on `code` enumerations such as `CodePoint`. A variant is
written bare only when one visible type declares it.

## Contracts ([§6](spec/06_contracts.md))

```brava
contract Equatable is
    function "=="(a: Equatable, b: Equatable) return Boolean
        require none
        ensure  none
    function "<>"(a: Equatable, b: Equatable) return Boolean
        require none
        ensure  none
    is
        return not (a == b)
    end "<>"
end Equatable
```

Compile-time only: no vtables, no contract-typed values (run-time choice
uses function values). Six standard contracts: `Iterable`, `Iterator(T)`
(`next(mutable it)` returns `@T`), `Releasable`, `Equatable`,
`Comparable`, `Formattable`. Floats are `Comparable` but not
`Equatable`; `Boolean` the reverse. `==` and `<` are always derived:
field-wise for groups, from an `equality_key` / `order_key` function for
classes. Conformance is declared where the type is defined.

## Classes and collections ([§7](spec/07_classes.md))

```brava
class Account
public
    constructor Account(name: String, initial: Currency)
        require initial >= Currency(0.0)
    is
        holder = name
        balance = initial
    end Account

    constructor Account(from old: Account, amount: Currency)
        require old.balance + amount >= Currency(0.0)
    is
        balance = old.balance + amount
    end Account

    function deposit(a: Account, amount: Currency) return Account
        require amount >= Currency(0.0)
        ensure  none
    is
        return Account(from a, amount)
    end deposit
private
    holder: String
    balance: Currency
end Account
```

Hidden fields (in the `private` zone), public functions, no
inheritance. Every instance is made by a constructor, which assigns each
field exactly once; fields are immutable afterwards, so an update builds
a new value through a *template constructor* (`from old: Account`),
which copies the fields it does not assign. Public class functions are
called unqualified and overload with the package's free functions.

Collections (`use Collections`): `List(T)` (insertion order), `Set(T)`,
`Map(K, V)`, `PriorityQueue(T)`, and `BoundedList(T, N)` and friends with
a static capacity and no allocation. Set and Map iterate in ascending key
order. Literals: `List(1, 2, 3)`, `Map("alice" = 10, "bob" = 20)`. `[]`
is one element, proven present; a run is `slice(xs, 2..6)`; an arbitrary
selection is the lazy query `xs.at(ix)`. A Map merge names its conflict
rule: `merge(a, b, resolve = f)`.

## Optional references ([§8](spec/08_references.md))

`@T` (with `use Memory`) is a value of `T` or `NONE`. `T` promotes to
`@T`; the other way needs a `?` guard, which narrows:

```brava
if order? and order.customer?
    notify(order.customer)
end if
```

`exit when not x?` narrows for the rest of the loop. Optionals do not
nest. Use `@T` for "may be absent" and `Result(T, E)` for "may fail".
References are acyclic; graphs keep entities in a Map keyed by id.

## Expressions ([§9](spec/09_expressions.md))

Precedence, tightest first: call; postfix `. [] ? '`; `**`; unary
`+ -`; `* /`; `+ -`; `to` (units); `&`; `..`; comparisons and `in`;
`not`; `and or xor implies` (one tier).

- `if` and `case` are statements only; a conditional value is a local
  assigned in an `if`.
- `all x in xs: p` and `some x in xs: p` are bounded quantifiers.
- Ranges are values: `window: Range(Index) = 10..20`; inclusive, always
  ascending; `5..1` is empty.
- **Query chains** (`use Query`) are lazy and dot-chained:
  `students.where(score >= 90).order_by(name)`, with
  `.from(s)` to name the element. A chain is collected by binding it to a
  concrete collection type. The runtime may run a pure chain in parallel;
  the result is the sequential one.

## Statements ([§10](spec/10_statements.md))

```brava
if c ... elsif c ... else ... end if
case v is when A ... when B | C ... end case
while c [invariant e] ... end while
for i in 1..n [step -1] [invariant e] ... end for
for key, value in table ... end for
exit when c
next when c
return e [, e]
yield e
yield from e
panic e
assert e [, message]
try ... when panic(e [, info: PanicInfo]) ... end try
with handle: File = open(path) ... [when panic(e) ...] end with
select when r: Reading = receive(meters) ... [when timeout(d) ...] end select
```

A negative `step` iterates downward. A `for` bounds an accumulator by its
trip count; other loops state an `invariant`. An `if` with `elsif` must
end in `else` or be proven to cover every case. No goto, no labels, no
bare `return`.

## Functions ([§11](spec/11_functions.md))

```brava
type Percent is 0..100

function add_capped(a: Percent, b: Percent) return Percent
    require none
    ensure  add_capped'result >= a
is
    if a + b > 100
        return 100
    end if
    return a + b            # proven: here 0 <= a + b <= 100
end add_capped
```

Without the `if`, `return a + b` is `E_UNPROVEN` (worst case 200).

- `require` and `ensure` sit between the signature and `is`; `f'result`
  names the result, `p'old` a `mutable` parameter's entry value. Shipped
  code writes both clauses (`none` at least).
- Several results: `return q, r`; the caller destructures
  (`q: Tally, r: Tally = divide(a, b)`).
- No default parameters (use an overload or a group with defaults).
  Named arguments follow positional ones. Overloading by parameter types.
- Nested functions see their enclosing scope read-only and may only be
  passed downward as arguments, never returned or stored.
- Function types state their effects:
  `function(Event) return Action impure panics IoFailure`; omitted means
  pure and `panics none`.
- `yield` functions produce lazy sequences; `yield from` flattens.
- Generic: a single capital introduces a type parameter
  (`function first(items: List(T)) return T`).
- `is separate` declares a body supplied by a provider chosen in the
  build manifest (production clock or a mock, for example).

## Packages ([§12](spec/12_packages.md))

```brava
package Geometry is
    use Math
public
    function area(shape: Shape) return Area
        require none
        ensure  none
    is
        ...
    end area
internal
    # visible to this package and its descendants
private
    # visible in this file only
end Geometry
```

A package is a directory (`A/B/` is `A.B`). `Core` is the only implicit
import; everything else needs `use` (`Collections`, `Memory`, `Math`,
`Io`, ...). Names resolve by one flat lookup: anything but a single
match is `E_NAME_AMBIGUOUS`. Imports are acyclic. Declaration order is
free. Packages hold no variables, in any zone: long-lived state lives in
a task. Package constants are evaluated at compile time, with the
run-time semantics.

## Concurrency ([§13](spec/13_concurrency.md))

A program with no tasks has one order of execution. Tasks and channels
are gateway-tier library packages (`Task`, `Channel`, `Concurrent`), not
syntax:

```brava
with root: TaskScope = Task.scope()
    handle: Task(Summary) = Task.start(root, summarise, readings)
    summary: Summary = Task.join(handle)
end with
```

Every task lives in a scope; releasing the scope kills and unwinds
the tasks still running. Channels are `out: Sender(T), in: Receiver(T) =
channel()` (or `channel(capacity = 16)`), carrying sendable
(immutable, non-`Releasable`) values. `select` chooses fairly among
ready channels. Kill is delivered as the catchable `TaskCancelled` at the
next safe point. Preemption points are at every call and loop back-edge;
scheduling is soft real-time.

## Program ([§14](spec/14_program.md))

```brava
use Io

function main()
    require none
    ensure  none
is
    Io.print_line("Hello, World")
end main
```

`main` returns nothing (exit 0) or an `ExitCode` (`0..255`). Arguments
come from `Args` (`arg(1)` is the first). A build manifest
(`manifest.brava`) fixes the target, panic sink and providers. The
executable holds only code reachable from `main`. The **certified
no-allocation profile** (§14.5) forbids allocation, task creation and
recursion in the steady-state loop and checks its worst-case stack.

## Panics, `Result` and resources ([§15](spec/15_panic.md))

- **Expected failure returns `Result(T, E)`; a bug is a panic.** All input
  is hostile, so a library function that input can make fail returns a
  `Result` or `@T`, never panics. Results are taken apart with `case`
  (`when Ok` / `when Err`).
- `try ... when panic(e) ... end try` catches resource panics and user
  payloads; the caught set is inferred from the call graph. Logic panics
  never reach a `try`, because they are proven absent. An unrecovered
  panic runs the registered panic sinks and exits with code 134 unless a
  sink sets another.
- **`with` and `Releasable`**: a `Releasable` value has exactly one
  owner and is released exactly once, on normal exit or panic, in reverse
  order. It must be bound by `with` (or owned by a `Releasable` class or
  collection); a plain local holding one is a compile error. An
  acquisition that can fail is taken apart by the `with` itself:

```brava
with log: File = open_log(path)
    write_line(log, "started")
when Err(failure)
    report(failure)
end with
```

## Gateways ([§16](spec/16_gateways.md), [rationale 12](rationale/12_gateways.md))

A gateway is the only place where the outside world enters the
language. Only a gateway may declare `is external`, `callback`,
`is exported`, or a non-allowlisted `is intrinsic`, and only a gateway
may `use Hardware` (machine types such as `Hardware.Uint32`,
`Hardware.Pointer`, raw memory, modular arithmetic).

```brava
gateway Port is
    type ByteSequence is List(Byte)
    type PortId is 0..65535
    type ReadLength is 0..65535

    function port_read(port: PortId, length: ReadLength) return ByteSequence
        require none
        ensure  none
    is external
end Port
```

**The trust premise.** Brava's guarantees hold relative to one premise:
gateway code and the host interfaces it calls (1) return values that
satisfy their declared types, (2) never read or write Brava memory except
through parameters and results, and (3) hand out each resource as exactly
one handle. The language checks what it can (Hardware types cannot leave
a gateway; a host binding uses only types in which every bit pattern is
legal, and foreign data reaches Brava types through a proven `T(x)` or
through `T'try(x)`); the rest is review.

- **Tiers.** A unit that declares or uses a gateway is *gateway tier*;
  every other unit is *Core tier*, and a program of Core units alone is
  deterministic. The tier is computed, never declared.
- **Function forms.** `is external` binds the Brava runtime;
  `is external "lib" "symbol"` binds a permitted host OS entry point;
  `is intrinsic "llvm.name"` an LLVM intrinsic; `is exported "symbol"`
  makes a C-callable function (Hardware types only, no Brava prologue,
  everything it reaches proven `panics none`); `callback` bridges calls
  from C: push (received like a channel), pull, or request-response
  answered with `respond(cb, value)`.
- **Foreign failure is fatal**: a fault in foreign code is `ForeignFault`
  (uncatchable, floor sink, fixed exit code). No exception unwinds across
  the boundary in either direction.
- **No in-process foreign libraries.** Application-supplied native code
  runs as a separate process behind a gateway over IPC; its replies are
  hostile input.
- **Layouts** (§16.11) map a pure type to bits as a checked bijection;
  `Layout.decode(T, bytes)` and `Layout.encode(v)` parse and emit wire
  formats in ordinary, verified code.

## Parse ([§17.22](spec/library/parse.md)): text recognition instead of regex

`use Parse`. A `Parser(T)` is built from pure functions: atoms
(`char("A")`, `text("begin")`, `member_of(Digit)`, `one_of("aeiou")`,
`char_range("a", "f")`), sequence `a & b` and `combine(a, b, f)`,
`either` / `choice`, `optional` / `zero_or_more` / `one_or_more` /
`repeat` / `between`, `except(a, b)`, anchors, named captures
`p.capture("year")`, and grammars through `rule(f)` (left recursion
allowed). Every parser has one semantics (leftmost start, longest match,
fixed disambiguation), no backtracking, and a published cost (m·(n+1)²
without rules, m·(n+1)³ with them). Search, replace, split and `parse`
work on a built parser; a parser built at run time returns a `Result`
from `build(p)`. Regex constructs map to Parse forms (§17.22.8). Examples:
[examples/parsing/](../examples/parsing/README.md),
[examples/ebnfparse/](../examples/ebnfparse/README.md) (W3C EBNF to a Parse
grammar).

`Json`, `Xml` and `Html` ([§20](spec/20_structured_text.md)) are written
over Parse, never panic on malformed input and return their errors as
values. `Json.decode_as(T, text)` maps JSON onto a bounded Brava type
strictly.

## Brava has none of these

- exceptions → panics and `Result` instead
- null → `@T` with `NONE`, read only behind a `?` guard
- undefined behaviour or silent overflow → proven ranges, defined panics
- inheritance → contracts and composition
- lambdas and anonymous functions → named nested functions, passed
  downward only
- macros and higher-kinded types
- run-time dispatch through contracts (vtables) → function values
- mutable global or package-level variables → state lives in tasks
  behind channels
- shared mutable data between tasks → channels carrying immutable values
- `async` / `await` and a `spawn` keyword → the `Task` package
- type inference for declarations → every declaration is annotated;
  only `for` variables are inferred
- implicit conversions → exact `T(x)`, `T'try(x)` and named rounding
- default parameters → overloads, or a group with member defaults
- hand-written `==` / `<` on classes → derived from fields or a key
  function
- retroactive contract conformance → declared with the type
- conditional expressions → `if` / `case` statements and a local
- integer `/` and `mod` → `Math.quotient` / `Math.remainder` (Euclidean)
- bitwise operators → `Bits.bit_and`, `bit_or`, `bit_xor`, `bit_not`,
  `shift_left`, `shift_right`
- float reassociation, FMA contraction or a fast-math mode → source order
  is evaluation order
- C-style `for`, `++` and `--` → `for i in a..b [step n]` and `+= 1`
- `goto`, labels, `break`, `continue` → `exit when`, `next when`
- bare `return` → a function without a result ends at `end`
- name shadowing → an inner name equal to an outer one is an error
- `this` / `self` → the object is an explicit first parameter
- `new` → constructors are called by the class name
- tuples and anonymous types → named groups; several results are
  destructured
- safe navigation `?.` and `value_or` → `?` guards joined with `and`
- string escapes and character literals → `""`, named `CodePoint`
  members joined with `&`
- regular expressions → the `Parse` library
- braces → `end` closers that repeat the name or keyword
- semicolons → line ends terminate statements
- block comments → `#` to end of line
- a tracing garbage collector → reference counting over acyclic values
- in-process foreign libraries → separate processes reached through a
  gateway
