# 08. Naming and conventions

Brava's naming rules are part of the grammar, not style guidance. The case
of an identifier tells the compiler — and the reader — whether a name
denotes a value, a constant, or a type. Combined with mandatory type
annotations, a strict no-shadowing rule, and the unified contract-
position rule of Chapter 07, these conventions form a lightweight
structural discipline that replaces mechanisms other languages handle
with keywords, access modifiers, or inference engines.


## 1. The casing rule, in plain English

**The problem.** Most languages treat casing as style guidance. Whether
you write `maxRetries`, `MAX_RETRIES`, or `max_retries` is between you
and your linter. The compiler is indifferent. This means a reader
encountering unfamiliar code cannot tell from a name alone whether
something is a reassignable local, an immutable constant, or a type —
they must find the declaration.

**The chosen solution.** The compiler enforces a single rule that
summarises as:

> Nouns and Namespaces are MixedCase.
> verbs and values are lowercase.
> Constants are SHOUTED.

Expanded (§1.1):

| Kind | Rule | Examples |
|---|---|---|
| Type, group, class, contract | uppercase initial, a lowercase letter, no `_` | `Score`, `Temperature`, `HalfWayPoint` |
| Type parameter | a single capital letter | `T`, `K`, `V`, `E` |
| Package, gateway | the same | `Math`, `StringOps`, `Json`, `Utf8` |
| Variant (enum or union, with or without data) | the same | `Monday`, `Hearts`, `Move`, `Ok`, `LineFeed` |
| Function | no uppercase letter | `sqrt`, `distance`, `utf8_length` |
| Variable, parameter, member, loop variable, alias | no uppercase letter | `count`, `items`, `today`, `c1` |
| Constant (single-assignment, package-level or local) | no lowercase letter | `PI`, `MAX_SIZE`, `RATE_44100`, `D2` |

Classification reads letters only; digits have no case. Consecutive
capitals are allowed (`HTTPServer`). In lowercase and uppercase names
an underscore appears only singly between letters or digits. A single
capital letter names a type parameter, and nothing else; every other
name has two or more characters, except lowercase `for` variables and
function parameters. `l`, `I` and `O` are never legal.

**Semantic test** (equivalent wording):

> A name that can appear in a type position is MixedCase.
> Everything else is lowercase, except single-assignment constants
> which are UPPERCASE.

A type parameter is the one exception: a single capital letter
(`T`), which no other name may be. "Type position" includes: type
annotations (`score: Score`), type arguments (`List(Score)`,
`List(T)`), variant heads in `case … when X`, qualified
type references (`Math.Coordinate`), and constructor calls.

**Why a single rule for everything.** A single glance at any identifier
tells you its role. `THRESHOLD` in the middle of an expression is a
constant defined in the declaration section. `threshold` is a local or
parameter. `Threshold` is a type. Casing makes kind visible in plain
text — readable in a terminal, in a code review tool, in `git diff`.

The compiler can catch a common typo class. `pi` where the programmer
meant `PI`, or `count` where they meant `Count`, is rejected
immediately rather than silently binding to the wrong thing.

**Why mixed case for types.** Mixed-case type names separate types
from variables and constants at a glance, without underscores doing
double duty: in `half_way_point: HalfWayPoint = HALF_WAY_POINT` the
underscore only ever separates words of a value or constant name.
Classifying by letters alone, with digits caseless, removed an old
inconsistency where §1.1 called `D2` both a constant and, by its own
rule, a type parameter: a constant now has two or more characters, and
a single capital letter is only ever a type parameter.

**Why type parameters are single capital letters.** A generic function
rarely has more than two or three type parameters, and `T`, `K` and `V`
are understood in every language with generics. Reserving the
single-capital-letter spelling for them makes a
generic visible at every use: `first(items: List(T)) return T` is
generic by its letters, with no declaration to look up. The spelling
also gives typo safety without scope lookup. Every type name has two or
more characters, so a name such as `Ammount` or `Strng` can only be a
type, and if no such type is visible it is an undeclared-name error,
never a placeholder that silently makes the function generic. No import can change what a signature means: a package
that declares a type `Element` cannot capture a parameter, because no
parameter is spelt that way. And no declaration grammar is needed —
writing the letter introduces it, as OCaml's `'a` does. A class, group
or type still lists its letters (`class List(T)`, `Map(K, V)`), because
there the order of the arguments matters; a function's are inferred
from its arguments. The parameters are rigid: the body is checked
against the contract, so it is valid for every type the contract admits
(R-11-TYPEPARAM-4).

The alternatives were weighed (chapter 15 §9.47): word names recognised
by naming no visible type made typos silently generic and let an import
change a signature; a type-parameter list after the function name,
`function first(Element)(…)`, read as currying; a leading
`generic Element function …` added a keyword and a second style and
pushed the name right; a sigil plus a word (`!Element`, `$Element`) was
noisy, and `!` reads as "not".

**Why skeletons.** Under the earlier `Initial_capital_snake` rule two
legal type names could never differ only in case; mixed case loses
that guarantee, and package names are directories on case-insensitive
file systems. The skeleton rule (§1.1.2) restores it and extends it to
underscore confusables: a name's skeleton is its letters and digits,
lowercased, without underscores, and two different names of one
category with the same skeleton may not share a scope — `Database`
against `DataBase`, `half_way` against `halfway`. For packages the
scope is the whole build, which makes the case-only sibling check on
disk a consequence of the naming rule. Because `HalfWayPoint`,
`half_way_point` and `HALF_WAY_POINT` share one skeleton, tools can
still find a concept across categories; names of different categories
may therefore share a skeleton (`point: Point`). Bare glyph variants
(`"A"`) are literals, not identifiers, and take no part.

**Why single letters only for loops and formulas.** Single letters
carry meaning where they are conventional: loop indices and the
parameters of formulas (`atan2(y, x)`). Elsewhere a one-letter name is
a missed description. `l`, `I` and `O` read as `1`, `l` and `0`.

Operating-system reserved file names (Windows `Aux`, `Con` and so on)
were considered for the package rule and left to a toolchain
portability lint: the list varies between systems and versions, and a
tree using one fails loudly at checkout rather than building wrongly.

The earlier argument for underscores in type names — one
interpretation, against CamelCase's "parsing problems" — is kept in
chapter 15 §9.32.


## 2. Unified variant casing

**The problem.** A split where enum variants are lowercase
(`monday`, `tuesday`) and union variants are MixedCase (`Move`,
`Ok`) was considered. Structurally, a variant with no data and a variant
with data are the same thing — a named tag within a sum type. The split
has no principled basis.

**The chosen solution.** All enumeration and union variants
are MixedCase:

```brava
type Day is (Monday, Tuesday, Wednesday, Thursday,
             Friday, Saturday, Sunday)

type Suit is (Pique, Coeur, Carreau, Trefle)

type Rank is Comparable (Six, Seven, Eight, Nine, Ten,
                         Valet, Dame, Roi, As)

type Command is
    (Move(dx: PixelDelta, dy: PixelDelta),
     Resize(width: PixelCount, height: PixelCount),
     Quit)

type Result(T, E) is (Ok(value: T), Err(error: E))
```

Enumerations are `Equatable` and `Formattable` by definition. Order is
opt-in: an enumeration declared `Comparable` (`Rank` above) compares by
declaration position, and only such an enumeration may be a `Set`
element or `Map` key (spec §2.5 R-02-ENUM-5). An undeclared order would
make `Red < Green` legal for a traffic light whose colours have no
order. Navigation (successor, predecessor, ordinal, parse) lives in
package `Discrete`.

**Why.** One rule, one appearance in source. A variant name can appear
anywhere a type-position name can appear — as a case-head, as a
constructor call, as a qualifying prefix (`Day.Monday`) — and in every
such position it reads as MixedCase like other type-position
names.


## 3. Unique names within a function

**The problem.** When an inner scope declares a variable with the same
name as an outer variable, the inner declaration shadows the outer. A
persistent source of bugs: the programmer accidentally creates a new
variable when they meant to assign to the existing one, or intentionally
creates a new one without realising the outer is now invisible.

**The chosen solution.** Every name within a function refers to exactly
one declaration. A local declaration must not reuse a name visible in
any enclosing scope — function parameters, outer block locals, or the
package's declaration zone. The compiler rejects shadowed names as a
compile error (§11.3.1):

```brava
function process(record: Order) return Order
    require none
    ensure  none
is
    record: Order = ...         # compile error: record is a parameter
    ...
end process

function scan(items: List(Item)) return Tally
    require none
    ensure  none
is
    found: Tally = 0
    for item in items
        found: Tally = 0        # compile error: found in scope
        ...
    end for
    ...
end scan
```

**Why.** The cost is trivial — pick a different name. The benefit is
structural: every occurrence of a name refers to exactly one declaration
within the function. There is no "which `i`?" question. Code review,
debugging, and refactoring all become simpler because the name-to-
declaration mapping is globally unique within each function.

Combined with the casing convention (lowercase for values, uppercase for
constants, MixedCase for types) and with declarations at point of
use (Chapter 05), a reader can understand any single line in isolation:
name tells role, casing tells kind, position tells scope.


## 4. Locals declare name, type, and value

**The chosen solution.** A local declaration carries three tokens —
name, type, value — in one form: `name: Type = expression`. Visibility
comes from package zones (Chapter 09); kind (variable, constant, type)
comes from casing (§1); scope is the enclosing block.

```brava
total: Currency = 0.0
THRESHOLD: Coordinate = 10.0
ranked: List(Score) = sort(scores)
```

**Why.** Each token in the declaration carries information the reader
needs at the use site: the name to write, the type to verify against,
and the value to start from. Casing supplies the kind without an extra
keyword (`let`/`val`/`var`); zones supply the visibility at the package
level, where it matters; the block supplies the scope. The form holds
across every local declaration in the language.


## 5. Mandatory type annotations

**The problem.** Brava defines types by constrained ranges (Chapter 02).
An `Index` might range 0..10_000. A `Temperature` might range -40..150.
A `Score` might range 0..100. The literal `0` inhabits all three. Without
an annotation, the compiler cannot determine which type the programmer
intended.

**Alternatives considered.** Full type inference (works only with a
small fixed set of numeric types; fails with user-defined ranges).
Inference with disambiguation (inconsistent: some declarations have
annotations, some do not). Mandatory annotation with a constructor
exception (the pre-2026-10 rule; chapter 15 §9.2).

**The chosen solution.** Every declaration carries an explicit type
annotation, without exception (§4.7). A statement without `:` is always an
assignment to an existing variable. Only `for` loop variables, whose
type is inferred from the iterable, take no annotation (§10); `with`
and `select` bindings are declarations like any other and are
annotated (chapter 15 §9.40).

```brava
attempts: Tally = 0                           # a bare literal names no type
gap: Coordinate = distance(a, b)                # function return
home: Location = Location(lat = 51.5, lng = -0.1)
cmd: Command = Move(dx = 10, dy = 20)           # the union, not the variant group
quotient: Tally, remainder: Tally = divide(17, 5)
with log: File = open("app.log")                # with bindings too
    ...
end with
```

**Why.** Mandatory annotations solve two problems at once. First, they
resolve the ambiguity created by user-defined range types — the
compiler never guesses which type. Second, they make the declaration
syntactically unambiguous: the colon distinguishes a declaration
(`attempts: Tally = 0`) from an assignment (`attempts = 0`). A bare
`attempts = 0` is illegal as a declaration because the literal names no
type, and illegal as an assignment if `attempts` has not been declared.

The constructor exception broke that second property. With locals
reassigning by `=`, `home = Location(...)` declared or assigned
depending on whether `home` already existed, so a typo such as
`totl = Total(sum = s)` silently created a new variable and left
`total` unchanged; unannotated destructuring had the same hazard.
`cmd = Command.Move(...)` could type `cmd` as the union or as the
generated variant group. The cost of the rule is repeating long type
names; the gain is one rule with no exception.

The cost is a few extra characters per declaration. The benefit is that
every declaration is self-documenting: you read `total: Currency = 0.0`
and know the name, the type, and the initial value without looking at
any other line.


## 6. The `type` keyword is retained

The introducer keyword `type` is kept for range, enumeration, and
union declarations. Grammatically it could be dropped — `Name is …` is
already unambiguous at top level — but the symmetry with `group`,
`class`, `contract`, `package`, `gateway`, `function` is worth one
word: every top-level abstraction begins with an introducer keyword
that names its kind.

The same principle that keeps `function` (Chapter 05 §11) keeps `type`.
Introducer keywords answer "what kind of thing is this?" at column 1;
separator keywords don't answer that question and are candidates for
removal. Both categories were audited; `type` stayed.


## 7. Comparable requires an explicit field list

**The problem.** The original design of `derives Comparable` compared
fields in declaration order. Reordering a group's fields for readability
— moving `score` before `surname`, say — silently changed the comparison
semantics of every sort, search, and ordered-collection use in the
application. The compiler could not detect this because both versions
compiled.

**The chosen solution.** `Comparable` requires an explicit field list:

```brava
group Student is Equatable, Comparable(surname, first_name, score), Formattable
    surname: String
    first_name: String
    score: Score
end Student

# Compare only by surname, ignoring first name and score:
group SearchKey is Equatable, Comparable(surname)
    surname: String
    first_name: String
    score: Score
end SearchKey
```

The listed fields determine comparison order. Reordering declarations
has no effect on comparison. Unlisted members are excluded. Every
listed member must itself be `Comparable`.

**Why.** A principle: naming and structure should not have hidden
semantic consequences. If two programs differ only in the order of
field declarations and one sorts differently from the other, the
language has a design flaw. The explicit field list makes comparison
order a deliberate, visible decision, and it documents intent for
readers.


## 8. Named-argument construction

Brava's default construction syntax is named arguments:

```brava
alice: Customer = Customer(
    id = CustomerId(1001),
    name = "Alice Bernard",
    joined = time(2024, 3, 15),
    tier = Standard,
    address = Address(
        first_line = "rue du Rhône 12",
        postcode = "1204",
        city = "Genève",
        country = Ch))
```

Three benefits:

1. **Refactor safety.** Reordering fields does not silently reshuffle
   call-site semantics.
2. **Self-documenting call sites.** A reader sees what each argument
   means without consulting the declaration.
3. **Uniform rule.** Constructor calls and function calls share the
   named-argument convention.

There is no positional opt-out: group construction is named-argument
everywhere (R-04-NAMED-1). Copy with changes is written with a word, not
a position (§4.1.2): `Date(from event_date, day = 16)` copies `event_date` and overrides
the named members, expressing functional update without restating every
field.


## 9. Summary

The conventions interlock. The casing rule (§1) tells you what a name
*is*. No-shadowing (§3) guarantees that each name refers to exactly one
thing. Mandatory type annotations (§5) make every declaration
self-contained. Explicit `Comparable` field lists (§7) ensure that
structural conventions do not have hidden semantic consequences. Named
arguments (§8) — with the template form as the one positional element —
make construction sites self-documenting.

Together, a reader can understand any single line of Brava without
context from elsewhere in the file. That is the design goal, and every
decision in this chapter serves it.
