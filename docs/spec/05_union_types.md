# 5. Union types

*Normative specification. For design rationale, see [`rationale/02_types_and_ranges.md`](../rationale/02_types_and_ranges.md).*

<!-- R-05-DEF-1, normal -->
A union type defines a type whose values are one of a set of
alternatives. It is declared in one of two forms, never mixed: a
**variant list** `(...)` declares new variants (§5.2), and `A | B`
combines types that already exist (§5.1). An enumeration is a variant
list whose variants carry no data — a *discrete union* (§2.5).
<!-- R-05-DEF-2, structural -->
A value of a union type is exactly one of the listed
types at any point. The compiler knows which one: each union value
carries exactly one tag, fixed statically at the point it enters the
union (R-05-DISJOINT-1, R-05-INJECT-1, R-05-COMPOSE-3).

## 5.1 Syntax

<!-- R-05-SYNTAX-1, robust, E_UNRESOLVED_IDENTIFIER -->
**Union of existing types.** `type X is A | B | ...` combines types
already declared: every name around `|` must be a visible type (an
unknown name is `E_UNRESOLVED_IDENTIFIER`, never a new variant), and
there are at least two (one name alone is R-05-SYNTAX-2). A member may
itself be a union (composition, R-05-COMPOSE-1).

```brava
type Tally      is 0..1_000
type Coordinate is digits 6 -1e38..1e38
type Voltage    is delta 0.001 0.0..5.0

type Measure is Tally | Coordinate | Voltage
type Shape is Circle | Square | Triangle     # Circle, Square, Triangle declared
```

<!-- R-05-SYNTAX-2, robust, E_TYPE_ALIAS -->
**One name declares nothing.** `type X is A`, naming one existing type
(bare or qualified), is rejected with `E_TYPE_ALIAS`: write `A` itself
wherever `A` is meant. A new integer type with `A`'s values is a range
subtype, `type X is A lo..hi` (R-02-SUBTYPE-1); a type with `A`'s values
and its own name is a group wrapping `A` (§4). A parameterised type,
`type Bytes is List(Byte)`, is unaffected (R-02-NO_ANON-1).

```brava
type Tally is 0..1_000
type Only  is Tally              # compile error: E_TYPE_ALIAS, use Tally
type Low   is Tally 0..100       # accepted: a range subtype of Tally
```

<!-- R-05-DISJOINT-1, robust, E_UNION_OVERLAP -->
**Members are disjoint.** No member of a union may be an ancestor or
descendant of another member in a subtype chain (§2.3.1); a violation
is rejected with `E_UNION_OVERLAP`. With `type Pair is Index |
PositiveIndex`, implicit narrower→wider assignment would let a
`PositiveIndex` value fit both members, so its tag would be
ambiguous. Sibling nominal types (`Minute`, `Second`, both `0..59`)
are distinct and permitted. No member may be `Integral`,
the ancestor of every range type (§2.2).

<!-- R-05-INJECT-1, robust, E_UNION_INJECTION -->
**Unique injection.** A value enters a union through the single member
its type is assignable to. Zero candidates, or several, is a compile
error (`E_UNION_INJECTION`). A bare literal into a union with several
integer members must therefore name its member:

```brava
type Score is 0..100
type Mixed is Tally | Score

mixed: Mixed = Tally(5)      # accepted: the member is named
mixed: Mixed = 5             # compile error: Tally or Score?
measure: Measure = 5           # accepted: Tally is Measure's only integer member
```

## 5.2 Variant lists

<!-- R-05-INLINE-1, normal -->
**Variant list.** `type X is (V1, V2(field: Type, ...), ...)` declares
a new type whose variants are all new names. A variant may carry
fields; the compiler generates a scoped group for each such variant.
The block form `type X is V1 | V2(...) end X` does not exist.

```brava
type Grid is 0..9_999

type Command is
    (Move(dx: Grid, dy: Grid),
     Resize(width: Grid, height: Grid),
     Quit)
```

<!-- R-05-INLINE-2, normal -->
Variant names are scoped to the union type.

```brava
cmd: Command = Command.Move(dx = 10, dy = 20)
cmd: Command = Command.Quit
```

<!-- R-05-INLINE-3, normal -->
Variants with no data need no parentheses.

<!-- R-05-INLINE-5, normal -->
**Copy with changes.** A data-carrying variant is constructed like a
group — named members only (R-04-NAMED-1) — and copied with the group
form (R-04-TEMPLATE-1): `Move(from move, dx = 3)`. The template must be the
same variant.

<!-- R-05-INLINE-6, robust, E_TYPE -->
**No mixing.** A declaration is one form or the other: inside `(...)`
every name is new, around `|` every name already exists. A union that
needs both declares its variant list as a type of its own first, then
combines it:

```brava
type Note is (Text(body: String), Blank)
type Drawable is Shape | Note
```

<!-- R-05-INLINE-7, normal -->
**Shared by all unions.** Every union, discrete or not, has scoped
variants following the bare-name rule (R-05-BARE-1), an exhaustive
`case` with no `when others` (R-05-DISPATCH-*), one tag per value
(R-05-DEF-2) and `'name` on a variant literal (R-02-ATTR-7). Only a
discrete union has order and the discrete attributes (R-02-ENUM-2),
and only it may carry glyphs (§2.5.1), be a `code` enumeration
(§2.5.2), exclude members (§2.5.3) and have subsets (§2.5.4); a union
of discrete unions (`Suit | Day`) is not itself discrete.

```brava
for d in Day'range                 # accepted: Day is discrete
for c in Command'range             # compile error: Command carries data
```

### 5.2.1 Bare variant names

<!-- R-05-BARE-1, normal -->
**Names by lookup.** A bare variant name is legal only where it names
exactly one type: when exactly one visible type (union or enumeration)
declares that name, or in a `when` choice of a `case` whose scrutinee
has that type (R-05-DISPATCH-3). Expected types — the declared type of
a variable, a function's return type, an argument's parameter type —
never resolve a bare name (the same rule as enumeration
literals, R-02-ENUM-6). Two unions, or a union and an enumeration, may
declare the same variant name in one scope. A bare glyph (`"A"`) is a
literal, not a name: it takes its type from context (R-02-GLYPH-4).

```brava
type Signal is (Quit, HangUp)

cmd: Command = Move(dx = 10, dy = 20)    # accepted: only Command has Move
handle(Resize(width = 80, height = 25)) # accepted: Resize is unique
cmd = Quit                             # compile error: Command.Quit or Signal.Quit
cmd = Command.Quit                     # qualified form always valid
case cmd is
    when Quit                          # accepted: the scrutinee fixes the type
        stop()
    ...
end case
```

A declaration of a union-typed variable names the union, and the
variable has the union type, never the type of the variant group:
`cmd: Command = Move(dx = 10, dy = 20)` declares a `Command`.

<!-- R-05-BARE-2, robust, E_NAME_AMBIGUOUS -->
The qualified form (`Command.Move`) is always legal. Any other bare
use of a name that two visible types declare is rejected with
`E_NAME_AMBIGUOUS`, whatever the annotation, return type or parameter
type says. Since `Core`'s `Result(T, E)` declares `Ok` and `Err`, a
user type declaring a variant `Ok` or `Err` makes those names
ambiguous outside a `case`: write `Result.Ok(value = 42)` or the
user type's qualified name.

```brava
type Result(T, E) is
    (Ok(value: T),
     Err(error: E))
```

## 5.3 Usage in functions

<!-- R-05-USAGE-1, normal -->
The compiler verifies that every operation used directly on a union
value is supported by the union. Only equality is available
directly (R-05-NARROW-1); any other operation must first narrow the
value to a specific variant with `case … when`, after which that
variant's full operator set is available.

```brava
function same(a: Mixed, b: Mixed) return Boolean
    require none
    ensure  none
is
    return a == b        # equality: available directly on the union
end same

function double(n: Mixed) return Mixed
    require none
    ensure  none
is
    case n is            # narrow before arithmetic
        when Tally
            return Tally(n + n)
        when Score
            return Score(n + n)
    end case
end double
```

### 5.3.1 Operations and type narrowing

<!-- R-05-NARROW-1, robust, E_UNION_OP_INCOMPLETE -->
The only operator valid directly on a union value is equality
(`==` / `<>`). Every other operator — ordering, arithmetic — is a
compile error on the union; narrow the value to a specific variant
with `case … when` first, where that variant's full operator set
becomes available (R-05-NARROW-2). A union value is a tagged box, so
ordering and arithmetic across heterogeneous variants have no defined
meaning; equality is the one operation with a single unambiguous
meaning (same variant tag and equal payload).

Direct equality is itself admitted only when every variant is
Equatable — an approximate-real (`digits`) variant forbids `==`
(approximate types have no canonical equality). It is the derived
equality of R-05-CONTRACT-3, so direct `==`, `Map` keys and `Set`
elements agree.

```brava
mixed: Mixed = ...
mixed == mixed      # valid: same tag and equal payload
mixed + mixed       # compile error: arithmetic on a union; narrow first
mixed < mixed       # compile error: ordering on a union; narrow first

type Measured is Tally | Coordinate    # Coordinate is approximate
measured: Measured = ...
measured == measured      # compile error: Coordinate (approximate) forbids ==
```

*Implementation status (non-normative).* The current compiler compares
members (and variant fields) that are integers, ranges, `Byte`,
`Boolean`, enumerations, exact reals, `String`, Equatable groups,
nested unions of these, and `List`s of integer-like, `String` or
Equatable-group elements, and `List`, `Set` and `Map` members whose
elements, keys and values are themselves such members, to any depth. A
union with a class member, or a `List` of other elements, is rejected
(`E_UNION_OP_INCOMPLETE`) rather than miscompiled. This is an
implementation limitation, not part of the rule.

<!-- R-05-NARROW-2, normal -->
Inside a `when` branch, the value is narrowed to the specific
type, and all of that type's operations become available:

```brava
case n is                 # n: Measure (Tally | Coordinate | Voltage)
    when Tally
        # n is narrowed to Tally here. == is valid.
        if n == 0
            handle_zero()
        end if
    when Voltage
        handle_voltage(n)
    when Coordinate
        # n is narrowed to Coordinate here. == is forbidden.
        # Use range-based comparison instead.
        if abs(n) < EPSILON
            handle_near_zero()
        end if
end case
```

<!-- R-05-NARROW-3, robust, E_UNION_OP_INCOMPLETE -->
**Narrowing belongs to the tested value.** A `when` branch narrows the value
the tag test saw, and only while that value is the binding's value. An
assignment to the scrutinee (or a write-back through a loan of it) ends the
narrowing: afterwards the binding has the union type again, and an operation of
one variant (a field projection, `==` on a member) is `E_UNION_OP_INCOMPLETE`
until a new `when` narrows it, as R-08-CHECK-7 does for presence. An
assignment keeps the narrowing only when the assigned value is a constructor of
the narrowed variant. The prover discards every fact about the old variant's
fields at the assignment.

## 5.4 Type dispatch

<!-- R-05-DISPATCH-1, normal -->
The `case` statement dispatches on type.

<!-- R-05-DISPATCH-2, robust, E_CASE_NONEXHAUSTIVE -->
Exhaustive coverage is enforced — adding a type to the union
without updating every case statement that dispatches on it is
a compile error.

```brava
case cmd is
    when Move
        handle(cmd.dx, cmd.dy)
    when Resize
        handle(cmd.width, cmd.height)
    when Quit
        shutdown()
end case
```

<!-- R-05-DISPATCH-3, normal -->
Variant names in `when` clauses are bare — the scrutinee's type fixes
the union, so a bare name resolves there even when another visible type
shares it (R-05-BARE-1):

```brava
case result is
    when Ok
        process(result.value)
    when Err
        log(result.error)
end case
```

<!-- R-05-DISPATCH-4, robust, E_CASE_OTHERS_FORBIDDEN -->
`when others` is not permitted in `case`/`when` dispatch on
union types. Every variant must be listed explicitly.

## 5.5 Distinction of `|` and `or`

<!-- R-05-PIPE_OR-1, normal -->
`|` appears in type definitions and `when` clauses — it
operates on types or discrete values. `or` appears in
expressions — it operates on Boolean values. They can never
appear in the same context.

## 5.6 Union composition

<!-- R-05-COMPOSE-1, normal -->
A union type may include another union type as a member. The
outer union does **not** flatten the inner union's variants.
Each member of the outer union is a distinct type, and dispatch
uses a two-level case when needed.

```brava
type Shape is Circle | Square
type Drawable is Shape | Text | Image
```

<!-- R-05-COMPOSE-2, normal -->
`Drawable` has three members: `Shape`, `Text`, `Image` — not
four. Dispatching on `Shape`'s variants requires a nested case:

```brava
case item is
    when Shape
        case item is
            when Circle
                draw_circle(item)
            when Square
                draw_square(item)
        end case
    when Text
        draw_text(item)
    when Image
        draw_image(item)
end case
```

This rule avoids name clashes when two inner unions define
variants with the same name, and keeps the type system simple:
a union's member list is exactly what the programmer wrote.

<!-- R-05-COMPOSE-3, robust, E_UNION_INJECTION -->
**Nested injection.** A value may enter an outer union through an
inner union when that path is unique: a `Circle` assigned to a
`Drawable` enters through `Shape`, and its tag records the path
(`Drawable.Shape`, then `Shape.Circle`), so the nested `case` above
finds it. Several possible paths — a type that is a member of the
outer union directly and through an inner union, or of two inner
unions — is a compile error (`E_UNION_INJECTION`).

```brava
circle: Circle = ...
drawable: Drawable = circle           # accepted: unique path Circle → Shape → Drawable
```

## 5.7 Union types and contracts

<!-- R-05-CONTRACT-3, normal -->
**Derived equality.** A union whose members are all `Equatable` is
itself `Equatable`, generated as for groups (R-04-CONTRACT-5): two
values are equal when they have the same member (the same tag) and
equal payloads, otherwise they are unequal. Direct `==`
(R-05-NARROW-1), `Map` keys and `Set` elements therefore agree.

<!-- R-05-CONTRACT-1, normal -->
Apart from `Equatable` (R-05-CONTRACT-3), a union type does not
automatically satisfy a contract, even if every variant satisfies it.
`Comparable` is never derived: there is no sensible default ordering
between unrelated variants.

<!-- R-05-CONTRACT-2, robust, E_CONTRACT_MISSING -->
If a union type is required to satisfy `Comparable` or another
contract, the required functions must be defined explicitly, listing
every variant pair (`when others` is forbidden in union dispatch,
R-05-DISPATCH-4):

```brava
function "<"(a: Message, b: Message) return Boolean
    require none
    ensure  none
is
    case a is
        when TextMsg
            case b is
                when TextMsg
                    return a.text < b.text
                when ImageMsg
                    return TRUE              # every text before every image
            end case
        when ImageMsg
            case b is
                when TextMsg
                    return FALSE
                when ImageMsg
                    return a.id < b.id
            end case
    end case
end "<"
```

Making the programmer write the ordering keeps its semantics
explicit.
