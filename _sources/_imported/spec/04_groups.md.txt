# 4. Groups

*Normative specification. For design rationale, see [`rationale/08_naming_and_conventions.md`](../rationale/08_naming_and_conventions.md).*

<!-- R-04-DEF-1, normal -->
A group defines a composite type by content. It has named members
of specified types. All data is public. There are no associated
operations.

## 4.1 Definition and initialisation

<!-- R-04-DEF-2, normal -->
Members may optionally have defaults. Members without defaults
must be supplied at every construction. Members with defaults
can be overridden.

```brava
group Date is
    year: Year
    month: Month = 1
    day: Day = 1
end Date
```

```brava
new_year: Date = Date(year = 2025)                       # month=1, day=1
midsummer: Date = Date(year = 2025, month = 6, day = 15)  # all supplied
no_year: Date = Date(month = 6)                          # compile error: year
                                                   # has no default
```

<!-- R-04-DEF-3, robust, E_GROUP_MISSING_FIELD -->
A constructor that omits a member with no default is rejected.

<!-- R-04-NAMED-1, robust, E_FUNCTION_FORM -->
**Named only.** Group construction names every member it supplies:
`Vector(dx = 3.0, dy = 4.0)`. A positional argument in a group
construction is rejected, so reordering a group's members
never changes the meaning of a call site, and a group's defaults never
interact with overloading (R-11-NAMED-1).

### 4.1.1 Optional reference fields

<!-- R-04-OPT_NONE-1, robust, E_GROUP_MISSING_FIELD -->
A member of type `@T` (optional reference) has no automatic
default. Like any member it may be omitted from a constructor only
if the group declares a default for it — for an optional member,
`= NONE`. Omitting an `@T` member with no declared default is
rejected (R-04-DEF-3), so adding such a member to a group makes
every construction site that omits it fail to compile instead of
silently receiving NONE.

```brava
group BoxStyle is
    width: @Length = NONE
    height: @Length = NONE
    background: @Colour = NONE
    border: @Border = NONE
end BoxStyle

group Contact is
    name: String
    phone: @String                    # no default: must be supplied
end Contact

# All fields omitted: all take their declared default NONE
plain: BoxStyle = BoxStyle()

# Only one field supplied
red_box: BoxStyle = BoxStyle(background = RED)

# All supplied
sized: BoxStyle = BoxStyle(width = Fixed(200), height = Fill(1),
                          background = RED, border = NONE)

contact: Contact = Contact(name = "Ada")    # compile error: phone has no default
```

<!-- R-04-OPT_NONE-2, normal -->
Omission is a decision taken once, in the type. A group whose
members are all `@T` declared `= NONE` is extensible: adding a new
member declared `@T = NONE` requires no changes at any existing
construction site. This is the design principle for extensible
groups — every field is `@T = NONE` so that new fields are
backward-compatible additions by declaration, not by default.

### 4.1.2 Copy with changes

<!-- R-04-TEMPLATE-1, normal -->
`from` is the one spelling for "copy with changes":
`Group(from template, member = value, ...)`. `from` comes first and
names an existing instance; the named members override, and every
member not named is copied from the template. A positional first
argument never means "template": `Date(e, day = 16)` is rejected
(R-04-NAMED-1).

```brava
midsummer: Date = Date(year = 2025, month = 6, day = 15)
next_day: Date = Date(from midsummer, day = 16)               # 2025-06-16
next_year: Date = Date(from midsummer, year = 2026, day = 1)   # 2026-06-01
```

<!-- R-04-TEMPLATE-2, robust, E_TYPE -->
The template must be of the same group type (`E_TYPE`).

<!-- R-04-TEMPLATE-3, robust, E_FUNCTION_FORM -->
**At least one change.** A `from` construction naming no member is
rejected: values are immutable, so an unchanged copy is the template
itself.

Classes are copied with the same call spelling, through a template
constructor declared in the class (§7.4.2), so their preconditions
always run. A data-carrying variant takes the group form (R-05-INLINE-5).

## 4.2 Nesting

<!-- R-04-NEST-1, normal -->
Groups may contain other groups and classes as members.

```brava
group Vector is
    dx: Coordinate
    dy: Coordinate
end Vector

group Line is
    start: Vector
    finish: Vector
end Line
```

<!-- R-04-NEST-2, normal -->
Members are accessed by name: `path.start.dx`.

<!-- R-04-NEST-3, robust, E_SELF_CONTAINMENT -->
A group or class may contain itself — directly, or through other
groups, classes or union variants — only through an `@` field or a
collection element type (`List`, `Set`, `Map`, which may be
empty). Any other containment cycle denotes an infinite value and
is a compile error.

```brava
group Node is
    next: Node                   # compile error: unguarded self-containment
end Node

group TreeNode is
    value: NodeValue
    left:  @TreeNode            # valid: guarded by @
    right: @TreeNode
end TreeNode

group Rose is
    label: String
    children: List(Rose)         # valid: guarded by a collection
end Rose
```

## 4.3 Properties

<!-- R-04-PROP-1, normal -->
Groups are not iterable. Their members are known at compile time
and accessed by name, never by computed index.

## 4.4 Parameterised groups

<!-- R-04-PARAM-1, normal -->
A group may take type parameters. The compiler generates a
specialised version for each combination of type arguments used,
the same as for parameterised classes.

```brava
group Bounded(T) is Equatable, Formattable
    low: T
    high: T
end Bounded
```

```brava
limits: Bounded(Quantity) = Bounded(low = 1, high = 100)
bottom: Quantity = limits.low
```

<!-- R-04-PARAM-4, robust, E_INSTANTIATION_UNBOUNDED -->
**Instantiation is finite.** A parameterised group, class or function
whose instantiation requires an instantiation of itself with a type
argument that strictly contains its own type parameter is rejected:
monomorphisation (R-04-PARAM-1) needs a finite set of instances. The
requirement may run through other declarations: a group's or class's
fields, a function's signature and body, and the calls a function makes
(`Wrapper(T)` holding `@Wrapper(Wrapper(T))`; `f(x: T)` calling
`f(List(T))`; `Alpha(T)` holding `@Beta(List(T))` while `Beta(T)` holds
`@Alpha(T)`). An instantiation with the parameter itself (`@Wrapper(T)`,
`List(Wrapper(T))`, `f(x)`) or with an optional of it (`@T`, the same
type, R-08-MAP_OPT-3) is finite. A function of a class is instantiated
where it is called, not with every instance of the class.

```brava
group Wrapper(T) is
    value: T
    nested: @Wrapper(Wrapper(T)) = NONE    # E_INSTANTIATION_UNBOUNDED
end Wrapper
```

<!-- R-04-PARAM-2, normal -->
Type parameters may be constrained by a contract:

```brava
group KeyedValue(K: Equatable, V) is Equatable
    key: K
    value: V
end KeyedValue
```

<!-- R-04-PARAM-3, normal -->
Parameterised groups follow the same rules as non-parameterised
groups: all data is public, there are no operations, the
compiler generates contract implementations from the group's
structure. Members whose type is a type parameter can
participate in a derived contract only if the parameter is
constrained to satisfy the required contract.

## 4.5 Compiler-generated contracts

<!-- R-04-CONTRACT-1, normal -->
Groups can request compiler-generated implementations of
standard contracts by listing them after `is`, before the first
field declaration:

```brava
group Vector is Equatable, Comparable(dx, dy), Formattable
    dx: Coordinate
    dy: Coordinate
end Vector
```

<!-- R-04-CONTRACT-2, normal -->
Because a group has no body operations, contract implementations
are always compiler-generated from the group's structure.

<!-- R-04-CONTRACT-3, robust, E_TYPE -->
Every member must itself satisfy the listed contract.

<!-- R-04-CONTRACT-4, robust, E_FLOAT_EQUALITY -->
A group with an approximate member cannot derive `Equatable`.

<!-- R-04-CONTRACT-5, normal -->
`Equatable` compares each member for equality.

<!-- R-04-CONTRACT-10, robust, E_CONTRACT_MISSING -->
`==` and `<>` on a group are the operations of its derived
`Equatable`: a group has them exactly when it lists `Equatable` after
`is`. Groups are not among the types that satisfy `Equatable` by
definition (R-06-BUILTIN-1), so `a == b` on a group that does not
list it is rejected with `E_CONTRACT_MISSING`; declaring
`group G is Equatable` supplies the member-by-member comparison.

<!-- R-04-CONTRACT-6, normal -->
`Comparable(fields)` compares members lexicographically in the
listed order. The field list is mandatory: it names the members
that participate in comparison and fixes their comparison order.
Reordering fields in the group definition for aesthetic reasons
does not affect comparison semantics.

<!-- R-04-CONTRACT-7, robust, E_TYPE -->
Every member listed in a `Comparable(...)` clause must itself
satisfy `Comparable`. Members not listed are ignored during
comparison.

<!-- R-04-CONTRACT-8, normal -->
`Formattable` generates a string representation: `Name(field = value,
…)` with the fields in declaration order (R-17-FORMAT-5).

<!-- R-04-CONTRACT-9, normal -->
The contract list is comma-separated type-category (MixedCase) names; it
may span multiple lines using the trailing-comma continuation
rule (§0.7). An empty contract list is written by omitting the
list entirely (`group Raw is`). The first lowercase field
declaration unambiguously terminates the list.

```brava
group Student is Equatable,
                 Comparable(surname, first_name, score),
                 Formattable
    surname: String
    first_name: String
    score: Score
end Student

# Comparable comparison order: surname, then first_name, then score
# This order is determined by the Comparable field list, not by
# the declaration order of the group's members.

Student(surname = "Adams", first_name = "John", score = 80)
<  Student(surname = "Adams", first_name = "Mary", score = 60)
# "John" < "Mary" determines the result (surnames equal)

Student(surname = "Adams", first_name = "John", score = 80)
<  Student(surname = "Brown", first_name = "Alice", score = 95)
# "Adams" < "Brown" determines the result (rest ignored)
```

To compare only by surname, ignoring first name and score:

```brava
group Student is Comparable(surname)
    surname: String
    first_name: String
    score: Score
end Student
```

## 4.6 Initialisation

<!-- R-04-INIT-1, robust, E_TYPE -->
Every variable and every constant must be initialised at
declaration. The compiler rejects any declaration without
initialisation. There are no uninitialised values in brava.

```brava
ready: Quantity = 0                 # valid
pending: Quantity                      # compile error: not initialised
PI: Coordinate = 3.14159265     # valid constant
```

## 4.7 Type annotations

<!-- R-04-ANNOT-1, robust, E_UNRESOLVED_IDENTIFIER -->
Every declaration carries an explicit type annotation, without
exception. A statement without `:` is always an assignment to an
existing variable, so a misspelt name in an assignment is an
unknown-variable compile error rather than a new variable.

```brava
home: Location = Location(latitude = 51.5074, longitude = -0.1278)
cmd: Command = Move(dx = 10, dy = 20)          # union type; bare variant, R-05-BARE-1
leaf: TreeNode = TreeNode(value = 1, left = NONE, right = NONE)
result: Vector = midpoint(a, b)
answer: Quantity = 42
greeting: String = "Hello"
total: Score = students.sum(score)

totl = Total(sum = s)            # compile error: totl is not declared
home = Location(latitude = 0.0, longitude = 0.0)   # assignment to home
```

<!-- R-04-ANNOT-2, normal -->
The `for` loop variable is a separate exception: its type is
determined by the iterable and no annotation is needed or
permitted (see section 10.3). It is the only one: a `with`
binding (R-15-WITH-23) and a `select` branch binding
(R-13-SELECT-6) are declarations and are annotated.

## 4.8 Group invariants

<!-- R-04-INV-1, normal -->
A group states a condition that every value of it satisfies with one or more
`invariant <expr>` clauses after its fields. The condition is a Boolean
expression over the group's fields, written with their bare names, and may call
pure functions and predicates. Several clauses are read as their conjunction. A
field may still be named `invariant`: a line that starts `invariant :` is a
field, and a field line after a clause is rejected (`E_GROUP_INVARIANT`).

```brava
type Station is group
    latch: LatchState
    alarm: Boolean
    now: Tick
    latch_deadline: Tick
    cfg: Config
    invariant config_ok(cfg)
    invariant latch == Locked or now < latch_deadline
    invariant (not alarm) or latch == Locked
end Station
```

<!-- R-04-INV-2, normal -->
**An invariant is a predicate.** The clauses of a group `G` define the Boolean
function `invariant_of_g(f1: T1, …, fn: Tn)` of its fields in declaration order,
whose body returns the condition (R-11-REQUIRE-1: a predicate). The name is `invariant_of_` and the group's name in lowercase words
(`Station` is `invariant_of_station`, `StationState` is
`invariant_of_station_state`); a program does not declare it and may call it. The
function `group_invariant_of_g(v: G)` states the same condition of a whole value
(`return invariant_of_g(v.f1, …, v.fn)`); it is the form the clauses of
R-04-INV-3 call, and a program may call it too.

<!-- R-04-INV-3, normal -->
**An invariant holds at every function boundary.** A function that
takes a parameter `p: G` has the clause `require group_invariant_of_g(p)`,
and the clause `ensure group_invariant_of_g(p)` when `p` is `mutable`; a
function whose single result has type `G` has the clause `ensure
group_invariant_of_g(f'result)` (R-04-INV-5 states which functions have
which clauses). These clauses are added to the function's own
`require` and `ensure`, with the contract semantics of §11 throughout: the body
may rely on the invariant of each parameter (R-00-VERIFY-5), a call must prove
the invariant of each argument (R-00-VERIFY-6), the invariant of a result is
proven at every `return` (R-11-ENSURE-1) and checked at run time like any
`require` and `ensure`. A value built inside a body (a construction, a copy
`G(from g, …)`, a field assignment) may leave the invariant between boundaries,
and has to restore it before it crosses one.

```brava
function tick(st: Station) return Station
    require st.now < 990_000          # group_invariant_of_station(st) is implied
    ensure none                       # so is the invariant of tick'result
is
    return Station(from st, now = st.now + 1)
end tick
```

<!-- R-04-INV-5, normal -->
**Scope of the clauses.** The clauses of a group `G` reach every function whose
parameter or result type names `G`, wherever the function is declared:

- in the same unit as the group (its source text and, for a package, every other
  file of it, the `public`, `internal` and `private` zones included), and in
  any other package or program unit that names `G` (`use P` and `G` or `P.G`):
  `require P.group_invariant_of_g(p)` for a parameter `p: G`, with the matching
  `ensure` for a `mutable` one and for a result. The function of the other unit
  relies on the invariant of what it receives and proves it of what it
  returns, exactly as a function of the group's own package, and a caller proves
  it of each argument (R-00-VERIFY-6);
- a function that returns several values has `ensure
  group_invariant_of_g(f'result(i))` for the i-th result when that one is a `G`;
- a generator (`yield`) takes the `require` of its parameters (a generator has
  no `ensure`, R-11-ENSURE-7): the invariant of a yielded value is not assumed;
- a function without a body (`is external`, `is intrinsic`, `is separate`) takes
  the `require` of its parameters, so a call proves the invariant of each
  argument, and no `ensure`: nothing here proves the invariant of its result,
  so it is not assumed, and a caller proves it where it passes the value on
  (R-04-INV-6).

The generated predicates themselves get no clauses. A generic group is not given
an invariant (R-04-INV-4). Limits of the proof of these clauses, none of which
accepts an unproven program: a returned construction or copy is split for a
single result only, and the invariant of a destructured result of a call is
not known by the receiver; a quantifier clause is not carried across a
value passed on.

<!-- R-04-INV-4, robust, E_GROUP_INVARIANT -->
A group with type parameters that declares an `invariant` clause is rejected
with `E_GROUP_INVARIANT`.

<!-- R-04-INV-6, normal -->
**What the prover knows.** Because the invariant is a `require` of the function,
the body is analysed from the alternatives of its `or` (R-11-REQUIRE-8), and a
parameter of a group type holding other groups gives the facts of the predicate
over its nested fields (R-11-RET-8, R-11-RET-9). The invariant of a value that
the function did not receive as an argument or a result (an element of a
collection, a field of another group) is not assumed; a call that passes it must
prove it.

After `x = G(from x, f = e, ...)` of a group that binds identically (every field a scalar,
a string, a list of such, or a group of such), the facts over a field the expression takes
from `x` itself (`x.g`, written by `from x` or explicitly) still hold of the new `x.g`:
the relation `x.now < x.latch_deadline` of the invariant on entry survives
a copy that changes `alarm` alone, and the `ensure group_invariant_of_g(x)` of a `mutable`
parameter is proven at the end of the procedure from it. A fact that reads a field the
copy changes, or `x` as a whole (its invariant call atom), is dropped.

<!-- R-04-INV-7, normal -->
**A call result carries its invariant.** The clause `ensure group_invariant_of_g(f'result)`
of a function that returns `G` is known of the variable that receives the result
(`mid: G = f(x)`, `mid = f(x)`) until `mid` or a variable its condition reads is assigned. A
later call `h(mid)` whose clause `require group_invariant_of_g(p)` is the invariant of that
argument therefore proves without restating the invariant, whatever relation between
enumeration or Boolean fields it states (R-11-ENSURE-5). The same holds of any `ensure` of `f`
that is a call of a predicate over `result` and of the parameters `f` leaves unchanged. A
`return f(x)` in a function that returns `G` likewise proves its own `ensure
group_invariant_of_g(result)` from the clause of `f`. The fact is attached to a variable: a call
that is the argument of another call (`h(f(x))`) is bound to a fresh local before the
statement that evaluates it, as the first call the statement evaluates (an ensuring call
of a group result on variables and literals, or on earlier such hoists), so it behaves as
`mid: G = f(x); return h(mid)` and proves the same way. A call that assigns its own
argument (`st = f(st)`) keeps the invariant of the result.

When the function returns several results, an `ensure group_invariant_of_g(f'result(i))`
contributes its linear field relations to the variable that receives component `i`.
This applies when the component is a group copied unchanged by that binding.
The relations are discarded when the receiver or another variable they read is assigned.


```brava
function chain(st: Station) return Station require none ensure none is
    mid: Station = raise_alarm(st)   # ensure group_invariant_of_station(result) of raise_alarm
    return touch(mid)                # require group_invariant_of_station(st) of touch: proven
end chain
```
