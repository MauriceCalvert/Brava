# 7. Classes

*Normative specification. For design rationale, see [`rationale/05_functions.md`](../rationale/05_functions.md) and [`rationale/15_what_was_rejected.md`](../rationale/15_what_was_rejected.md).*

<!-- R-07-DEF-1, normal -->
A class is a type that bundles hidden data with public
operations. It may implement contracts and take type parameters.

<!-- R-07-DEF-2, robust, E_INHERITANCE -->
There is no class inheritance. A class declaration that names
another class as a base is rejected.

## 7.1 Structure

<!-- R-07-STRUCT-1, normal -->
A class declaration takes the form `class Name [(params)] [is
contracts]` followed by zero or more zones, terminated by `end
Name`.

```brava
class Ledger is Iterable, Formattable
public
    function count(ledger: Ledger) return Integral
        require none
        ensure  none
    function "&"(a: Ledger, b: Ledger) return Ledger
        require none
        ensure  none
    function "[]"(ledger: Ledger, i: Integral) return Entry
        require none
        ensure  none
    function iterator(ledger: Ledger) return LedgerIterator
        require none
        ensure  none
    function format(ledger: Ledger, pattern: String) return String
        require none
        ensure  none
private
    entries: List(Entry)      # illustrative
end Ledger
```

<!-- R-07-STRUCT-2, normal -->
Contracts, if any, appear after `is` as a comma-separated list
of type-category (MixedCase) names, before the body begins (`public`,
`private`, or the first field/function declaration).

<!-- R-07-STRUCT-3, robust, E_CONTRACT_MISSING -->
The compiler verifies all required contract functions are
present with correct signatures. A class may satisfy multiple
contracts.

<!-- R-07-STRUCT-4, normal -->
A class body consists of zero or more **zones**. Two zones are
recognised:

- `public` — the class's API. Visible everywhere the class is accessible.
- `private` — hidden data and helper functions. Visible only inside the
  class body itself.

<!-- R-07-STRUCT-8, robust, E_NAME_AMBIGUOUS -->
**Public functions belong to the package.** A function in a class's
`public` zone is declared in the scope of the package that encloses the
class, with the visibility of the package zone the class sits in. Public
class functions and free functions of the same name in one package form
one overload set (§11.9): two with the same name and parameter types are
`E_NAME_AMBIGUOUS` at the declarations, whichever classes declare them.
Class functions are called by name alone — `reading(probe, raw)`; there
is no `Class.function` call form (`Thermometer.reading(...)` is
rejected). Across packages R-12-COLL-1 applies (`Thermometry.reading`).
Constructors are called by the class name and belong to no overload set
by function name.

<!-- R-07-STRUCT-9, robust, E_SHADOW -->
**Private functions belong to the class.** A function in a class's
`private` zone is visible only inside that class body and never collides
with names outside it: two classes may each declare a private
`clamp(value: Celsius)`. Inside the body it overloads with the visible
package functions under §11.9; a private function with the same name and
parameter types as a visible one is `E_SHADOW` (R-11-SHADOW-1).

```brava
class Thermometer
public
    function reading(probe: Thermometer, raw: Celsius) return Celsius
        require none
        ensure  none
    ...
private
    function clamp(value: Celsius) return Celsius     # class scope only
        require none
        ensure  none
    ...
end Thermometer

class Barometer
public
    function reading(gauge: Barometer, raw: Hectopascal) return Hectopascal
        require none
        ensure  none
    ...                                               # accepted: overload
private
    function clamp(value: Celsius) return Celsius     # accepted: no clash
        require none
        ensure  none
    ...
end Barometer
```

<!-- R-07-STRUCT-5, normal -->
When both zones appear, they appear in the fixed order `public`
then `private`. Each zone is optional and may appear at most
once.

<!-- R-07-STRUCT-6, robust, E_FUNCTION_FORM -->
Out-of-order zones, repeated zones, or any other interleaving is
a compile error.

<!-- R-07-STRUCT-10, robust, E_FUNCTION_FORM -->
**Data is private.** A class's fields are declared in its `private`
zone (§7.3, data hiding). A field declared in the `public` zone, or
before any zone keyword (members there are public), is a compile error;
the public zone holds the class's functions.

<!-- R-07-STRUCT-7, robust, E_FUNCTION_FORM -->
Classes have no `internal` zone. Helpers that several types in
the same package need to share are free functions in the
surrounding package's `internal` zone (§12.2).

A class, like a group, may contain itself only through an `@` field
or a collection element type (R-04-NEST-3).

## 7.2 Contracts

<!-- R-07-CONTRACT-1, normal -->
Contracts listed after `is` are the class's promise to provide
matching implementations in its body. Unlike a group — where
contract implementations are compiler-generated from the
structure — a class provides them explicitly as functions in
its public section.

<!-- R-07-CONTRACT-3, normal -->
`Equatable` and `Comparable` are the exception: a class satisfies them
through key projections, `equality_key` and `order_key`, from which the
compiler derives `==`, `<>` and `<` (§6.4.2). A class never writes
those operators (R-06-HASH-5).

<!-- R-07-CONTRACT-2, robust, E_TYPE -->
The compiler cross-checks the two: every contract function must
be implemented, and every implementation must have the
signature the contract prescribes. An implementation is also
substitutable for the contract's declaration: it states no `require`
clause the contract does not state, and restates every `ensure`
clause the contract states, so a caller reasoning from the contract
alone is sound for every class that implements it. A violation is
`E_TYPE`.

## 7.3 Data hiding

<!-- R-07-HIDE-1, robust, E_CLASS_PRIVATE -->
The private section is invisible to users. Only the class's own
functions can access private data; access to a private field
from outside the class body is rejected.

## 7.4 Construction

<!-- R-07-CTOR-1, robust, E_FUNCTION_FORM -->
**Declaration.** A class is built only by a constructor, declared
`constructor Name(parameters)` and ended by `end Name`, where `Name`
must be the enclosing class's name. It is called by the class name:
`probe: Thermometer = Thermometer(Celsius(0.0))`. Every instance is
created by a constructor, including inside the class; a class function
that returns a modified instance calls a constructor. There is no
internal field-list form `Name(field = ...)` for classes. A function
may still return a new instance — for example inside a `Result`, which
a constructor cannot return — and builds it with a constructor, which
may be private. `constructor` is a reserved word.

<!-- R-07-CTOR-4, robust, E_FUNCTION_FORM -->
**Placement.** Constructors come first in their zone: public
constructors at the top of `public`, private constructors at the top
of `private` (before fields and functions).

<!-- R-07-CTOR-5, robust, E_FUNCTION_FORM -->
**At least one.** A class with fields and no constructor is rejected.
Collection classes and `String`, whose storage is compiler-provided,
declare none: they are built by literals (R-07-LIT-14).

<!-- R-07-CTOR-6, normal -->
**Overloading.** A class may declare several constructors,
distinguished by parameter types under §11.9. Constructors are not
part of any overload set by function name (R-07-STRUCT-8): they are
called by the class name only. Constructor parameters take no
defaults (R-11-NAMED-1).

<!-- R-07-CTOR-7, robust, E_FUNCTION_FORM -->
**Contracts.** A constructor takes `require` clauses and no `ensure`
clause; its minimum contract is `require none` (R-11-CONTRACT-1).

<!-- R-07-CTOR-2, robust, E_CLASS_PRIVATE -->
**Body.** The `is` body assigns every field exactly once, as
`field = expression`, as a statement at the top level of the body. A
field assignment inside `if`, `case`, a loop, a `try` or a nested
function is rejected; a value that depends on a condition is computed
into a local first. A field assignment anywhere outside a constructor
body is rejected with `E_CLASS_PRIVATE`.

<!-- R-07-CTOR-3, robust, E_GROUP_MISSING_FIELD -->
A constructor body that leaves a field unassigned is rejected with
`E_GROUP_MISSING_FIELD`; one that assigns a field twice is rejected
with `E_FIELD_WRITE`.

<!-- R-07-CTOR-8, robust, E_UNRESOLVED_IDENTIFIER -->
**Reading fields.** In the body a field may be read only after the
statement that assigns it. Fields are in scope in the body, so a
parameter or local named like a field is `E_SHADOW` (R-11-SHADOW-1).

<!-- R-07-CTOR-9, robust, E_FUNCTION_FORM -->
**No exits.** A constructor has no `return`. The instance comes into
existence at `end Name`, in one step; the body's only other exit is a
panic. On a panic in the body, fields already assigned are released in
reverse order of assignment (R-15-WITH-22).

<!-- R-07-CTOR-10, normal -->
**Calls.** A call `Name(...)` on a class selects a constructor by
overload resolution (R-02-CONV-9). Arguments are positional or named,
as for any call (§11.4). A call never takes type arguments: a
parameterised class's type arguments come from the annotation, which
every declaration carries (`stack: Stack(Quantity) = Stack()`;
`Stack(Quantity)()` is rejected).

<!-- R-07-CTOR-11, normal -->
**Delegation.** A constructor may build an instance with another
constructor into a local and assign fields from it. Recursion follows
§11.5.

<!-- R-07-CTOR-12, robust, E_CTE_PANIC -->
**Compile time.** A package-level constant of a class type is built by
a constructor evaluated at compile time; the constructor must be pure
(§12.9). The result is one immutable object in the program image that
every read shares (R-12-CONST-12): a class value has no identity.

```brava
class Thermometer
public
    constructor Thermometer(value: Celsius)
        require value >= MIN_CALIBRATION
        require value <= MAX_CALIBRATION
    is
        offset = value
    end Thermometer

    constructor Thermometer(from old: Thermometer, adjustment: Celsius)
        require old.offset + adjustment >= MIN_CALIBRATION
        require old.offset + adjustment <= MAX_CALIBRATION
    is
        offset = old.offset + adjustment
    end Thermometer

    function calibration(probe: Thermometer) return Celsius
        require none
        ensure  none
    is
        return probe.offset
    end calibration

    function reading(probe: Thermometer, raw: Celsius) return Celsius
        require raw >= MIN_RAW
        require raw <= MAX_RAW
        ensure  none
    is
        return raw + probe.offset
    end reading
private
    offset: Celsius
end Thermometer
```

```brava
probe: Thermometer = Thermometer(Celsius(1.25))
adjusted: Thermometer = Thermometer(from probe, Celsius(-0.5))
```

### 7.4.1 Field immutability

<!-- R-07-IMMUT-1, robust, E_FIELD_WRITE -->
A class field is immutable after construction. The compiler
rejects any assignment to a field of any binding of class type,
including the first parameter of a method (the conventional
receiver).

```brava
function deposit(a: Account, amount: Currency) return Account
    require none
    ensure  none
is
    a.balance = a.balance + amount     # compile error: field write
    return a
end deposit
```

<!-- R-07-IMMUT-2, normal -->
A method that conceptually updates a class calls a constructor —
usually a template constructor (§7.4.2) — and returns the new
instance. This gives the same expressive power as in-place mutation,
without the concurrency hazards mutation introduces ([`docs/claims.md`](../claims.md), C5).

The rule is structural: there is no annotation, no qualifier,
no escape.

<!-- R-07-IMMUT-3, normal -->
A class that needs to wrap genuinely mutable state
— a file handle, a socket, a hardware register — does so
through a `Releasable` field whose mutation is hidden inside
the gateway boundary (§16, §13.2.2).

### 7.4.2 Template constructors

<!-- R-07-TEMPLATE-1, normal -->
**Copy with changes.** A constructor whose first parameter is written
`from old: Name`, of the class's own type, is a *template
constructor*. Every field starts with the template's value; the body
assigns, at most once each, only the fields that change, and at least
one. An unassigned field name cannot be read in the body, so old
values are read as `old.field`. It is called with the same spelling as
a group copy (R-04-TEMPLATE-1): `Name(from t, ...)`, where the
remaining arguments are the constructor's parameters.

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

<!-- R-07-TEMPLATE-2, robust, E_TYPE -->
The `from` argument must be of the class's own type (`E_TYPE`). A
`from` call on a class selects a template constructor by the types of
the remaining arguments; with no template constructor matching it is
rejected. A positional first argument never means "template".

<!-- R-07-TEMPLATE-3, robust, E_RELEASABLE_MOVED -->
**No templates with resources.** A class with any `Releasable` field
may not declare a template constructor: copying would give the
unchanged resource two owners. Such classes change state inside the
gateway, not by copying.

## 7.5 No inheritance

<!-- R-07-NOINHERIT-1, normal -->
Code reuse is achieved through composition — a class contains
an instance of another class and delegates to it. Polymorphism
is achieved through contracts — unrelated types implement the
same contract.

```brava
class ColouredVector
public
    constructor ColouredVector(vector: Vector, colour: Colour)
        require none
    is
        offset = vector
        tint = colour
    end ColouredVector
    ...
private
    offset: Vector
    tint: Colour
end ColouredVector
```

## 7.6 Group vs class

<!-- R-07-COMPARE-1, normal -->
| Property       | Group                  | Class                  |
|----------------|------------------------|------------------------|
| Data           | Public                 | Hidden                 |
| Operations     | None                   | Defined in class       |
| Contracts      | Compiler-generated     | Programmer-provided    |
| Type params    | Yes                    | Yes                    |
| Validation     | None                   | Constructors (`require`) |
| Construction   | Named members only     | Constructors, positional or named arguments |
| Copy with changes | `Name(from old, member = value)` at any call site | `Name(from old, …)` through a template constructor |
| Releasable     | Cannot hold            | May hold and release   |
| Purpose        | Plain data             | Abstract data type     |

## 7.7 Parameterised types

<!-- R-07-PARAM-1, normal -->
A class may take one or more type parameters. The compiler
generates a specialised version for each combination of type
arguments used.

```brava
class List(T) is Iterable
private
    # storage is compiler-provided
public
    function "[]"(s: List(T), i: Integral) return T
        require none
        ensure  none
    function count(s: List(T)) return Integral
        require none
        ensure  none
    function append(s: List(T), e: T) return List(T)
        require none
        ensure  none
end List

class Map(K: Equatable, V) is Iterable
public
    function "[]"(c: Map(K, V), k: K) return V
        require none
        ensure  none
    function put(c: Map(K, V), k: K, v: V)
        return Map(K, V)
        require none
        ensure  none
end Map
```

```brava
positions: List(Vector)
names: List(String)
lookup: Map(String, Quantity)
```

### 7.7.1 Type constraints

<!-- R-07-PARAM-2, normal -->
Type parameters may be constrained by a contract.

<!-- R-07-PARAM-3, robust, E_CONTRACT_MISSING -->
The compiler rejects instantiation if the concrete type does
not satisfy the contract.

```brava
class SortedSet(T: Comparable) is Iterable
    ...
end SortedSet
```

```brava
SortedSet(Quantity)    # valid: Quantity satisfies Comparable
SortedSet(Vector)      # compile error: Vector does not satisfy Comparable
                        # (unless Vector's declaration lists Comparable)
```

<!-- R-07-PARAM-4, normal -->
Unconstrained parameters remain valid when no operations on
the parameter are needed. Type constraints apply identically
to classes and functions:

```brava
function sort(items: List(T: Comparable)) return List(T)
    require none
    ensure  none
```

<!-- R-07-PARAM-5, robust, E_TYPE -->
**Placeholders for a whole parameter type.** The inline form also
types a whole parameter: `x: T: Approximate` constrains the placeholder
`T` at its first occurrence and types `x`; later uses are bare `T`. The
contract is optional: writing the letter alone introduces the
placeholder (R-11-TYPEPARAM-3), and the body is checked against the
contract, not against any one type (R-11-TYPEPARAM-4). At each
call the placeholder stands for the type of the arguments it types
(placeholders are inferred from arguments only); arguments
typed by the same placeholder must have the same type (`atan2(y, x)`
with `y: Length`, `x: Pixel` is rejected). If every such argument is a
literal or a static real, nothing fixes the placeholder and the call is
rejected: write `sqrt(Length(2.0))`. The body sees only what the
contract provides (arithmetic, comparison, `'first`, `'last`, and
`'digits` or `'delta`).

```brava
side: Length = sqrt(x)               # x: Length, so T = Length
root: Length = sqrt(Length(2.0))     # the conversion fixes T
unfixed: Length = sqrt(2.0)             # compile error: nothing fixes T
```

## 7.8 Collections

<!-- R-07-COLL-1, normal -->
Collections are parameterised library classes provided by the
`Collections` package (§17.1). They are **not** part of the
implicit prelude (§12.12); a compilation unit that names `List`,
`Set`, `Map`, or `PriorityQueue` must contain `use Collections`.

- `List(T)` — integer-indexed, in insertion order
- `Set(T)` — unique values, iterated in ascending order
- `Map(K, V)` — key-value mapping, iterated in ascending key order

Insertion order is a property of `List` only.

<!-- R-07-COLL-2, normal -->
All implement `Iterable`.

<!-- R-07-COLL-3, robust, E_UNPROVEN -->
Indexing with a key that has no value would be an `IndexOutOfRange`, a
logic panic: `m[k]` requires the key to be present, proven at the site
or rejected with `E_UNPROVEN` (R-00-VERIFY-4). `get` is the form for a
key that may be absent.
The analysis knows a key present (R-00-VERIFY-7) when it is a literal (or a literal converted to the key type, `Score(2)`, or an enumeration literal)
written at the subscript and the map is known to hold it: a map holds the
keys of the `Map(...)` literal it was built from and the literal key of
each `put` or `m[k] = v` on the path, kept through a later put whose key is
a literal that differs from it and through a binding to a map whose key
type keeps its values (no float in it); a put with a key that is not a
literal, any other operation, and the join of two paths that do not both
hold it forget it. At such a key `get(m, k)` is known present.

<!-- R-07-COLL-4, normal -->
Every `Set` and `Map` iterates in ascending storage order of its
elements or keys (R-07-COLL-KEY-1; `<` where the key is `Comparable`),
and where the key type is `Comparable` supports the ordered operations
of §7.8.2 (key ranges, nearest keys), symmetrically for `Set` and `Map`.

<!-- R-07-COLL-KEY-1, robust, E_KEY_NOT_ORDERED -->
**Keys are Equatable and have a storage order.** A `Set` element type
and a `Map` key type must be `Equatable` and have a **storage order**: a
total order consistent with `==` (R-06-HASH-6), by which the collection
stores and iterates its keys. Any other type is rejected at
instantiation with `E_KEY_NOT_ORDERED`. The storage order of a type is:

- its `<` where it is `Comparable`;
- declaration order for an enumeration (R-02-ENUM-2), whether it is
  plain, `Comparable` or `Cyclic`;
- residue order from the first residue for an integer or `delta` type
  on a modular scale (§2.15.2);
- the lexicographic order of a `Set` or `Map` whose contents have one
  (R-07-COLL-ORDER-1).

In particular:

- `Boolean` is `Equatable` only, so `Set(Boolean)` and
  `Map(Boolean, V)` are illegal;
- a union key needs an explicitly defined `<` (R-05-CONTRACT-2);
- an approximate (`digits`) type is not `Equatable`
  (R-07-COLL-MAP-KEY-EQUATABLE).

The storage order shows in iteration and in no operator, so storing
headings in a `Set` grants no comparison of headings. The ordered
operations of §7.8.2 hand the order to the program and ask for a
`Comparable` key (R-07-BACKING-4).

With insertion order, equal collections would be distinguishable —
`first(s)` would differ for two equal sets — which breaks purity,
substitution, memoisation and proof. Ascending order depends only on
the contents.

<!-- R-07-COLL-ORDER-1, normal -->
**Collections of collections.** A `Set` or `Map` is `Equatable` when
its contents are (`Map` values included), and `Comparable` when its
contents are, ordered lexicographically over its ascending elements
(for a `Map`, its ascending key-value pairs). `Set(Set(T))` and
`Map(Set(T), V)` are therefore legal whenever `T` is a key type. A `Set`
or `Map` has a storage order wherever its contents have one
(R-07-COLL-KEY-1), so `Set(Set(Day))` is legal for a cyclic `Day`.

<!-- R-07-COLL-MAP-KEY-EQUATABLE, robust, E_MAP_KEY_NOT_EQUATABLE -->
`Map(K, V)` requires `K` to satisfy `Equatable`. Approximate
types do not satisfy `Equatable` (§6.4) and are rejected at
parameter binding with `E_MAP_KEY_NOT_EQUATABLE`. The check
fires at the construction-site (e.g. `Map(Real64, String)`)
before the generic contract-resolution diagnostic, giving the
user a targeted message tied to the Map-key constraint.

This rule covers the C-13-2 safety claim (approximate values
rejected as Map keys). The companion R-02-FLOAT-3 in
chapter 2 surfaces the type-system half of the same
constraint at the approximate-type definition site.

<!-- R-07-COLL-5, normal -->
**No Bag type.** Brava does not provide a multiset (Bag) type.
Frequency counting — the primary use case — is handled
directly by a `Map` to a named range:

```brava
type Frequency is 0..1_000_000

words: List(String) = ...
freq: Map(String, Frequency) = Map()
for w in words
    if contains_key(freq, w)
        freq = put(freq, w, freq[w] + 1)
    else
        freq = put(freq, w, 1)
    end if
end for
```

This gives the count directly, without a separate Bag API.

<!-- R-07-COLL-6, normal -->
**One length bound: `MAX_LENGTH`.** The length of every collection
(`List`, `Set`, `Map`, `PriorityQueue`) and of every `String` is at
most the Core named number `MAX_LENGTH = 2 ** 32`, the same on every
target. An operation that would grow a collection or string past it
raises `AllocationFailure` at the insertion site, a resource panic
(R-15-CAT-6) catchable by `try`; a target with little memory raises
`AllocationFailure` long before. Proofs may use `MAX_LENGTH` as the
bound of every `count()` and as the trip count of a loop
over a collection (R-10-INVARIANT-1), so the accept/reject result is
the same on every target (R-00-VERIFY-8).

Ordinary collection types carry no capacity: a tighter length bound is
stated only in a `require` clause (`require count(c) <= 1_000`,
R-11-REQUIRE-6). The certified no-allocation profile adds distinct
bounded collection types whose capacity is part of the type
(§14.5).

### 7.8.1 Collection literals

<!-- R-07-LIT-1, normal -->
A collection is constructed by calling the type name with its
elements in parentheses. The form is uniform across `List`,
`Set`, and `Map`; the only difference is what appears between
the parentheses.

<!-- R-07-LIT-2, normal -->
**`List` and `Set`** take a comma-separated sequence of
values:

```brava
type Small is 0..100
type Age   is 0..150

smalls: List(Small)  = List(1, 2, 3)
names: Set(String)  = Set("alice", "bob", "charlie")
empty: List(Small)  = List()                            # empty
```

<!-- R-07-LIT-3, normal -->
**`Map`** takes a comma-separated sequence of `key = value`
pairs. The `=` mirrors the named-argument syntax (§11.4) —
read `"alice" = 30` as "the value at key alice is 30".

```brava
ages: Map(String, Age) = Map(
    "alice" = 30,
    "bob"   = 20)

empty: Map(String, Age) = Map()                     # empty
```

<!-- R-07-LIT-11, robust, E_DUPLICATE_KEY -->
**Constant duplicates are compile errors.** Two elements of a `Set`
literal, or two keys of a `Map` literal, that are equal compile-time
constants are rejected with `E_DUPLICATE_KEY`: they are almost always
typos the compiler can see. A constant is a literal, a named number,
a named constant, or an attribute such as `T'first`; equality is
decided after folding.

```brava
ages: Map(String, Age) = Map("alice" = 30, "alice" = 31)   # compile error
smalls: Set(Small) = Set(1, 1)                               # compile error
```

<!-- R-07-LIT-12, normal -->
**Computed `Set` duplicates collapse.** `Set(x, y)` with `x == y` at
run time has one element — deduplication is what a set means.

<!-- R-07-LIT-13, runtime, DuplicateKey -->
**Computed `Map` duplicates panic.** A `Map` literal whose computed
keys contain two equal keys panics `DuplicateKey` (§15.6): two values
for one key is an ambiguity, not a choice, and last-one-wins would
silently discard data. `put` is unaffected: `table = put(table, key, value)` replaces
the value at an existing key by definition (R-17-MAP-2).

```brava
ages: Map(String, Age) = Map(left(first, 8) = 1, left(second, 8) = 2)
                                # panics DuplicateKey if the two keys are equal
```

<!-- R-07-LIT-10, robust, E_TYPE -->
**No anonymous tuples.** The elements of a literal must all have the
element type: `List("fred", 42)` is a compile error, since `"fred"` is
a `String` and `42` an integer. For mixed-type grouping, declare a
named group:

```brava
group Entry is
    name:  String
    score: Score
end Entry
entries: List(Entry) = List(Entry(name = "fred", score = 42))
```

<!-- R-07-LIT-7, normal -->
**Types and values by lookup.** Whether an argument of a type-name call
is a type or a value is decided by name lookup, not by spelling:
enumeration literals and variants are spelled like types, so `Map(Day,
Monday)` cannot be read by case alone. Lookup is never ambiguous here,
since duplicate names and shadowing are already errors. A `name = value`
pair (`Map(alice = 30)`) is a key-value entry whose key is the value of
`alice` (R-07-LIT-3), not a named argument.

<!-- R-07-LIT-14, normal -->
**Collections are built in.** Collection literals are a built-in form
(R-02-CONV-9); collection classes declare no constructors.

<!-- R-07-LIT-4, normal -->
**Implicit narrowing of keys.** When the key type is a subtype
(`range`, named enumeration, etc.), a literal key is narrowed
to the declared key type using the same rule that applies to a
named argument bound to a typed parameter (§11.4).

<!-- R-07-LIT-5, robust, E_RANGE -->
The literal must satisfy the key type's constraint —
out-of-range literals are a compile-time error.

```brava
type Priority is 1..5

labels: Map(Priority, String) = Map(
    1 = "critical",
    2 = "high",
    3 = "medium",
    4 = "low",
    5 = "trivial")
```

<!-- R-07-LIT-8, normal -->
For computed (non-literal) keys whose static type is wider
than the declared key type, write the constructor explicitly:

```brava
labels[Priority(read_priority())] = "critical"
```

<!-- R-07-LIT-9, normal -->
The same explicit form is always permitted on the literal
side, for callers who prefer the redundancy:

```brava
labels: Map(Priority, String) = Map(
    Priority(1) = "critical",
    Priority(2) = "high")
```

<!-- R-07-LIT-6, normal -->
The key type may be any type satisfying `Equatable` and `Comparable`
(R-07-COLL-KEY-1). Common examples:

```brava
type Day is Comparable (Mon, Tue, Wed, Thu, Fri, Sat, Sun)
type Priority is 1..5
type Port is 0..65535
type Row is 0..999
type Tally is 0..1_000_000

# Enumeration key
schedule: Map(Day, String)

# Integer range key
severity_label: Map(Priority, String)

# Built-in Byte key
byte_name: Map(Byte, String)

# String key (most common)
headers: Map(String, String)

# Group key (Equatable, and Comparable over every field)
group Cell is Equatable, Comparable(row, col)
    row: Row
    col: Row
end Cell
grid: Map(Cell, Tally)
```

### 7.8.2 Backing store and ordered operations

<!-- R-07-BACKING-1, normal -->
The backing store depends on the key type, resolved at compile
time during monomorphisation. It is an invisible implementation choice:
every backing store iterates in ascending key order, and none —
including any internal hashing — is observable. An implementation may
change or randomise its hash function without changing program
output.

<!-- R-07-BACKING-3, normal -->
**Ordered backing store:** The compiler selects the backing store by
key type:

| Key type | Backing store | Rationale |
|---|---|---|
| Small discrete (`'count` ≤ 1024): enums, `Byte`, small ranges | Dense array | O(1) lookup; O(key space) fill |
| `List(T)`, `String` (= `List(CodePoint)`) included | Patricia trie over the elements | O(key length) lookup, independent of collection size |
| General `Comparable` group or large range | B+ tree | Cache-friendly range scans via linked leaves |

The table names the store each key type selects; every store, whatever
its layout, keeps `put`, `get`, `contains_key` and `remove` at O(log n)
or better amortised and iterates in ascending key order without a sort
on every read. The compiler's realisation is one ascending run of
pairs plus a log-structured tail of sorted runs (a binary counter of
runs, merged smallest first), ordered by the key type's `<` (a word
compare, or the derived `<` of a group, class, 128-bit or nested key);
the tail merges into the run, O(n), before any reader that needs the
pairs in order.

<!-- R-07-BACKING-4, normal -->
Where the key type is `Comparable`, ordered operations are available
on a `Set` or `Map`; on a key type with a storage order and no `<` they
are rejected with `E_CONTRACT_MISSING`:

```brava
# Ordered iteration: keys visited in ascending order
for day, hours in schedule
    Io.print_line("{day}: {hours}h")
end for

# Key slice: all entries where lo <= key <= hi (two keys of K, inclusive;
# lo > hi gives an empty map)
weekday_hours: Map(Day, Hours) = slice(schedule, Monday, Friday)

# Nearest keys
next_priority: @Priority = lower_bound(queue, current)
```

<!-- R-07-BACKING-6, normal -->
`keys()` returns a `List(K)` in ascending order.

### 7.8.3 Fill

<!-- R-07-FILL-1, normal -->
`List.fill(count, value)` creates a sequence of `count`
elements all equal to `value`.

```brava
zeroes: List(Quantity) = List(Quantity).fill(1000, 0)
schedule: Map(Day, String) = Map(Day, String).fill("unset")
severity_label: Map(Priority, String) = Map(Priority, String).fill("unknown")
```

<!-- R-07-FILL-2, normal -->
`Map.fill(value)` requires the key type to be discrete with a
statically known range (an enumeration, `Byte`, or an integer
range type). Every key in the range is mapped to `value`. This
is efficient precisely because such collections use a dense
array backing store — initialising all slots is O(key space).

<!-- R-07-FILL-3, robust, E_TYPE -->
Calling `fill` on a `Map` collection with a `String` or
general `Comparable` key is a compile error: the key space is
not bounded.

### 7.8.4 Slices and selections

<!-- R-07-SLICE-1, normal -->
`[]` on a collection takes exactly one position or key (R-09-IDX-1). A
contiguous run is the eager `slice(c, range)` of a List or String, or
`slice(c, lo, hi)` (two keys, inclusive) of a Set or Map, of the same kind as `c`
(R-09-IDX-12); an arbitrary selection is the lazy query `c.at(ix)`
(R-09-IDX-13). See §9.5.1.

```brava
part: List(Item) = slice(items, 2..6)                 # eager List
vals: Iterable(Hours) = schedule.at(List(Monday, Friday))  # lazy, in index order
week: Map(Day, Hours) = slice(schedule, Monday, Friday)    # eager, by key range
```

### 7.8.5 Merge and set operations

<!-- R-07-MERGE-1, normal -->
The collection classes define merge and set operations (see
§17.1 for full signatures):

```brava
# List and Map: merge concatenates / combines
function merge(a: List(T), b: List(T)) return List(T)
    require none
    ensure  none
function merge(a: Map(K, V), b: Map(K, V),
        resolve: function(K, V, V) return V panics any) return Map(K, V)
    require none
    ensure  none

# Set: merge is union; intersect and difference are set operations
function merge(a: Set(T), b: Set(T)) return Set(T)
    require none
    ensure  none
function intersect(a: Set(T), b: Set(T)) return Set(T)
    require none
    ensure  none
function difference(a: Set(T), b: Set(T)) return Set(T)
    require none
    ensure  none
```

<!-- R-07-MERGE-2, normal -->
For `Map`, a key present in both arguments takes
`resolve(key, value_in_a, value_in_b)`: the caller states the
conflict policy, and no choice is made silently (R-17-MAP-4). All
return new collections.

<!-- R-07-MERGE-3, normal -->
For `List`, `merge(a, b)` is concatenation: a fresh List holding
every element of `a` followed by every element of `b`, order
preserved.
