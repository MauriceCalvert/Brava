# 6. Contracts

*Normative specification. For design rationale, see [`rationale/06_collections_and_iteration.md`](../rationale/06_collections_and_iteration.md) and [`rationale/08_naming_and_conventions.md`](../rationale/08_naming_and_conventions.md).*

<!-- R-06-DEF-1, normal -->
A contract defines a set of function signatures that a type must
provide. It has no data. Contracts are purely a compile-time
mechanism. At runtime there is no vtable, no interface pointer,
no dispatch overhead. The compiler knows the concrete type and
calls its functions directly.

Contracts are purely compile-time: there is no vtable and no
contract-typed run-time value. Code that must call different functions
chosen at run time — a stack of panic sinks, say — holds top-level
function values (§11.7, R-11-FNARG-2), which are ordinary typed values
and need no dispatch through a contract.

## 6.1 Syntax

<!-- R-06-SYNTAX-1, normal -->
A contract is declared with `contract Name is` ... `end Name`,
listing function signatures only.

```brava
contract Releasable is
    function release(r: Releasable)
        require none
        ensure  none
end Releasable

contract Equatable is
    function "=="(a: Equatable, b: Equatable) return Boolean
        require none
        ensure  none
end Equatable
```

## 6.2 Default implementations

<!-- R-06-DEFAULT-1, normal -->
A contract may provide default function implementations. A class
implementing the contract must provide functions without
defaults, and may override functions that have defaults.

<!-- R-06-DEFAULT-2, robust, E_TYPE -->
Default implementations may only call other functions in the
same contract.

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

contract Comparable is
    function "<"(a: Comparable, b: Comparable) return Boolean
        require none
        ensure  none
    function ">"(a: Comparable, b: Comparable) return Boolean
        require none
        ensure  none
    is
        return b < a
    end ">"
    function "<="(a: Comparable, b: Comparable) return Boolean
        require none
        ensure  none
    is
        return not (b < a)
    end "<="
    function ">="(a: Comparable, b: Comparable) return Boolean
        require none
        ensure  none
    is
        return not (a < b)
    end ">="
end Comparable
```

These bodies describe the operations every `Equatable` and
`Comparable` type has. For a programmer type the compiler supplies
`==` and `<` — from the field list of a group, or from the
`equality_key` / `order_key` projection of a class (§6.4.2); a class
never writes them.

## 6.3 Composition

<!-- R-06-COMPOSE-1, normal -->
A contract may be defined as the combination of other contracts.
A class implementing the combined contract automatically
satisfies each constituent.

```brava
contract ReadWriter is Reader, Writer
end ReadWriter
```

<!-- R-06-COMPOSE-2, robust, E_NAME_AMBIGUOUS -->
Function name collisions between constituent contracts are a
compile error unless the combined contract provides its own
implementation of the colliding function. The resolution is
explicit at the point of composition:

```brava
contract Resettable is
    function reset(r: Resettable)
        require none
        ensure  none
end Resettable

contract Serializable is
    function reset(s: Serializable)
        require none
        ensure  none
end Serializable

# Collision on 'reset': resolved by providing an implementation.
contract Combined is Resettable, Serializable
    function reset(c: Combined)
        require none
        ensure  none
    is
        Resettable.reset(c)
    end reset
end Combined
```

<!-- R-06-COMPOSE-3, normal -->
The programmer chooses which constituent's function to delegate
to, or provides a new implementation. Qualified calls
(`Resettable.reset(c)`) disambiguate which constituent's
function is intended.

<!-- R-06-COMPOSE-4, normal -->
A combined contract may also declare additional functions of
its own:

```brava
contract BufferedReadWriter is Reader, Writer
    function flush(b: BufferedReadWriter)
        require none
        ensure  none
end BufferedReadWriter
```

### 6.3.1 Diamond ambiguity with independent contracts

<!-- R-06-DIAMOND-1, robust, E_NAME_AMBIGUOUS -->
The same rule applies when a class independently satisfies two
contracts that both provide a default for the same function
signature. If two independently implemented contracts both
provide a default for the same function signature and the class
does not override it, the compiler reports an ambiguity error.
The class must provide its own implementation to resolve the
conflict.

```brava
contract JsonSerializable is
    function serialise(x: JsonSerializable) return String
        require none
        ensure  none
    is
        return "{}"
    end serialise
end JsonSerializable

contract XmlSerializable is
    function serialise(x: XmlSerializable) return String
        require none
        ensure  none
    is
        return "<xml/>"
    end serialise
end XmlSerializable

class User is JsonSerializable, XmlSerializable
    ...
    # compile error: ambiguous default for 'serialise'
    # the class must provide its own implementation
end User
```

## 6.4 Standard contracts

### 6.4.1 Iterable(T) and Iterator(T)

<!-- R-06-ITER-1, normal -->
Two contracts govern sequential traversal. `Iterable(T)`
represents a type that can be iterated. `Iterator(T)` is an
ordinary value that holds a position in a sequence. Advancing it
is a `mutable` loan (R-00-MUTABLE-5): `next` returns the next
element, or `NONE` when the sequence is exhausted, and under
copy-in/copy-out leaves the caller holding the advanced
iterator. It is implemented in place.

```brava
contract Iterable(T) is
    function iterator(c: Iterable(T)) return Iterator(T)
        require none
        ensure  none
end Iterable

contract Iterator(T) is
    # Returns the next element while elements remain, NONE when the
    # sequence is exhausted, and advances i. Once NONE has been
    # returned, further calls on that iterator return NONE. To
    # re-traverse from the start, ask the source for a new iterator.
    function next(mutable i: Iterator(T)) return @T
        require none
        ensure  none
end Iterator
```

<!-- R-06-ITER-5, normal -->
Copying an iterator copies its position: two copies advance
independently. Only a `mutable` binding can be lent to `next`
(R-00-MUTABLE-15), so a plain iterator value is first copied or
moved into one (`mutable it: Iterator(T) = saved`); a `mutable`
iterator binding itself is never copied (R-00-MUTABLE-4) — an
assignment from it is a move. A type implementing `Iterator(T)` is a
class, so an `Iterator(T)` binding follows the collection-and-class
rules of §0.3.1 whatever the implementing type, never the value-type
ones (R-00-MUTABLE-13).

<!-- R-06-ITER-2, normal -->
`Iterable(T).iterator()` returns a freshly-allocated `Iterator(T)`
positioned at the start of the sequence on every call. Multiple
calls on the same source are legal and produce independent
iterators: an `Iterable(T)` may be traversed any number of times.

<!-- R-06-ITER-3, normal -->
For lazy sources (yield-function results, query pipelines,
Iterable-index slices) each `.iterator()` call re-runs the
underlying computation from the start. Pure yield-functions and
pipelines are idempotent under re-iteration: the elements
observed are determined by the source's value at the call,
unaffected by the previous traversal. The runtime cost of
recomputation is the caller's responsibility. To amortise repeated
traversal, materialise with `to_list()` (§9.5.4) and iterate the
resulting `List`.

<!-- R-06-ITER-4, normal -->
Once an `Iterator(T)` returns `NONE` from `next`, all subsequent
`next` calls on that same iterator idempotently return `NONE`.
This is a property of the iterator value, not hidden state and
not a property of the source: a fresh iterator obtained from the
same source by a new `iterator()` call starts from the
beginning.

```brava
errors: Iterable(Error) = stream_errors()   # yield-function result
for e in errors                  # first iteration, runs the yield
    handle(e)
end for
for e in errors                  # second iteration, runs the yield again
    notify(e)                    # fresh sequence, same elements
end for

# Nested iteration is unrestricted:
for outer in errors
    for inner in errors          # inner re-runs the yield from scratch
        cross_check(outer, inner)
    end for
end for
```

<!-- R-06-ITER-EFFECT-1, robust, E_TYPE -->
**Effects travel with the iterable.** A value of type `Iterable(T)` (and an
`Iterator(T)`) carries the purity and panic set of the computation its
advancing operation runs, as a function type does (R-11-FNTYPE-1/2): a pipeline,
yield stream or class-based source states them where the value is created, and
a parameter or result of type `Iterable(T)` states them the same way (`Iterable(Byte)
impure panics IoFailure`; omitted is pure, `panics none`). The value is checked
against the type where it is created; a `for` loop, a terminal operation or any
other advance of the value is a call with those effects, so a consumer is pure
only if the iterable it is given is pure. Capturing a top-level function in a
lazy pipeline gives the pipeline that function's effects.

The effects follow the type like a function type's (R-11-FNTYPE-2). An
`Iterable(T)` or `Iterator(T)` states them after the closing parenthesis, on
the same line, `impure` first and a `panics` clause second (`panics none`,
`panics any`, or a `|` list of catchable panic types); no other generic type
takes them (`E_TYPE`). A value fits a slot when its effects fit the slot's
(pure fits `impure`, a smaller panic set a larger, every set `panics any`);
an object of a class implementing `Iterable` has the effects of its
`iterator` function and of the `next` function of the iterator class that
returns, read where it is created. A `for` loop, `yield from` and a call of
a Core operation that consumes an iterable (`to_list`, `count`, `next`, ...)
given a value of an effect-carrying type advance it, so the consuming
function is impure when the type says `impure`, and its panic set (the
enclosing `try`'s union included) gains the types the type lists. A call of
a function of the same unit does not advance at the call: the value is
checked against the parameter's type, and the callee's own body is
analysed. An interface unit records the effects with the type, so a
consumer compiled from a `.bravai` reads them.

### 6.4.2 Equality and ordering by key

<!-- R-06-HASH-1, normal -->
`==`, `<>` and `<` on a programmer type are always **derived** by the
compiler, never written by hand: field-wise for a group (§4.5), from a
key projection for a class (R-06-HASH-3/4). Equality is therefore
always an equivalence and ordering a consistent total order, by
construction. Whether a `Set` or `Map` hashes internally is an
invisible implementation choice (R-07-BACKING-2): no hash is ever
observable, and the programmer never writes a hash function or hash
fields.

<!-- R-06-HASH-8, robust, E_KEY_IMPURE -->
**A key projection is pure and a function of its receiver.** An
`equality_key` or `order_key` is a pure function with `panics none`, and it
reaches no gateway and no task-current state (§13.2.5); its result is determined
by its argument alone. Derived `==` and `<` evaluate it once for each operand,
and because the same value gives the same key, `x == x` is always `TRUE` and
ordering stays a total order. A projection that is impure, can panic, or reads
state other than its argument is `E_KEY_IMPURE`.

<!-- R-06-HASH-2, normal -->
**Groups.** Groups list `Equatable` (and `Comparable(field list)`)
after `is` (§4.5) to get compiler-generated `==` (every field) and `<`
(lexicographic over the listed fields).

<!-- R-06-HASH-3, normal -->
**Class equality key.** When equality is not field-by-field
comparison, the type is a class. A class satisfying `Equatable`
provides an *equality key*:

```brava
function equality_key(item: Class) return K  # Class is the class; K satisfies Equatable
    require none
    ensure  none
```

and the compiler derives `a == b` as
`equality_key(a) == equality_key(b)` (and `<>` from it). A class that
lists `Equatable` without an `equality_key` is rejected with
`E_CONTRACT_MISSING`.

<!-- R-06-HASH-4, normal -->
**Class order key.** A class satisfying `Comparable` provides an
*order key*:

```brava
function order_key(item: Class) return K     # Class is the class; K satisfies Comparable
    require none
    ensure  none
```

and the compiler derives `<` as `order_key(a) < order_key(b)`, and `>`,
`<=`, `>=` from `<` (R-00-SEM_ORDER-2). A class that is both
`Equatable` and `Comparable` and gives only `order_key` gets its
equality from the same key.

<!-- R-06-HASH-5, robust, E_HANDWRITTEN_OPERATOR -->
**Comparison on groups and classes is derived.** A group gets `==`
from `Equatable` and `<` from `Comparable(field list)` (R-06-HASH-2); a
class gets them from `equality_key` / `order_key` (R-06-HASH-3/4). A
function named `"=="`, `"<>"`, `"<"`, `">"`, `"<="` or `">="` whose
parameter is a group or a class — declared inside the class or at
package level — and a `hash_fields` function on a class are rejected
with `E_HANDWRITTEN_OPERATOR`, whose message points to the derivation
that supplies the operator. An ordering other than the declared field
order is a `Comparable(field list)` naming the fields in the wanted
order, or a class with an `order_key`. (Union types are covered by
§5.7.) The built-in collection classes `List`, `Set` and `Map` are no
exception: no Brava body is written for their `==`, `<>` or `<`; the
compiler provides them and the library chapter states what they mean
(R-17-LIST-5, R-17-LIST-9, R-17-SET-5, R-17-MAP-6).

<!-- R-06-HASH-6, robust, E_KEY_INCONSISTENT -->
**Consistency for keys.** A type used as a `Set` element or `Map` key
must have an ordering that is total and consistent with its equality:
`a == b` exactly when neither `a < b` nor `b < a` (§7.8). Two
derivations break this and are rejected as keys with
`E_KEY_INCONSISTENT`: a group whose `Comparable(field list)` omits a
field that `==` compares, and a class whose `equality_key` and
`order_key` are different projections. Built-in types and classes with a
single key projection are consistent by construction; a group is when its field
list is complete **and** the type of every listed field is itself a
consistent key, checked recursively through fields, collection elements and
key-projection results (a wrapper `OuterKey` with `Comparable(inner)` over an
`InnerKey` whose `Comparable(row)` omits `col` is `E_KEY_INCONSISTENT`).

A class key must also keep its observable state: the key projection
(`equality_key` or `order_key`) must expose, unchanged, every field that
another function of the class reads, as the field itself or as the
operand of a group or type-conversion construction (`return
ColourBucket(red = ChannelBucket(c.red), ...)`); a projection that
quantises or combines such a field (`Math.quotient(c.red, 16)`,
`c.a + c.b`, a deeper member) lets two equal values differ in what a
program reads, and the class is `E_KEY_INCONSISTENT` as a key. The check is bounded: a projection whose body is not a single
`return` of an expression, or that passes its parameter whole to a call,
is not analysed and is accepted; a field no function reads is not
observable and may be dropped.

<!-- R-06-HASH-7, normal -->
**Similarity is not equality.** A non-transitive relation such as
perceptual closeness is an ordinary function (`similar(a, b)`), never
`==`. A key may quantise, meaning "same bucket":

```brava
type ChannelBucket is 0..15

group ColourBucket is Equatable, Comparable(red, green, blue)
    red:   ChannelBucket
    green: ChannelBucket
    blue:  ChannelBucket
end ColourBucket

class Colour is Equatable, Comparable
private
    red:   Byte
    green: Byte
    blue:  Byte
public
    # Two colours are equal when they fall in the same 16-wide bucket
    # on every channel; ordering uses the same key.
    function order_key(c: Colour) return ColourBucket
        require none
        ensure  none
    is
        return ColourBucket(red   = ChannelBucket(Math.quotient(c.red, 16)),
                             green = ChannelBucket(Math.quotient(c.green, 16)),
                             blue  = ChannelBucket(Math.quotient(c.blue, 16)))
    end order_key

    # Perceptual closeness: an ordinary, non-transitive function.
    function similar(a: Colour, b: Colour) return Boolean
        require none
        ensure  none
    is
        return colour_distance(a, b) < 10.0
    end similar
end Colour

palette: Set(ColourBucket) = Set()    # dedupes by bucket
```

Red 15 and red 17 are in buckets 0 and 1, so they are unequal, and they
may still be `similar`. Equal colours may differ in `red` within a bucket, so
`Colour` is no `Set` element or `Map` key: a key whose equality key drops
state a program can observe is `E_KEY_INCONSISTENT`, and `palette` below holds
the `ColourBucket`, not the `Colour`. Equality and the ordering a `Set` uses agree by
construction.

**No Hashable contract.** Hashing is not part of the language
(R-06-HASH-1), so no contract is needed for it.

### 6.4.3 Other standard contracts

<!-- R-06-STD-1, normal -->
The standard contracts and their roles:

- `Releasable` — resource cleanup, required by `with`
- `Equatable` — equality (`==`, `<>`). Required by Set elements and Map
  keys. Derived — field-wise for groups, from `equality_key` for
  classes (§6.4.2); `<>` from `==`.
- `Comparable` — ordering (`<`). Derives `>`, `<=`, `>=` from `<`;
  derived from the field list for groups, from `order_key` for
  classes. Required by Set elements and Map keys (§7.8).
- `Formattable` — string formatting, required by `f"..."`

<!-- R-06-STD-3, robust, E_TYPE -->
**Numeric contracts.** Three built-in contracts are satisfied by
definition and never declared: `Numeric` by every integer range type,
`digits` type and `delta` type (arithmetic and comparison; no promise
of `/`); `Approximate` by every `digits` type; `Exact` by every `delta`
type; `Discrete` by every integer range type, enumeration, `Boolean` and
glyph type. A type has one kind, so no type satisfies two of `Approximate`,
`Exact` and `Discrete`; R-11-OVERLOAD-3 relies on it. They are contracts, not types: they constrain type placeholders
only (`x: T: Approximate`, R-07-PARAM-4), and `x: Approximate` as a
declaration is rejected, as `x: Comparable` is. They give no real
supertype (R-02-SUBTYPE_ASSIGN-5): there is no run-time "any real".

<!-- R-06-STD-2, normal -->
`Comparable` does NOT extend `Equatable`. A type can be
`Comparable` without being `Equatable` — approximate reals are
exactly this case: `<` is defined (you can order them), but
`==` is not (floating-point equality is unreliable). The two
contracts are intentionally independent.

### 6.4.4 Built-in type contracts

<!-- R-06-BUILTIN-1, normal -->
The following table is normative. No declaration is required —
these contracts are satisfied automatically by definition.

| Type | Equatable | Comparable | Iterable | Formattable |
|---|---|---|---|---|
| Integral | yes | yes | no | yes |
| Integer range type (`type T is 1..n`) | yes | yes | no (its `T'range` is a `Range(T)`, §9.5) | yes |
| Range value (`Range(T)`, §9.5; equal by bounds, formats `lo..hi`) | yes | no (no order is defined) | yes | yes |
| Discrete union (enumeration) | yes | only if declared `Comparable` (R-02-ENUM-5) | yes | yes |
| Cyclic enumeration (R-02-CYCLIC-1) | yes | no | yes | yes |
| Integer or `delta` type on a modular scale (§2.15.2) | yes | no | no (its `T'range` is) | yes |
| `digits` type on a modular scale | no | no | no | yes |
| `CodePoint` (a `code` enumeration, R-02-CODE-2) | yes | yes | no | yes |
| `String` (`List(CodePoint)`, R-03-STRING-1) | yes | yes (lexicographic, R-17-LIST-9) | yes | yes |
| Exact real | yes | yes | no | yes |
| Approximate real | no | yes | no | yes |
| Boolean | yes | no | no | yes |

<!-- R-06-BUILTIN-2, normal -->
Approximate reals satisfy `Comparable` (you can order them)
but not `Equatable` (floating-point equality is unreliable and
deliberately excluded). Boolean satisfies `Equatable` but not
`Comparable` (no natural ordering between TRUE and FALSE).

<!-- R-06-BUILTIN-3, normal -->
Group types satisfy whichever contracts they list after `is`
(the compiler generates matching implementations from the
structure). Class types satisfy whichever contracts they list
after `is` (the class provides matching implementations in its
body).

<!-- R-06-BUILTIN-4, robust, E_KEY_NOT_ORDERED -->
An optional `@T` is neither `Comparable` nor `Iterable`, whatever `T`,
and is not compared by `==` itself: `?` is its only test (R-08-CHECK-5).
So an `@T` is no Set element or Map key (`E_KEY_NOT_ORDERED`,
R-07-COLL-KEY-1), `sort` of a `List(@T)` is `E_CONTRACT_MISSING`
(R-07-PARAM-3), a group's `Comparable(...)` over an `@T` member is
`E_TYPE` (§4.5), and an `@T` is not an `Iterable(U)` argument (`E_TYPE`,
§6.4.1). A value that holds optionals compares them by presence and
value: in `==` and `contains` over a `List(@T)`, NONE equals NONE and a
present value equals only an equal present value.

## 6.5 No retroactive contract implementation

<!-- R-06-RETRO-1, robust, E_CONTRACT_MISSING -->
Contract satisfaction is declared at the type definition site,
in the type's contract list after `is`. A type defined in one
package cannot be made to satisfy a contract defined in
another package after the fact.

```brava
# In your package:
contract JsonSerializable is
    function to_json(x: JsonSerializable) return String
        require none
        ensure  none
end JsonSerializable

# You cannot write this:
class List(T) is JsonSerializable    # compile error:
    ...                                     # List is not yours
end List
```

Retroactive conformance (adding contract implementations to
types you did not define) is not permitted. It would break
separate compilation — a type's contract set would change
depending on which packages are imported — and creates
ambiguity when two packages retroactively add conflicting
implementations for the same contract.

For types you do not own, write free functions instead:

```brava
function to_json(s: String) return String
    require none
    ensure  none
is
    return"""{chr(34)}{s}{chr(34)}"""
end to_json
```

If you need a generic function that works on multiple types,
define a contract and require each type to implement it at its
definition site. The standard library pre-implements common
contracts (`Formattable`, `Equatable`, `Comparable`) that cover
most generic needs.
