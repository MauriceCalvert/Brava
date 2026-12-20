# FAQ 15 — Why does everything return a new value instead of modifying in place?

`deposit(opening, Currency(50.0))` returns a new `Account`. The
original `opening` is unchanged. There is no object identity — two
values with the same contents are equal. If you come from Java, C#, or
Python, where objects have identity and methods mutate them, this is a
fundamental shift. This FAQ explains the reasoning.


## What happens in other languages

### Java and C#

Objects have identity. `a == b` tests reference equality (whether `a`
and `b` point to the same object in memory) unless `.equals()` is
overridden. `a.deposit(50)` modifies `a` in place. Object identity is
central to how these languages work — it enables mutable state, observer
patterns, caching by reference, and many standard design patterns.

### Python

Similar to Java: objects have identity (`is` tests it), and methods
typically mutate the object. `list.append(x)` modifies the list in
place. Immutable types exist (`tuple`, `frozenset`, `str`) but mutable
types are the default for collections.

### Rust

Rust supports both mutable and immutable values, controlled by the
`mut` keyword. Methods can take `&self` (read-only) or `&mut self`
(mutable). Structs can implement `PartialEq` for structural equality.
Rust gives the programmer explicit control over which operations
mutate and which do not.

### Haskell and Elm

All values are immutable. Functions return new values. Equality is
structural. This is the pure functional model — state changes are
expressed as new values, not as mutations.


## What Brava does

All shared data in Brava is immutable: function parameters, group and
class fields, collection contents, values sent through channels, and
package-level constants. A function that "modifies" a value returns a
new one, and the caller rebinds a local variable to it:

```brava
opening: Account = Account("Alice", Currency(1000.0))
after: Account = deposit(opening, Currency(50.0))
# opening still has balance 1000.0
# after has balance 1050.0
```

Local variables may be reassigned freely — they are private scratch
work visible to nobody else. Collections follow the same model:
`names = append(names, "dave")` rebinds `names` to the longer list.

Equality is structural when a type lists `Equatable`:

```brava
type Metres is delta 0.001 -10_000.0..10_000.0

group Offset is Equatable
    east: Metres
    north: Metres
end Offset

first: Offset = Offset(east = 1.0, north = 2.0)
second: Offset = Offset(east = 1.0, north = 2.0)
same: Boolean = first == second    # TRUE: same fields, same value
```

There is no reference equality operator. Two values with the same
content are indistinguishable.


## Why Brava works this way

### 1. Immutable values are safe to share

When a value cannot change, it can be sent through a channel or stored
in several variables without coordination. No locks, no defensive
copying, no ownership transfer. A value received from a channel will
not change underneath the receiver. This is the foundation of Brava's
concurrency model.

### 2. No aliasing bugs

In Java, two variables pointing to the same `ArrayList` see each
other's modifications. This is sometimes intentional (shared state) and
sometimes a bug (unexpected aliasing). With immutable values, aliasing
is harmless — sharing data that cannot change has no observable effect.

### 3. Reasoning is local

When `opening: Account` is passed to a function, the caller knows that
`opening` will be unchanged after the call. The function cannot modify
the balance, rename the holder, or otherwise alter the caller's view of
the world. A function's results are visible in its return values, not
hidden in mutations to its parameters. The one deliberate exception is
a loan: a binding passed as `mutable` at the call site, to a parameter
declared `mutable`, which the callee may rebind on the caller's behalf.
The keyword is written at the binding, the argument and the parameter,
so the reader sees it at every site.

### 4. The compiler can optimise

When the old value of a variable is dead after reassignment, the
compiler performs the operation in place. `opening = deposit(opening,
Currency(50.0))` is semantically "create a new account" but
operationally "update the balance field" when the old value is not
used afterwards. The programmer thinks in values; the compiler
generates mutations.


## Common concerns

### "Isn't this slow?"

For individual values (groups and classes with a few fields), creating
a new value is comparable to mutating one — the compiler may optimise
it to a field update. For collections, the dead-value optimisation and
the `mutable` qualifier ensure that loops over large data structures
run at imperative speed. On a `mutable` binding of collection or class
type, every rebinding is *guaranteed* to happen in place; `mutable`
changes how fast the program runs, never what it computes (see
[FAQ 11](faq_mutable_optin.md)).

### "What about object graphs with cross-references?"

Brava uses the ID pattern: nodes hold integer IDs, and a `Map` serves
as the lookup table. This avoids mutable reference graphs entirely and
makes serialisation straightforward. See §8.6.2 of the
[references chapter](../spec/08_references.md) for details.

### "What about patterns that rely on object identity?"

Observer patterns, caching by reference, identity-based
deduplication — these assume mutable objects with stable identity. In
Brava, observers are replaced by channels, caching uses the value as the
key (structural equality), and deduplication uses `Set` (which compares
by value). The patterns change, but the capabilities remain.


## What changes in practice

### Functions describe transformations

Instead of "modify this account," you write "produce a new account
based on this one." A class does it through a template constructor,
which copies every field not named; a group does it at any call site
with `from`:

```brava
type Temperature is delta 0.1 -60.0..60.0

group Reading is Formattable
    sensor: String
    celsius: Temperature
    valid: Boolean
end Reading

function invalidate(old: Reading) return Reading is
    return Reading(from old, valid = FALSE)
end invalidate
```

The code reads as a description of what the result looks like, not as
a sequence of mutations.

### Equality means what you expect

Two dates with the same year, month, and day are equal. Two offsets
with the same components are equal. You never write `equals` or
`hashCode`: a group that lists `Equatable` gets a compiler-generated,
field-by-field `==` and `<>`, and a class derives them from a key
projection it declares. Equality is an equivalence by construction,
and no hash is ever observable.

### State changes are explicit

A program's state evolves by producing new values, not by mutating
existing ones. This makes the flow of data visible in assignments:

```brava
state = apply_physics(state, tick)
state = apply_commands(state, commands)
state = resolve_collisions(state)
```

Each line produces a new state from the previous one. The
transformation sequence is readable top to bottom.


## Summary

| Aspect | Java/C#/Python | Rust | Haskell | Brava |
|--------|---------------|------|---------|-------|
| Default mutability | mutable | explicit (`mut`) | immutable | immutable shared data; locals reassignable |
| Object identity | yes (`==` or `is`) | no (structural eq) | no | no |
| Method mutation | in-place | `&mut self` | returns new value | returns new value |
| Aliasing risk | yes | prevented by borrow checker | no (immutable) | no (immutable) |
| Performance recovery | N/A | explicit `mut` | compiler optimisation | dead-value opt + `mutable` |

Brava follows the functional tradition of treating shared values as
immutable data, combined with reassignable locals and the `mutable`
qualifier for performance-critical imperative code. The model is
closest to Rust's value-oriented approach (structural equality,
explicit mutability) but without the borrow checker — Brava achieves
aliasing safety through immutability rather than lifetime tracking.
The reasoning is in
[rationale chapter 3](../rationale/03_values_and_mutation.md).
