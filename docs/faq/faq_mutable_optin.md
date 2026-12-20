# FAQ 11 — Why does `append` return a new collection?

In Brava, `append(names, "Dave")` returns a new list — the original is
unchanged. To grow `names`, you rebind it: `names = append(names,
"Dave")`. The word `mutable` does not change this meaning; it adds a
guarantee that the rebinding happens in place, and confines the
variable to its function. Coming from any imperative language, this
feels upside down. This FAQ explains why.


## What happens in other languages

### Java, C#, Python, JavaScript

Collections are mutable by default. `list.add(x)` modifies the list in
place. This is the model most programmers know: you create a collection,
you modify it, you pass it around. It is direct, efficient, and
intuitive. The trade-off is that when two parts of a programme hold
references to the same list, one part's modifications are visible to
the other — which is sometimes intentional and sometimes a bug.

### Rust

Collections are mutable when declared with `let mut`. The borrow
checker ensures that only one mutable reference exists at a time, which
prevents the aliasing issues of Java and Python. This gives in-place
mutation with safety guarantees, at the cost of the borrow checker's
learning curve.

### Clojure

Collections are persistent (immutable with structural sharing) by
default. `conj` returns a new collection; the original is unchanged.
For performance-critical loops, transients provide temporary in-place
mutation. Clojure demonstrated that persistent collections are
practical for application programming and that most code does not need
in-place mutation.

### Haskell

All data is immutable. The compiler optimises where possible; the
`ST` monad provides local mutable state when needed. Haskell showed
that immutability can be the default for a general-purpose language.


## What Brava does

### One model: rebinding

Every collection operation returns the new collection:

```brava
longer: List(String) = append(names, "Dave")
# names is unchanged; longer has the extra element
```

The common pattern is to rebind the same variable:

```brava
names = append(names, "Dave")
# the old value of names is no longer reachable
```

When the variable holds the only reference to its value, the update
happens in place and no copy occurs. This dead-value optimisation
makes the persistent style cheap in the common case. Discarding the
result is a compile error: a bare `append(names, "Dave")` in statement
position would compute a new list and throw it away. `items[i] = item`
is shorthand for `items = set(items, i, item)`.

### `mutable` for a guarantee

When in-place update must be guaranteed rather than hoped for (tight
loops over large maps, priority queues), you declare the variable
`mutable`:

```brava
mutable scores: Map(Cell, Score) = Map()
for cell in cells
    scores = put(scores, cell, compute_score(cell))   # in place, guaranteed
end for
result: Map(Cell, Score) = scores     # zero-cost move; scores is dead
return result
```

`mutable` never changes what a program computes, only how fast it runs.
Delete every `mutable` from a correct program, turning each loan into
an ordinary parameter returned and rebound, and the results stay the
same.

A `mutable` collection is never shared. It cannot be returned directly,
stored in a group or collection, sent through a channel, or captured
by a nested function; assigning it to a plain variable moves it. It
can be read freely, including by passing it to an ordinary parameter,
as long as the callee does not keep it. This confinement is what makes
the in-place guarantee safe: no other code can see the collection
while it is being updated.

### Loans: a callee that updates the caller's variable

A `mutable` binding may be lent to a parameter declared `mutable`. The
word appears at all three sites — the binding, the argument and the
parameter — so the update is visible where it happens:

```brava
mutable queue: PriorityQueue(Cell) = priority_queue()
...
current: Cell = dequeue(mutable queue)   # element out, queue advanced
```

In meaning the loan is copy-in, copy-out; in implementation it is in
place. While the call runs, the caller's binding is suspended.


## Why persistent by default

### 1. Concurrency is safe by construction

A collection sent through a channel cannot be modified by the sender
after sending. The receiver gets a value, not a shared reference. No
locks, no defensive copying, no ownership transfer protocol. All
shared data in Brava is immutable; local variables are private
scratch work.

### 2. Snapshots are free

Assigning a collection to another variable is a snapshot. Because the
data is immutable, the runtime can share the underlying storage —
both variables refer to the same data safely. The first update through
either variable copies, which is exactly the case where the programmer
wanted two different values. This is the snapshot pattern used in game
engines: the physics task publishes a snapshot each frame, and the
rendering task reads it without interference.

### 3. The dead-value optimisation covers the common case

When you write `names = append(names, "Dave")`, the old value of
`names` is not used again. If nothing else holds it, the update is
performed in place — the same work a mutating `append` would do. Most
collection updates in practice follow this pattern: update and rebind.
The programmer writes persistent code; the generated code is
imperative.

### 4. The `mutable` guarantee is explicit

On a plain variable the in-place update is an optimisation, never a
promise: a snapshot taken elsewhere forces a copy. When a loop cannot
afford a missed optimisation, `mutable` turns it into a guarantee. The
confinement rules ensure that the guarantee costs nothing in safety:
the binding is the sole holder of its value.


## What changes in practice

### You rebind instead of mutating

Instead of thinking "modify this list", think "produce a new list
bound to the same name". The generated code is usually the same, but
the mental model is different. Coming from Python or Java, this is a
shift. Coming from Rust or Clojure, it will feel familiar.

### Parameters are immutable unless lent

A function that receives a collection through an ordinary parameter
cannot change the caller's copy. If the function builds a result, it
uses its own local:

```brava
function active_students(students: List(Student)) return List(Student) is
    mutable chosen: List(Student) = List()
    for student in students
        if student.active
            chosen = append(chosen, student)
        end if
    end for
    result: List(Student) = chosen     # move out of the mutable local
    return result
end active_students
```

A caller that wants a function to update its own variable lends it
with `mutable`, as above. In practice, query chains
(`students.where(active)`) handle most filtering and transformation,
making explicit loops like this one uncommon outside algorithmic code.

For the full reasoning, see
[Values and mutation](../rationale/03_values_and_mutation.md).


## Summary

| Approach | Languages | Safety | Performance |
|----------|-----------|--------|-------------|
| Mutable by default | Java, C#, Python | aliasing risks | O(1) in-place |
| Mutable with borrow checking | Rust | compiler-checked | O(1) in-place |
| Persistent by default | Clojure, Haskell, Brava | no aliasing | O(1) when the old value is dead |
| Explicit mutable escape hatch | Clojure (transients), Brava (`mutable`) | confined | O(1) guaranteed |

Brava combines Clojure's persistent-by-default approach with an explicit
`mutable` qualifier that guarantees in-place update for
performance-critical code without changing what the code means. The
dead-value optimisation bridges the gap: persistent-style code runs at
imperative speed in the common case, and the `mutable` qualifier
covers the remaining cases with a confinement guarantee.
