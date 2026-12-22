# 03. Values and mutation

Brava treats all shared state as immutable; mutable variables are
local to the function that declares them. This chapter covers why
immutability is the default, how rebinding and the `mutable` loan
scope in-place mutation, how task ownership concentrates mutability,
and how dead-value optimisation and move semantics make persistent
data structures practical. One goal underpins every decision: the
programmer writes correct, verifiable code; the compiler decides how
to make it fast.


## 1. Immutable by default

**The problem.** Most languages default to mutable. A variable can be
reassigned, a field overwritten, an array element changed in place. This is
convenient for the programmer writing the code and hazardous for everyone
else. Shared mutable state is the root cause of data races, iterator
invalidation, action-at-a-distance bugs, and whole categories of security
vulnerabilities. Every concurrent system built on shared mutable state
requires locks; locks introduce deadlocks, priority inversion, and
ordering bugs that surface only under load.

**Alternatives considered.**

- **Mutable with a `const` opt-in** (C, C++, Java, JavaScript). Most values
  in well-written code are never reassigned, but every declaration must
  opt in to immutability. Programmers rarely annotate because the
  language does not reward it. The result is pervasive mutability by
  default.
- **Mutable with a borrow checker** (Rust). Sound but steep — the
  programmer reasons about lifetimes on every signature. A reasonable
  trade for systems code, too much tax for application code.
- **Immutable with narrow opt-in mutability** (Kotlin `val`/`var`, Swift
  `let`/`var`). The default is good; the escape hatches (mutable fields,
  mutable parameters, mutable shared state) are too wide.

**The chosen solution.** All shared state is immutable. Function
parameters, group and class members, collection contents, values sent
through channels, and package-level constants cannot be modified after
creation. Local variables inside functions may be reassigned — they are
private scratch work visible to nobody else (§0.3).

**Why.** Immutability by default makes concurrency safe by construction.
A value sent through a channel cannot be modified by the sender after
sending. No defensive copying, no ownership transfer protocol, no borrow
checking. When you receive a value, it will not change underneath you.
Data races are eliminated at the language level, not through runtime
checks or programmer discipline.

It also makes reasoning local. When a function receives a parameter, it
knows the value will not change during execution — not by another task,
not by a callback, not by anything. The function can cache, share, and
return that value freely. This is the foundation for the compiler's
ability to parallelise pure operations.


## 2. Mutable locals with loan semantics

**The problem.** Several important algorithms are inherently about
updating collections in a loop. Pathfinding (A*, Dijkstra), graph
traversal (BFS, DFS), simulation (particles, physics), caching (LRU,
memoisation), and sorting all require efficient in-place updates of hash
maps, priority queues, and arrays. These algorithms are pure — they take
input, compute output, produce no externally visible side effects — but
their inner loops cannot afford to copy an entire collection on every
update.

Without explicit mutation, the programmer must hope the compiler
optimises reassignment into in-place mutation. For flat arrays this is
tractable; for hash maps that may rehash and priority queues that may
rebalance, the optimisation is complex and its success unpredictable. The
programmer cannot tell whether code will run in O(n) or O(n²).

**Alternatives considered.**

- **Rely entirely on compiler optimisation** (Haskell). Works sometimes,
  brittle always. A small refactoring can break the optimisation,
  causing a silent regression from O(n) to O(n²). The programmer has no
  visibility into whether the optimisation fired.
- **Linear types** (Clean, Idris 2). Sound but pervasive — every function
  signature participates in the linearity discipline.
- **Unrestricted mutation with a borrow checker** (Rust). Sound and
  flexible, but the lifetime annotations and borrow-check errors are
  constant friction for programmers who are not systems engineers.

**The chosen solution.** Two mechanisms split the work.

In-place update of a local collection is expressed as *rebinding*:
every collection-mutation operation takes the collection and returns
the new one — `items = append(items, item)`, `table = put(table, key, value)` — and discarding
that result in statement position is a compile error
(`E_DISCARDED_RESULT`), because a bare `append(s, e)` would silently
throw the computed value away (§0.3.1). The compiler's liveness pass
emits in-place mutation whenever the old value is provably dead after
the call (§4 below), so the rebind compiles to the same machine code as
explicit mutation in exactly the loops that need it.

The `mutable` qualifier marks a binding — a local, a parameter or a
`with` binding of collection or class type — whose rebinding the
compiler *guarantees* to perform in place (§0.3.1). It may also be lent
to a function whose parameter is declared `mutable`: the loan is
copy-in/copy-out in meaning and in place in implementation, and the
qualifier is written at all three sites — the binding, the call-site
argument, and the parameter — so any mismatch is a compile error. The
operations that both return a value and advance a collection are loans:
`PriorityQueue`'s `dequeue` and every iterator's `next` (§6.4.1).

```brava
function route(grid: Grid, origin: Cell, goal: Cell) return Path
    require none
    ensure none
is
    mutable scores: Map(Cell, Scoring) = Map()
    mutable closed: Set(Cell) = Set()
    mutable open: PriorityQueue(Cell) = priority_queue()
    ...
    current: Cell = dequeue(mutable open)        # loan — element out, queue advanced
    closed = add(closed, current)                # rebind — guaranteed in place
    scores = put(scores, cell, new_scoring)      # rebind — guaranteed in place
    open = enqueue(open, neighbour)              # rebind — guaranteed in place
    ...
end route
```

A `mutable` collection or class binding is never shared. It may be
read — in expressions, by indexing, by passing it to an ordinary
parameter, which borrows it read-only and may not keep it past the
call — but it may not be captured by a nested function, stored in a
group, class or collection, sent through a channel, copied to another
variable (assignment from it is a move), or returned directly.

On a value type — scalars, ranges, reals, positions, `String`, groups —
`mutable` means only "may be lent": `bump(mutable hits)` lets the
callee update the caller's `hits`, with `mutable` written at the
declaration, the argument and the parameter, exactly as for a list. A
value is copied wherever it goes, so of the no-alias rules only one
binds it: no capture, because a nested function reads its captures when
called and one passed alongside the loan would see the value mid-loan.
Reassigning a local still needs no `mutable` for any type.

**Why lending is uniform.** The argument for forbidding `mutable` on
value types — a plain local already reassigns and a value has no
storage to update in place — covers locals only. On a parameter,
`mutable` is not speed but intent: the callee may change the caller's
variable. Banning it for values would make "a function updates my
variable" mean a loan for a list and a returned group for a scalar, and
would force a function that updates two counters, or updates one and
returns a result (as `dequeue` does for a queue), to bundle them into a
group. One rule holds for every type: an argument
without `mutable` is never changed by the call, and one with `mutable`
is lent and marked at all three sites.

**Why.** There is one model of mutation, and `mutable` is not part of
its meaning: deleting every `mutable` from a correct program (and
writing each loan as a parameter returned and rebound) leaves its
results unchanged, only slower. Two coexisting models — in-place side
effects with paired persistent/mutating overloads, and rebinding — pull
the rules in opposite directions: forbidding `mutable` parameters while
defining the loan, forbidding assignment of a `mutable` to another
variable while moving it by assignment, forbidding passing it to
functions while defining how it is passed. A persistent/mutating API
split also makes the programmer pick a performance strategy at every
call site and silently changes meaning when a `mutable` qualifier is
added or removed. With one model the meaning of a program involves
values only, which keeps the core calculus small and its type-safety
proof textbook; `mutable` is purely an implementation obligation.

The obligation is met by a proven technique. Lean 4 (Ullrich and de
Moura, "Counting Immutable Beans", 2019) and Koka (Perceus, Reinking et
al., 2021) update a reference-counted value in place whenever its count
is 1. Brava's `mutable` turns that run-time check into a compile-time
guarantee; the no-alias rules are what make the count provably 1. The
one gap is a panic in the middle of a loan: copy-in/copy-out says the
caller's binding is unchanged, while the in-place implementation may
have half-updated it. A binding lent inside a `try` (or a `with … when
panic`) is therefore dead after it until reassigned.

The loan is explicit at the call site because `sort(mutable scores)` tells
the reader, with no lookup, that `scores` is different after the call. The
loan semantics (one borrower at a time, no aliasing, no escaping) are a
simplified version of Rust's mutable borrows without lifetime
annotations: the compiler checks the three-site agreement at each call;
no lifetime syntax, no cross-function borrow checking.

Critically, neither rebinding nor `mutable` affects purity (§0.3.1).
Mutable locals are private scratch work, invisible to the outside
world. A function using mutable locals but making no gateway calls is
still pure. This preserves the compiler's ability to parallelise and
verify.


## 3. Shared state is immutable

**The problem.** Shared mutable state is the source of data races. Many
languages allow it through global variables, mutable class fields, or
mutable references passed between tasks.

**Alternatives considered.**

- **Locks and synchronisation primitives** (Java, C++). The programmer
  protects shared state with mutexes, semaphores, or read-write locks.
  Error-prone: forgetting a lock causes data races; holding too many
  causes deadlocks. Decades of experience show even expert programmers
  get this wrong regularly.
- **Software transactional memory** (Haskell STM, Clojure refs).
  Composable atomic updates. Elegant, but retry-based STM has
  unpredictable performance under contention.
- **Actor model** (Erlang, Akka). Each actor owns its state privately;
  actors communicate by message. Avoids shared state entirely but
  introduces complexity in message ordering, mailbox overflow, and
  distributed state management.

**The chosen solution.** Every value visible to two tasks is immutable
or a `Channel`. Mutable variables are local to the function that
declares them; values sent through channels are immutable from the
moment of send (§0.3). The compiler verifies the rule
whole-programme.

**Why.** Immutable shared state makes concurrency plain: send a value
through a channel, receive on the other side, both sides reason about
the value as a snapshot. Locks, STM, and actor mailboxes (chapter 15
§1.4) cover the same ground in other languages at the cost of
complexity the programmer must learn, reason about, and debug.

This is not a compromise. The algorithms that need in-place mutation
(A*, sorting, simulation) are handled by rebinding and `mutable` loans
within a single function. The communication patterns that need shared data are handled by
channels carrying immutable values. The rare intersection — algorithms
that need both concurrent access and in-place mutation of the same data —
is vanishingly small in application code, and where it exists the correct
solution is to partition the data so each task owns its piece.


## 4. Dead-value optimisation

**The problem.** If all collections are persistent (returning new values
on every update), a loop that appends 10 000 elements to a list creates
10 000 intermediate copies. This is O(n²) and unacceptable.

**Alternatives considered.**

- **Require explicit `mutable` everywhere** (forcing the programmer to
  optimise). Shifts the burden onto the programmer and makes the "simple"
  functional style a performance trap.
- **Persistent data structures with structural sharing** (Clojure vectors,
  Haskell finger trees). Gives O(log n) updates instead of O(n). Better
  than O(n) but still slower than O(1) in-place mutation, and adds
  constant-factor overhead from indirection.

**The chosen solution.** The compiler performs liveness analysis on local
variables. When the source variable of a persistent collection operation
is dead after the call — no other variable, field, or channel holds a
reference — the compiler emits the in-place mutating form (compiler notes
§6):

```brava
names = append(names, "dave")        # old names dead → in-place
prices = put(prices, product_id, 12.95)   # old prices dead → in-place
inventory = remove(inventory, 1)     # old inventory dead → in-place
```

When a genuine share exists, the copy is preserved:

```brava
snapshot = prices                    # snapshot holds a reference
prices = put(prices, product_id, 12.95)   # old prices NOT dead → must copy
```

**Why.** Dead-value optimisation makes the functional style zero-cost in
the common case. Most collection operations in practice are Pattern B:
the variable is reassigned to the result. The old value is dead. The
compiler converts the O(n) copy to an O(1) in-place mutation automatically.
The programmer writes clean code; the compiler generates the same machine
code as explicit mutation.

The genuine-share case (Pattern C) is preserved correctly. When two
variables reference the same collection, the copy is necessary for
correctness and the optimiser does not touch it. This is the snapshot
pattern used in game state management and undo stacks, and it works
exactly as the programmer intends.

The optimisation is standard — it is the same analysis behind Rust's
move semantics and GHC's update-in-place for unique references — but
Brava makes it systematic by combining it with the `mutable` loan.
Pattern A (the explicit loan) makes the in-place update visible at the
call site; Pattern B (dead-value rebinding) gives the same performance
silently; Pattern C (genuine share) preserves correctness.


## 5. Mutable move semantics

**The problem.** After building a collection with in-place mutation inside
a function, the result must be returned. A `mutable` variable cannot be
returned directly — it would violate the no-escape rule. Requiring a deep
copy to extract the result would negate the performance benefit of
mutation.

**Alternatives considered.**

- **Allow returning mutable variables directly.** This would require the
  caller to receive a mutable value, which would propagate mutability
  through the type system. Brava's position is that mutability is local
  scratch work, not a property of values flowing between functions.
- **Deep copy on extraction.** Safe but defeats the purpose. An A*
  pathfinder that builds a 250 000-entry map would copy it entirely to
  return the result.

**The chosen solution.** Assigning a `mutable` variable to a regular
variable is a zero-cost ownership transfer. The mutable variable is dead
after the assignment; the memory is transferred without copying
(§0.3.1, rule 6). A `mutable` *parameter* cannot be moved out at all:
its final value goes back to the caller.

```brava
mutable buffer: List(Byte) = List()
fill_header(mutable buffer)      # loans that build the content in place
fill_payload(mutable buffer)
result: List(Byte) = buffer      # move: zero-cost, buffer is now dead
return result
```

**Why.** The compiler can prove the transfer is safe. After
`result = buffer`, the variable `buffer` cannot be used — escape analysis
guarantees no alias exists. The runtime transfers the pointer; no bytes
are copied. Same mechanism as Rust's move semantics, restricted to
`mutable`-to-immutable transfers within a single function.

The programmer's mental model is "copy the finished result out". The
implementation is a zero-cost move. The compiler bridges the gap between
the simple mental model and the efficient implementation.


## 6. Persistent data structures as the default

**The problem.** A language must choose a default representation for
collections. The choice determines what code looks like, how concurrency
works, and what the programmer must think about.

**Alternatives considered.**

- **Mutable by default** (Java, Python, C++). Every collection is mutable.
  Sharing requires defensive copying or synchronisation. The programmer
  thinks about aliasing on every assignment. This is the status quo and
  the source of most concurrency bugs in production systems.
- **Persistent by default with explicit transients** (Clojure).
  Collections are persistent. Mutation requires explicit transient
  conversion. Safe but the persistent data structures use tree-based
  representations with significant constant-factor overhead.

**The chosen solution.** Brava collections are persistent. Every
operation returns the new value and the variable is rebound to it.
Dead-value optimisation converts the rebind to in-place mutation
whenever the old value is dead. The `mutable` qualifier marks the loan
for the in-place APIs. The compiler selects the implementation from
liveness at compile time; the programmer never picks a representation.

```brava
# Persistent: returns a new list (in-place when the old value is dead)
names = append(names, "dave")

# Guaranteed in place: a mutable binding, rebound and lent
mutable scratch: List(Score) = List()
fill(mutable scratch)
scratch = append(scratch, bonus)
```

**Why.** Persistent as the default aligns with the core immutability
guarantee. Sending a persistent collection through a channel is safe
without copying; snapshotting state is a simple assignment; functions
cannot corrupt their caller's data. The programmer does not think about
aliasing, ownership, or synchronisation.

The performance concern — that persistent operations are expensive — is
addressed by two mechanisms working together. Dead-value optimisation
handles the common case where a variable is rebound to the result.
The `mutable` qualifier turns the same in-place update into a
guarantee for the loops that cannot afford a missed optimisation, and
the loan makes an in/out update — queue management, iterator advance,
buffer-filling in an I/O read path — visible at the call site.

The result is that persistent semantics provide safety and simplicity as
the default, and the programmer pays no performance penalty in practice.
The rare case where a genuine copy occurs (the snapshot pattern) is
exactly the case where the programmer wanted a copy. The language does
the right thing by default and provides an explicit escape hatch.


## 7. The snapshot pattern in concurrent code

The immutability guarantee makes the snapshot pattern trivial — which is
how real game engines and robotics systems actually work:

```brava
# Physics (the writer) owns the world state.
entities: Map(EntityId, Entity) = ...
... # simulate one frame: the rebinds run in place while no snapshot is live
snap: WorldSnapshot = snapshot(entities, frame_number, elapsed)
send(snapshot_tx, snap)    # publish once per frame

# Rendering (a reader) receives and draws.
snap: WorldSnapshot = receive(snapshot_rx)
for _, e in snap.entities  # immutable, no lock, no race
    draw(e)
end for
```

One copy per frame boundary. 10 000 entities at 64 bytes each is 640 KB,
which at 15 GB/s memcpy throughput is 40 microseconds — 0.24 % of a
60 fps frame budget. Compared to the lock contention of the shared-mutable
alternative, this is a bargain.

The pattern is not a clever Brava idiom; it is the architecture that every
game engine, every real-time control system, and every lock-free reader-
writer queue already uses. Brava makes it the default and removes the
locks.

See §13 and the worked example in `examples/game.brava`.


## Summary

| Concept | Mechanism | Purity-preserving? |
|---|---|---|
| Shared state | Immutable | — |
| Local scratch | `mutable` bindings: guaranteed in-place rebinding + three-site copy-in/copy-out loan | Yes |
| Collection ops | Single value-returning form; rebind, in-place via dead-value liveness | Yes |
| Return path for mutated result | Zero-cost move to immutable local | Yes |
| Inter-task communication | Immutable values through channels | Yes (gateway not crossed) |

## Addendum: retention is inferred and recorded conservatively

Whether a function keeps one of its parameters (returns it, stores it, hands it
to a channel, callback, `respond` or task argument pack, or builds a holder of it)
is decided once from the body when the declaring unit compiles, and recorded as
`retains` in the unit's `.bravai` beside the panic set and purity. A caller in
another unit checks against that record. A recursion cycle is solved as the least
fixpoint: every function in it starts at "retains nothing", and the cycle is
recomputed until no fact grows. That is sound because retention is a may-property —
a parameter is retained when some finite chain of calls ends in a store, return or
send of it, and growing from "nothing" finds every such chain; only a must-property
would need the greatest fixpoint, which assumes what it must prove. Retention is an
aliasing fact, not an ownership one; every callee still borrows its arguments for
the call, and a borrowed `mutable` collection is never silently shared (R-00-MUTABLE-22).
