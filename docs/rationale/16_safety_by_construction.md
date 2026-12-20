# 16. Safety by construction

Brava's earlier chapters claim that shared mutable state is impossible.
Chapter 03 §3 says it outright; Chapter 10 builds the concurrency model
on it. The language was designed with that assertion in mind from the
start. This chapter records the audit that closed the gap between
the assertion and the formal rules — and the two new constructs the
audit produced.


## 1. The latent gap

The pre-audit position rested on three rules:

- `mutable` locals cannot escape a function (Chapter 03 §2).
- Channels carry values, not references-to-locals (Chapter 03 §3).
- `Releasable` values are pinned to a `with` block (Chapter 11 §4).

These rules close the most common channels of mutation. They do not
close all of them. A class with hidden mutable state, shared between
two tasks via `@T` over a channel, would not have been rejected by any
of them. Two readings of "class instance" were both consistent with
the spec text:

- *Imperative reading.* Methods may write fields of their first
  parameter; an `@Counter` shared across tasks races on `count`.
- *Functional reading.* Class fields are immutable after construction;
  conceptually-updating methods return new instances.

The rationale chapters had silently assumed the functional reading
since 2025. The spec did not yet enforce it. The result was a textual
guarantee with no compiler check — exactly the failure mode every
other rejection in this rationale series exists to prevent (Chapter
15 §1.4).

The audit's purpose was to choose between the two readings explicitly,
write the chosen one into the spec, and produce a structural theorem
backed by mechanical enforcement.


## 2. Alternatives considered

Three positions were on the table.

### Position A — Imperative classes, narrow rules

Keep the existing rules. Accept that `@T`-shared classes can race on
hidden state. Document the gap as a non-claim ("data-race freedom
applies only to mutable locals; classes are the programmer's
responsibility").

**Cost.** The rationale chapters' headline claim — "shared mutable
state impossible" — becomes false in the general case. Brava becomes
"better than C, weaker than Erlang." The marketing line that justifies
the language's existence cannot be written without a footnote. Worse,
classes are *the* unit of abstraction in any non-trivial Brava program;
a hole in classes is a hole in the only place users build composite
abstractions.

### Position B — Imperative classes with capability annotations

Borrow Pony's approach. Tag every type with a reference capability
(`iso`, `val`, `ref`, `tag`). The compiler tracks capabilities through
every binding. Sharing across tasks is permitted iff the capability is
`val` or `iso`. This preserves both readings: imperative classes work
locally, immutable views cross task boundaries.

**Cost.** Reference capabilities are a deep feature. Every type
signature in the language gains a capability slot. Errors about
capability mismatches are the steepest learning surface in the
language Pony built around them. Brava's audience — engineers who
want obvious static guarantees, not a category-theoretic type system
(Chapter 15 §2.4) — would not be the audience for capabilities. The
feature also breaks the rule that Brava has no annotations beyond
type names.

### Position C — Immutable classes, Releasable confinement

Make class fields structurally immutable. Make `Releasable`
structurally non-sendable. Compute sendability by induction over type
structure. No annotations, no capabilities, no qualifiers — the rules
fall out of what types contain.

**Cost.** Imperative class methods (`obj.set_x(v)`) become a syntax
error. Every "update" returns a new instance. Naïvely, this is a copy
on every method call.

**This is the position chosen.** §3 explains why the cost is
manageable; §§4–7 work out the details.


## 3. Why Position C

Three reasons, in order of weight.

**The ground was already prepared.** Brava's String, List, Set, Map,
and group types are already value-typed and immutable. Dead-value
optimisation (Chapter 03 §4) already turns persistent operations into
in-place mutation when the source is dead. The persistent-data
infrastructure existed; classes were the one type kind not yet
participating. Position C is consistent extrapolation, not a new
discipline.

**The rule is structural.** The compiler check is "can this type
reach a `Releasable`?" This is a single recursive predicate (§5).
There is no tag to forget, no capability to specify, no annotation
to maintain. Every existing class either satisfies the rule or does
not, and the answer is fully determined by the type definition.

**The audit found no breakage.** A `grep` over `examples/` and
`standard_source/` for class-field assignments (`<binding>.<field> =
...`) produced no matches. Every existing class already returns new
instances from its update methods. The rule formalises prevailing
practice; it does not require a single line of existing Brava code to
be rewritten.

These three together are decisive. Position B's capability machinery
would have been justified only if practice were already imperative
and forcing it functional would break code. Practice was already
functional, and the only thing missing was the compiler check.


## 4. Class field immutability

The rule is one sentence: **a class field is immutable after
construction**. The compiler rejects any assignment whose left-hand
side is a field of a class binding (spec §7.4.1).

```brava
function deposit(a: Account, amount: Currency) return Account
    require none
    ensure  none
is
    a.balance = a.balance + amount     # compile error
    return a
end deposit
```

There is no qualifier that turns mutation back on. The rule is
structural, not annotated.

The rule scopes to classes — the only construct that wraps hidden
state with operations. Groups expose their members directly and were
never writable through methods; `mutable` locals are scratch within a
single function (Chapter 03 §2) and never escape.

A class that needs to wrap genuinely mutable state — a file handle, a
socket, a hardware register — does so through a `Releasable` field.
The mutation lives behind the gateway boundary (Chapter 12); the
Brava-side class merely names the resource. §6 explains why this is
not a back-door.


## 5. Sendability

The second rule defines which types may cross task boundaries.

**A type T is sendable iff it does not satisfy `Releasable` and
contains no `Releasable` component, transitively.** For this purpose,
`@T` is treated as containing T (spec §13.1.1).

The predicate is computed at the type's definition site. The compiler
walks the type's structure once and records the answer. Every concrete
use of the type — channel instantiation, `Task.start` / `Task.detach`
arguments, parameter passing — checks the recorded answer. There is no
per-use analysis.

The induction is simple:

| Type | Sendable iff |
|---|---|
| Range, decimal, approximate, Byte, Boolean, enumeration | always |
| String | always |
| Group | every member is sendable |
| Class | every field is sendable |
| `List(T)`, `Set(T)`, `Map(K, V)` | element types are sendable |
| `@T` | T is sendable |
| `Sender(T)`, `Receiver(T)` | T is sendable |
| Any type satisfying `Releasable` | never |

Releasable is the only base case for non-sendability. Every
non-sendable type traces back to a Releasable component reachable
through the type structure. Channel-of-non-sendable is rejected at
the `channel()` call site, not at send. This means non-sendable
channels do not exist as values; the failure is at construction, not
at use.

Sendability is purely a closed-set syntactic property of the type
definition. No annotation, no per-package opt-in, no library
extension. A new type is sendable iff its components are; a library
cannot lie about its own sendability.


## 6. Releasable confinement

The third rule pins gateway resources to the task that constructed
them.

**A `Releasable` value cannot be sent on a channel and cannot be
passed as a `Task.start` / `Task.detach` argument. The single
exception is the channel ends `Sender(T)` / `Receiver(T)`, whose
purpose is sharing.** (Spec
§13.1.1, §13.2.2.)

The exception is necessary and sufficient. Necessary, because tasks
have to be able to send each other channel ends. Sufficient, because
every other primitive that two tasks might want to share — a counter,
a logger, a connection pool — can be expressed as a task that owns the
underlying resource and serves requests on a channel. The
resource-actor pattern (§8) makes this concrete.

The rule is the operational consequence of §5 plus §13.1.1: if T is
non-sendable, no channel of T exists; if T is sendable, T contains no
Releasable; therefore the only Releasable that can cross a task
boundary is a channel end (`Sender(T)` or `Receiver(T)`), which is
exempt. The exemption is
not a special case in the type system; it is the natural fixpoint of
the sendable predicate.


## 7. Functional update — the ergonomics of Rule A

Position C's headline cost is that imperative method bodies do not
work. Without an ergonomic replacement, every "update" reads as a
seven-line constructor call repeating every field. This was the
single largest objection during the audit, and it is addressed by
copy with changes (spec §7.4.2, §4.1.2): a class declares a template
constructor, and every update calls it with `from`.

```brava
constructor Account(from old: Account, amount: Currency)
    require old.balance + amount >= Currency(0.0)
is
    balance = old.balance + amount         # holder is copied
end Account

function deposit(a: Account, amount: Currency) return Account
    require none
    ensure  none
is
    return Account(from a, amount)
end deposit
```

The template constructor assigns only the changed fields; every other
field is copied from `old`, and the constructor's `require` clauses run
on every update. Groups use the same call spelling at any call site
(`Date(from d, day = 16)`). The 2026-06 positional form
(`Account(a, balance = …)`) is recorded in [chapter 15](15_what_was_rejected.md)
§9.26.

**Performance.** A copy with changes applied to a 12-field
class is, naïvely, a 12-field copy. In the dead-value pattern (§4),
the source is dead immediately after the call:

```brava
account = Account(account, balance = ...)
```

The compiler's existing dead-value analysis (Chapter 03 §4) recognises
this and emits in-place field update. The same machinery that turns
`names = append(names, x)` into in-place append turns
`account = Account(account, balance = ...)` into in-place field
assignment. The functional spelling reads as a copy; the generated
code is a single-field write. No new optimiser pass is required.

Where the source is genuinely shared — `snapshot = account` before
the update — the copy is preserved, because a copy is what the
programmer wanted (Chapter 03 §7).


## 8. The resource-actor pattern

Position C does not require a new pattern for resource sharing — it
makes the existing pattern the only one.

A resource-actor is a task that owns a `Releasable` and serves
requests on a channel:

```brava
group LogRequest is
    payload: String
end LogRequest

function log_actor(input: Receiver(LogRequest))
    require none
    ensure  none
is
    with file: File = open_file("log.txt")
        try
            while TRUE
                req: LogRequest = receive(input)
                write(file, req.payload)
            end while
        when panic(e: ChannelClosed)
            # senders gone; exit cleanly
            return
        end try
    end with
end log_actor
```

The file handle lives entirely on the actor's stack. Clients hold a
`Sender(LogRequest)`, which is sendable. When all clients drop their
`Sender(LogRequest)` ends, the channel is closed for receiving, `receive` panics `ChannelClosed`, the `try` exits, the
`with` releases the file. Resource cleanup is structural; no
shutdown protocol is required.

This pattern is not new to Brava. It is the architecture every
real-world resource-sharing system already uses — log servers,
connection pools, GUI event loops, hardware drivers. Position C
removes the alternatives and leaves only this one.


## 9. What this costs

**Update methods construct a new instance with copy with changes.** Programmers coming from
Java/C++/Python style "object with mutable state, methods that
mutate it" learn the functional-update idiom. Copy with
changes (`from`) keeps the call site terse, but it is
still a different mental model.

**Hot-loop performance depends on dead-value optimisation.** When a
loop updates a class instance every iteration, the optimiser
recognises the dead-source pattern and emits in-place writes. The
optimisation is well-understood and already in place for collections
(Chapter 03 §4); extending it to class fields is mechanical, but the
programmer pays attention to it in the same way they pay attention
to it for collections. For genuinely performance-critical inner
loops, the idiomatic pattern uses a `mutable` local of a group type,
then constructs the immutable class once at the end. Position C
makes that pattern the only option.

**Stateful libraries are written as actors.** A library that
manages mutable state on behalf of its clients — a cache, a
connection pool, a configuration store — is structured as a task
with a request channel. This adds code at the library boundary
compared to the imperative form, and the structure scales to
multi-task clients without modification.

These costs are paid by every program. They are not optional.


## 10. What this gains

**The headline claim becomes a theorem.** The sentence "shared
mutable state is impossible in Brava" stops being a stated principle
and becomes a structural property of the type system. Every value
visible to two tasks is either immutable or is a `Channel`. There
is no third case, and no program can construct one.

The proof is short. By induction on type structure: a sendable type
contains no `Releasable` component (§5); a non-sendable type cannot
cross a task boundary (§6, §13.1.1); therefore a value that two tasks
both observe is either sendable (immutable, by §4) or is the lone
exempted construct, a channel end `Sender(T)` / `Receiver(T)`. No annotation is required, no
discipline is required, no review is required.

**Whole bug categories disappear.** Data races on shared class
state, torn reads of multi-field updates, lost updates from
read-modify-write sequences, ABA hazards on shared counters,
visibility ordering bugs from missing memory barriers — all of these
require shared mutable state. None of them can occur.

**The safety claims document writes itself.** Claim C5 of [the claims document](../claims.md)
becomes a single positive theorem with five citations into the spec.
Before the audit, the same claim needed a hedge; after it, the hedge is gone.

**The certification story improves.** Brava is not pursuing avionics
qualification. But the *amenability* to future
qualification is materially better when shared mutable state is a
structural impossibility rather than a coding rule. Tools that
analyse Brava code do not need to chase aliasing through @T to
class instances; the structure rules it out.

**The marketing line is honest.** "Brava prevents shared mutable
state by construction" is a sentence that can be defended in front
of the safety community without footnotes. The decision to pursue
Position C, rather than Position A or B, is what makes that sentence
defensible.


## 11. Cross-references

The rules:

- Class field immutability — spec §7.4.1.
- Copy with changes (`from`) — spec §7.4.2 (classes), §4.1.2 (groups).
- Sendable predicate — spec §13.1.1.
- Releasable cross-task rule — spec §13.2.2.

Existing chapters consistent with the position:

- Chapter 03 §3 — "No shared mutable state" was the assertion this
  audit set out to defend.
- Chapter 03 §4 — Dead-value optimisation; covers the performance of
  copy with changes (`from`).
- Chapter 03 §7 — The snapshot pattern; the resource-actor pattern
  (§8) is its concurrent-resource analogue.
- Chapter 10 — Concurrency; the task model assumes the sendable
  predicate.
- Chapter 11 §4 — `Releasable` and `with`; the resource-actor pattern
  (§8) wraps a `with` in a task.
- Chapter 15 §1.4 — Shared mutable state was rejected at the
  language level. Position C operationalises that rejection.
- Chapter 15 §5.4 — Transfer of `Releasable` through channels was
  rejected for separate reasons (ownership transfer through channels).
  Position C subsumes this rejection: a `Releasable` is non-sendable,
  so the question of ownership transfer does not arise.

Falsifier programs for the structural theorem belong with the claim
fixtures in [`verification/tests/core/claims/`](../../verification/tests/core/claims/README.md).


## 12. Reference counting and allocation for certified use

**The problem.** Reference counting fails in four ways: manual counting
errors, leaked cycles, races on shared counts, and unbounded release
pauses. And without a way to forbid heap use after start-up,
`AllocationFailure` can arise in any allocating operation (spec
R-15-CAT-4), which a safety case cannot accept; JPL's Power of Ten
rules, MISRA C and DO-178C practice all impose that restriction, and
Ada expresses it as compiler-enforced restrictions.

**The chosen solution**. Brava's design already
removes the first two failures: the compiler inserts every count
change, and references are immutable, so cycles cannot be built
(§8.6.1). Shared counts are atomic (spec R-00-PERF-3) and release is
bounded per operation (R-00-PERF-4), for every program. A program may
declare the certified no-allocation profile in its manifest (§14.5): it
names a steady-state function; start-up allocates freely, the steady
state allocates nothing, starts no tasks, has no recursion and a
computed, reserved worst-case stack. Bounded collection types, with the
capacity in the type and the storage in the value, replace growth
(§17.1.5); exceeding a capacity is a proof obligation, never a run-time
failure. Ordinary collections stay capacity-free.

**Why.** *One language, several disciplines*: the same language serves
a bare-metal controller and a website; only the manifest decides.
*Static* (the profile) suits certified avionics, medical and rail code:
the whole memory demand is known before the steady state begins, which
is what a safety case needs, at the price of bounded collections and no
recursion in the steady state. *Unrestricted* (the default) is ordinary
programming: allocation failure is rare and recoverable at a task or
request boundary. *Phases* combine them: a game loads each level with
free allocation and plays it in a steady state, since start-up is
everything outside the steady-state function, however often it is
called. The profile is per program, not per package or task, because
freedom from allocation is a property of the reachable call graph,
which only the whole program knows — as for the C-export check
(§16.8.2). A *Budgeted* discipline (a per-task memory budget, after
Erlang's per-process heap limit and Ada's `Storage_Size`, the
allocating task paying for a value until it is released) was designed
and deferred: per-object accounting would be the one substantial
run-time cost; until it returns, separate processes with
operating-system memory limits give the same isolation.
The precedents are Ada's `No_Standard_Allocators_After_Elaboration`,
`No_Recursion`, bounded containers and the Ravenscar task
restrictions; the floor panic sink (§15.8.6) already ran
allocation-free.


## Summary

| Property | Mechanism | Spec |
|---|---|---|
| Class fields immutable after construction | Compile error on field write | §7.4.1 |
| Functional update is terse | Copy with changes (`from`) | §7.4.2, §4.1.2 |
| Releasable confined to owning task | Sendable predicate + `Task.start`/channel checks | §13.1.1, §13.2.2 |
| Channel is the only shared mutable object | Single exemption to the predicate | §13.1.1 |
| Shared counts race-free; release bounded | Atomic counts; deferred, bounded release | §0.4 |
| No allocation after start-up (opt-in) | Certified no-allocation profile; bounded collections | §14.5, §17.1.5 |

The result is a language in which *every value visible to two tasks
is either immutable or is a `Channel`*. This is the strong form of
the safety claim. It is structural, not asserted; mechanical, not
reviewed. The audit's purpose was to make it so.
