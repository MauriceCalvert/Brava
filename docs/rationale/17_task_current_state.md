# 17. Task-current state, not globals

A handful of cross-cutting concerns — the panic sink stack, the
active locale, the per-task default random generator, log routing,
trace spans — are readable from anywhere in a task without being
threaded through every signature. Brava names this mechanism
**task-current state**: a per-task slot table owned by a closed
family of privileged packages.

This chapter explains the shape, how it preserves the C-7
confinement theorem, why the slot list is closed in v1, and what
the migration path looks like if applications later need their own
task-current values.


## 1. Per-task slots, not globals

The slot lives in the task's own runtime structure: reads and writes
touch only the calling task's memory, and `Task.start` / `Task.detach`
snapshot-copy every slot from parent to child before the child's body
runs. The
per-task placement preserves §C-7 of [the claims document](../claims.md) — mutable state
stays confined to one task, the same guarantee `Releasable` already
provides for resources.

Thread-locals are not the same shape. Brava tasks are coroutines
multiplexed onto a small pool of OS threads, so two tasks routinely
share an OS thread; per-thread state would leak across logical
boundaries in either direction. Per-task slots track the logical
context that thread-locals only approximate.


## 2. Parameters are the wrong tool for these concerns

Parameter passing is the right discipline for application-domain
values, where the call site has something to say about the value.
Ambient operational concerns — the panic sink stack, the active
locale, the per-task default RNG — have a different shape:

- Every consumer takes the value, transitively, through every
  intermediate layer. Adding a new cross-cutting concern becomes a
  wide refactor.
- Hot-path reads pay parameter-passing cost. A feature-flag check
  on every loop iteration fans out to every internal function as a
  parameter.
- The vocabulary noise ("here is the locale, here is the locale,
  here is the locale") buries the function's actual job.

Per-task slots keep ambient concerns ambient and reserve parameter
passing for the values where the discipline pays its way.


## 3. The chosen mechanism

A small, closed family of standard packages — `Panic`, `Locale`,
`Random`, `Logging`, `Tracing` — owns one slot of task-current
state each. The slot is **per-task** runtime structure, not a
global; reads and writes touch only the calling task's structure.
At `Task.start` / `Task.detach`, the runtime snapshot-copies every
slot from the parent to the child before the child's body starts.
Subsequent updates in either task are local to that task.

The slot mechanism is provided by two compiler intrinsics
recognised only inside the privileged-package list:

```
function task_slot_get(slot: SlotId) return @T
    is intrinsic "brava.runtime.task_slot_get"
function task_slot_set(slot: SlotId, value: @T)
    is intrinsic "brava.runtime.task_slot_set"
```

A package outside the list cannot call them — same compiler
machinery that rejects `is external` outside a gateway. Slot IDs
are statically assigned per privileged package; cross-slot access
from one privileged package to another is rejected.


## 4. How task-current state preserves the C-7 theorem

Three properties hold simultaneously and together carry §C-7:

1. **Per-task, not per-process.** Two tasks running concurrently
   each see and modify their own slot. The state is task-private
   and needs no synchronisation.
2. **Snapshot at task start.** A child gets its own copy of every
   slot when `Task.start` / `Task.detach` runs; parent and child
   diverge afterwards.
3. **`Releasable` discipline at the user surface.** Where a
   privileged package exposes mutation through a handle (e.g.
   `Panic.register` returning a `SinkHandle`), the handle is
   `Releasable` and must be consumed by `with`. The compiler
   enforces lifetime structurally, closing the "registered and
   forgot" class of bug.

The slot is mutable, but it is mutable only by its owning task —
the same confinement rule the rest of the language already runs on.


## 5. Why the list is closed in v1

The privileged-package list is a small, deliberate commitment. v1
includes:

- **`Panic`** — sink stack (§15.8).
- **`Locale`** — active locale for formatters that respect it
  (date, number, currency).
- **`Random`** — per-task default generator (the `Random` package
  also supports explicit-generator usage; the task-current default
  is the convenience surface).
- **`Logging`** — log sink stack, parallel in shape to `Panic` but
  used during normal operation rather than at the panic boundary.
- **`Tracing`** — span stack for diagnostic context.

Each of these is a service the language runtime owes the program.
Adding a member is a spec change and is treated like adding a
keyword.

User-defined task-current state is *not* available in v1. The
rationale: the list above covers what the language clearly owes
the program; everything beyond it is application composition and
should live in the application's chosen idiom.


## 6. Why the slot list is closed

The closed list keeps two properties intact:

1. **A clear admission rule.** "This is something the runtime owes
   the program" governs membership; every entry maps to a service
   the language itself promises (panic delivery, locale-aware
   formatting, default RNG, log routing, trace spans).
2. **No semantic cross-talk between libraries.** Two libraries that
   both register task-current values would coordinate by convention
   rather than by signature. The slot mechanism is per-package and
   avoids name collisions, but the semantic coupling — "this
   library expects request-context to be set, that library sets it
   differently" — is hard to police once the list is open.

Closing the list at v1 keeps the admission rule sharp while real
applications surface the cases that warrant opening it (§8).


## 7. Authorised resource sharing is the resource-actor pattern

Programs that need task-current state of a kind not covered by the
closed list use the **resource-actor pattern** (Chapter 16 §8): a
single task owns the value, clients communicate by channel. The
pattern is
explicit about what is shared and how, scales to multi-task clients
without modification, and composes with the rest of the language.

§16.10 normatively covers the temptation a gateway author may feel
to hand out paired getter/setter externals over a C `static`
variable: that shape launders a Brava global through `is external`
and §16.10 disallows it. Code review enforces the rule on gateway
authors. Foreign capability remains welcome through the ordinary
gateway boundary; what stays out is the shape that hides
process-global mutable state behind a function pair.


## 8. Migration path to v2

The slot mechanism is forward-compatible with a future
`TaskLocal(T)` user-extension type. The runtime per-task structure
is laid out with room for additional slots that v1 simply does not
allocate; introducing them is a spec amendment plus a public
intrinsic surface, not a breaking change.

`TaskLocal` is reserved as a name in v1 (no user package may use
it) so that the future addition does not collide.

Triggers for opening the mechanism, observed concretely:

1. Real Brava applications exist and the same actor-with-channel
   scaffolding repeats across them — request context, feature
   flags, transaction scope, test fixture override.
2. Code review flags two or more separate gateway packages
   laundering globals through `is external`. This means the
   closed list is being routed around in practice.
3. A library author needs to expose a scoped-override API and
   finds the only available shape forces every caller to pass a
   handle.

Two of those three: open `TaskLocal(T)` with the same `with`-
disciplined surface and the same task-start snapshot semantics as
the privileged five.

None of those three after a year of real use: the closed list was
right and stays.


## 9. The shape of task-current state

- It is a per-task slot table with named API surfaces. The
  privileged packages and their entry points are visible at the
  call site: `Panic.register` is a function call, `Locale.current()`
  is a function call. The slot itself is not threaded through every
  signature; the call into the package is.

- It is a property of the per-task runtime structure. The scheduler
  allocates that structure, but the mechanism is the structure, not
  the scheduler. Single-threaded test environments still have
  task-current state — they just run one task.

- It is a compile-time-fixed list of five privileged packages
  (§5), each chosen because it composes with the rest of the
  language coherently: no contention, no synchronisation, snapshot
  semantics at task start. v1 keeps the surface narrow; §8 records the
  triggers for opening `TaskLocal(T)` to user packages.


## Summary

| Concern | Brava answer |
|---|---|
| Where do cross-cutting values live? | Per-task slots in a closed family of privileged packages. |
| How do they cross task boundaries? | Snapshot copy at `Task.start` / `Task.detach`, divergence afterwards. |
| Who can mutate them? | Only the owning task, via the privileged package's API; never directly. |
| How is lifetime enforced? | `Releasable` `SinkHandle` (or analogue), mandatory `with`. |
| Can users add their own? | Not in v1. Use the resource-actor pattern (Chapter 16 §8). |
| Can they cheat with a gateway? | No (§16.10). Code review enforces it. |
| Can v2 open the mechanism? | Yes. `TaskLocal(T)`, name reserved. |
