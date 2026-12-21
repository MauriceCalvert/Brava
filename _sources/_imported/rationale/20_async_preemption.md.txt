# 20. Async preemption and task lifetime

A spawned task that needs to stop — because its scope is exiting,
because its parent panicked, because a supervisor decided so — must
stop *cleanly*. State the task owns gets unwound, every `with` block
releases its resource, every `release` runs in reverse acquisition
order. The question is how the runtime gets control of a task that
is currently running, so that this clean unwind can begin.

This chapter is the design rationale for Brava's answer: stack-map-
based asynchronous preemption, with `TaskScope` as the structural
surface and `Task.kill(handle)` as the explicit primitive. It
supersedes the cooperative-cancel discussion in Chapter 10 §5.


## 1. The problem

A task running on a worker thread is, from the scheduler's point of
view, *not in scheduler hands*. The work-stealing scheduler reclaims
control when a task yields, blocks on a channel, sleeps, returns, or
panics. None of these happen on demand. A task in the middle of a
function body is burning cycles on a core; if a supervisor or parent
scope decides "this task should stop now", the runtime cannot just
take it off the core.

So the question reduces to: how does the runtime get control of a
*running* task at a time of its own choosing?

Every M:N scheduler in every language faces exactly this question.
Goroutines, Erlang processes, async tasks, coroutines — all of them
need a way to interrupt running code. The choices available are
narrow.


## 2. What other languages do

**Cooperative polling.** The task calls `Cancellation.check()` (or
its equivalent — `context.Done()`, `Token.IsCancellationRequested`,
`Thread.interrupted()`) periodically. The runtime sets a flag; the
task notices on its next check; the task then does whatever cleanup
it deems appropriate.

This is the path of least implementation effort. It is also the
path of most user effort: every long-running loop, every CPU-bound
function, every recursive descent has to be threaded with explicit
checks. Forgetting a check makes a task uncancellable. Threading
checks through library code that doesn't know about cancellation
requires wrapping or rewriting it.

**Structured concurrency.** Trio, Kotlin coroutines, Java's
structured-concurrency JEP, Swift's Task tree. Tasks have parent-
child relationships; when a parent ends, children end. The cleanup
mechanism beneath is still some form of cancellation (usually
cooperative), but the *surface* is a syntactic scope that owns its
children. This makes lifetime reasoning local — you don't need to
trace `CancelToken` plumbing through a programme; the scope
encloses everything that lives no longer than it does.

**Signal-based async preemption.** Go's runtime since 1.14. The
runtime sends a signal to the worker thread; the signal handler
inspects the saved program counter; if the PC is at a *safe point*
(not inside an allocator, not inside the GC barrier, not inside an
external call), the handler swaps the task off the worker. Otherwise
the signal effectively stays pending until a safe point is reached,
which is sub-millisecond in practice.

This requires the compiler to generate stack maps — tables saying,
for each PC in the binary, whether the runtime invariants are
intact at that point and where the live values are. Stack maps are
heavy machinery to introduce *just* for cancellation; they pay for
themselves only when also used for GC, RC, or other runtime tasks.

**OS thread kill.** `pthread_cancel`, `TerminateThread`. Genuinely
unsafe in any language with a managed runtime — the thread might be
inside `malloc`, inside the allocator's bookkeeping, inside a libc
function holding a lock. Documented as a last resort across every
platform. Off the table for a high-integrity language.

**Erlang's process model.** Each task is its own OS-isolated unit
with its own heap. Killing a process is safe because the process
shares nothing with anyone. This is the most correct answer, and it
costs a separate runtime — Erlang/OTP has decades of work behind
making it efficient. Not a path open to a one-person language
project.


## 3. Stack-map-based async preemption is Brava's model

Three properties make stack-map-based preemption the right fit.

**The infrastructure is already paid for.** The LLVM backend emits
stack maps regardless — RC uses them to know which slots hold
reference-counted values at each safe point. Stack-map-based
preemption rides on machinery the runtime needs anyway, so the
incremental cost is zero.

**Brava's task isolation makes asynchronous interruption safe.**
Claim §C-7 of [the claims document](../claims.md) states the property formally: every value
visible to two tasks is either immutable or a Channel. Interrupting
a task mid-step leaves no shared state half-modified, because there
is no shared mutable state to corrupt. The unwinder runs on values
the interrupted task owns alone.

**The user surface stays clean.** Cancellation is a runtime
decision delivered at the next safe point; nothing appears in
ordinary function signatures. Authoring a cancellable function is
the same as authoring any other function.

Cooperative polling — a `CancelToken` threaded through every
signature, `.check()` called periodically, taking a token treated
as a contract to honour it — is the alternative the runtimes
without §C-7 reach for. Chapter 15 §7.2 records the design that
was considered for Brava and the reasoning for not adopting it.


## 4. The chosen solution

**Mechanism: stack-map-based asynchronous preemption.**

A `Task.kill(handle)` call (or a parent-scope exit, or a supervisor
decision) sets a flag in the target task's runtime structure and
sends a signal to the worker thread currently running it. The
signal handler — a small Hardware-only-signature C-export shim per
platform — looks at the worker's saved program counter, consults
the compiler-emitted stack map, and decides:

- If the PC is at a safe point: rewrite the saved PC to a cancel
  trampoline. When the kernel restores the worker's context, it
  resumes inside the trampoline, which injects a `TaskCancelled`
  panic. The panic unwinds normally — every `with` releases its
  resource, every active `release` runs, sinks deliver the panic
  record to whatever bound receivers exist.
- If the PC is not at a safe point: the signal effectively stays
  pending. The worker continues briefly until it reaches the next
  safe point — function entry, loop back-edge, allocation site,
  channel operation, gateway boundary. Safe points are dense
  (microsecond-level granularity in practice). When one is
  reached, the trampoline runs.

The user-facing surface:

```brava
# Structural lifetime: children die when scope exits.
with scope: TaskScope = Task.scope()
    Task.detach(scope, reader, input_rx, parsed_tx)
    Task.detach(scope, processor, parsed_rx, output_tx)
    Task.detach(scope, writer, output_rx)

    # main work; if this returns or panics, all three children
    # are killed and unwound before scope is released
    coordinate(...)
end with

# Explicit kill of a specific task: supervisor pattern.
function supervisor(panics: Receiver(PanicRecord),
                    workers: List(Task()))
    require none
    ensure  none
is
    while TRUE
        record: PanicRecord = receive(panics)
        if is_fatal(record.payload)
            for w in workers
                Task.kill(w)         # inject TaskCancelled at next safe point
            end for
            return
        end if
    end while
end supervisor
```

Cancellation is the runtime's job. `TaskScope` (Releasable) binds
child lifetimes; `Task.kill(handle)` cancels a specific task; the runtime
delivers `TaskCancelled` at the next safe point and the panic
unwinds through `with` releases and `release` clauses normally.
Chapter 15 §7.2 records the `CancelToken` design that this surface
replaces.


## 5. Why this is safe in Brava specifically

The general objection to async preemption — *it can leave state
half-modified* — has two halves: state shared between tasks, and
state local to the killed task.

**Shared state.** §C-7. There is none. Every value visible to two
tasks is immutable or a Channel. Channels remain valid after the
killing — they are RC'd, the kill drops one reference, the channel
either continues with remaining senders/receivers or closes
cleanly. No half-modified shared anything is possible.

**Local state.** Stack maps make local state intact at safe points
by construction. The compiler emits a safe point only at locations
where the RC system, the allocator, and any other runtime
invariants are consistent. The kernel restores a saved context that
*is* a safe point; the trampoline runs from there; the unwind
follows the same path a panic anywhere else would follow. Every
`with` block's release runs. Every active loan of a Releasable
returns. The killed task's frames disappear cleanly.

The combination eliminates the corruption objection. Async
preemption is safe in Brava because Brava has paid the structural
costs that make it safe — and those costs were paid for other
reasons (purity claims, RC support, gateway isolation), not for
preemption.

This is recorded in [the claims document](../claims.md) as a coupling: any future
relaxation of §C-7 must reconsider task kill. If shared mutable
state ever returns to Brava — it won't, but if it did — the
async-preemption discipline would need revisiting too.


## 6. The IBM 370 lineage

The mechanism is not new. The IBM 370 supervisor in the 1970s and
1980s preempted user tasks by exactly this technique: timer
interrupt, hardware saves PSW and GPRs to a fixed area, supervisor
inspects, supervisor *modifies* the saved PSW to point at cleanup
code, supervisor resumes. The user task wakes up running the
cleanup routine, oblivious that anything happened. ABEND processing
worked this way; so did time-slice termination of overrunning jobs.

Modern operating systems give user-mode runtimes the same
primitive. Linux delivers a signal with a `ucontext_t` containing
the full saved register file including the instruction pointer;
modify `uc_mcontext.gregs[REG_RIP]` in the signal handler, return
from the handler, the kernel restores the modified context.
Windows: `SuspendThread` + `GetThreadContext` + edit `CONTEXT.Rip`
+ `SetThreadContext` + `ResumeThread`. The mechanism is identical
to what the 370 supervisor used; it is documented standard OS
material.

The only piece that is genuinely modern is the *stack map* — a
compiler-generated table saying "if PC is here, runtime invariants
are intact". The 370 supervisor didn't need this because user code
wasn't running an RC or GC discipline that could be mid-update.
LLVM's `gc.statepoint` infrastructure produces the maps as a side
effect of the support already needed for managed runtime values.

Recording the lineage is not nostalgia. It is a reminder that
async preemption is well-understood territory, not exotic
research. The objection that it is "scary" or "complex" is mostly
unfamiliarity with the mechanism. Three generations of operating
systems have used it; it is what every modern M:N scheduler ends
up doing once cooperative polling stops scaling.


## 7. TaskScope as the primary surface

Although `Task.kill(handle)` is the underlying primitive, the surface
most user code touches is `TaskScope`. A task scope is a
`Releasable` value bound to a `with` block. Every task started with
the scope as its `parent` argument becomes a child of that scope.

```brava
with scope: TaskScope = Task.scope()
    Task.detach(scope, work_a)
    Task.detach(scope, work_b)
    # normal exit: scope is released, which kills any
    # still-running children and waits for their unwinds
end with

with scope: TaskScope = Task.scope()
    Task.detach(scope, might_take_forever)
    if user_pressed_cancel()
        return                            # early exit also kills children
    end if
    ...
end with
```

`TaskScope`'s `release()` function:

1. Issues `kill` to every child task that is still running.
2. Waits for all children to finish unwinding.
3. Returns when every child's frames have been cleaned up.

This composes with `with`: a panic in the scope body unwinds
through the `with`, which releases the scope, which kills children
and waits for their cleanup before propagating the panic upwards.
Lifetime is structural and visible in source.

**Why structural surface matters.** A surface that can only be used
correctly through a syntactic shape is a surface programmers use
correctly. `with scope: TaskScope = Task.scope()` makes "these tasks live no
longer than this block" the obvious thing to write. Compare to ad-hoc
supervisor plumbing where lifetime is the programmer's problem and
mistakes manifest as orphaned tasks or premature kills.

`TaskScope` is a Brava-native version of Trio's `nursery` and
Kotlin's `coroutineScope`. Same shape, different mechanism beneath
(preemption rather than cooperative cancellation), same user
ergonomics.


## 8. TaskCancelled is a panic

The cleanup invoked by `kill` is mechanically the same as any other
panic. The injected payload is `TaskCancelled`, a new entry in the
closed §15.6 catalogue.

This means:

- A task can `try ... when panic(e: TaskCancelled)` to do last-rites
  work — flush a buffer, log a message, send a "stopping" notice on
  a channel — before propagating. This is a feature, not a bug;
  some tasks have legitimate cleanup that must run between "stop
  signalled" and "task gone".
- A task that catches `TaskCancelled` and *doesn't* return is a
  bug. The runtime treats failure to actually exit after a
  reasonable grace period (TBD; manifest-configurable) as a hard
  error, escalating to OS thread kill — the only place such a kill
  is allowed.
- `TaskCancelled` shows up in inferred panic unions for `try` blocks
  in cancellable code. Programmers see in the type system that a
  given `try` block might receive a cancellation.

The unification with the panic system means cancellation reuses
machinery already shipped: `with`/release, sinks, panic_to,
inference. No parallel "interruption" path.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Cancel a task | `Task.kill(handle)` — explicit | §13.2, §13.5 |
| Cancel many tasks | `TaskScope`'s `release()` — structural | §13.2 |
| Mechanism beneath | Stack-map-based async preemption | — |
| Delivery to running code | Signal handler rewrites saved PC at next safe point | — |
| Unwind | `TaskCancelled` panic — same machinery as any panic | §15.6 |
| Last-rites work | `try ... when panic(e: TaskCancelled)` | §15 |
| Sharing safety | Relies on §C-7 (no shared mutable state) | [claims](../claims.md) §C-7 |
| What was removed | `CancelToken`, polling, `.check()` calls | — |
