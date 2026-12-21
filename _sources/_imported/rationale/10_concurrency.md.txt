# 10. Concurrency

Brava's concurrency model is built on three load-bearing ideas from
Chapter 03: all shared state is immutable, mutable scratch work is
confined to a single function, and values sent between tasks are plain
immutable values. What remains is choosing *how* tasks start, stop,
communicate, and handle each other's failures. Brava's answer is a
small set of primitives — typed channels, a library-only `Task` API
(no `spawn` keyword) with scope-bound task lifetimes, asynchronous
preemption for cancel, and receive-only `select` with timeout — each
chosen so that every concurrent program is structurally free of the
failure modes that lock-based systems accumulate.


## 1. Typed channels

**The problem.** Channels are the communication primitive for
concurrent tasks. They must be typed — an untyped message queue makes
every receive a cast — and their lifecycle must be defined: what
happens when one side disappears while the other is still working?

**The chosen solution.** A channel is a typed pipe defined in the
`Concurrent` package. `channel()` creates one and returns its two
ends, send end first: a `Sender(T)` and a `Receiver(T)`, distributed
by role.

```brava
use Concurrent

readings_out: Sender(TelemetrySample), readings_in: Receiver(TelemetrySample) =
    channel(capacity = 1024)

# The producer sends.
function producer(output: Sender(TelemetrySample))
    require none
    ensure  none
is
    while TRUE
        sample: TelemetrySample = read_sensor()
        send(output, sample)
    end while
end producer

# The consumer receives.
function consumer(input: Receiver(TelemetrySample))
    require none
    ensure  none
is
    while TRUE
        sample: TelemetrySample = receive(input)
        persist(sample)
    end while
end consumer

Task.detach(scope, producer, readings_out)
Task.detach(scope, consumer, readings_in)
```

A channel's element type must be **sendable** (§13.1.1): no
`Releasable` anywhere in it, transitively. The predicate is structural
and compiler-computed — no annotation — and it is what makes §C-7
hold: every value visible to two tasks is either immutable or a
channel.

**Why two ends.** Splitting the channel into two capability types —
`Sender(T)` and `Receiver(T)` — lets every signature state its role:
a function that takes a `Sender(T)` only publishes, and a function
that takes a `Receiver(T)` only consumes. The split also gives each
side its own reference count, so the channel closes from exactly the
side whose last end was dropped. The cost is one destructuring
declaration at each creation site.

**Lifecycle.** Each channel end is reference-counted. When the last
`Receiver(T)` is dropped, the channel is closed for sending; when the
last `Sender(T)` is dropped, it is closed for receiving (§13.8).
A `send` that would block forever — every receiver gone and the buffer
full or unbounded — panics `ChannelClosed`; a `receive` on an empty
channel whose senders are all gone panics likewise, after draining any
buffered data. Producers and consumers that expect the other end to
disappear wrap their loop in a `try` and treat `ChannelClosed` as
clean shutdown.

**Bounded channels.** `channel(capacity = N)` creates a channel with
capacity N for back-pressure. `send` blocks when full; `receive`
blocks when empty.

**try_send and try_receive.** Non-blocking variants: `try_send`
returns a Boolean (FALSE when full, never blocks); `try_receive`
returns `@T` — the value if one is available, NONE if the channel is
empty. Drop-on-full and poll-then-consume patterns are built from
them.


## 2. Task launch is a library call, not a keyword

**The problem.** Go's `go f(x)` launches a goroutine with a dedicated
keyword. Ada's `task` is a block-style declaration. Erlang's
`spawn/1` takes a closure. Each syntax implies a different model — Go
implies fire-and-forget, Ada implies a structured unit with its own
lifetime, Erlang implies a first-class reified task.

**The chosen solution.** Concurrency is provided by the `Task`
package — ordinary functions, no special syntax, no `spawn` keyword
(§13.2). `Task.start` and `Task.detach` take the parent scope, the
function to run, and its arguments:

```brava
Task.detach(scope, read_sensor, 1, telemetry_channel)
Task.detach(scope, process_orders, orders, receipts)
```

`Task.start` returns a `Task(T)` handle for later `join`;
`Task.detach` returns nothing — use it when the result does not
matter:

```brava
report_task: Task(Report) = Task.start(scope, generate_report, data)
```

A block-bodied launch form is not provided. Blocks capture the
enclosing scope implicitly and would re-introduce the lambda semantics
Brava deliberately avoids (Chapter 05). A function name plus explicit
arguments makes the task's starting behaviour visible at the launch
site, and each argument is checked for sendability (§13.1.1) like any
other function argument.

**Why.** The call-shaped launch makes two things visible that a block
form would hide: the exact function that will run, and the exact
values it will receive as arguments. This is the same logic that
produced named functions everywhere (Chapter 05 §1) — when control
flow runs somewhere else, the data it uses must be at the dispatch
site. And a library API needs no grammar: removing the `spawn` keyword
removed a statement form, a reserved word, and a special case in every
tool that walks the syntax tree.


## 3. Task scopes, Task(T), and join

**The problem.** A task that produces a result — a computation, a
database query, a file fetch — needs a way to return that result to
its originator. Go uses a channel-as-Promise idiom. Ada uses
`accept`/entry calls. Java uses `Future<T>`. And whatever the answer,
a task that is never collected must not leak: an unjoined, undying
task is the concurrency analogue of an unreleased file handle.

**The chosen solution.** Every task lives in a `TaskScope`; there are
no scopeless tasks (§13.2). `Task.scope()` returns a `Releasable`
scope bound to a `with` block; when the scope is released — normal
exit, early return, or panic — every task still running in it is
killed and its unwind awaited. Within a scope, `Task.start` of a
function returning T produces a `Task(T)`, and `Task.join` blocks
until the task completes:

```brava
function render_frame(scene: Scene) return Frame
    require none
    ensure  none
is
    ...
end render_frame

with scope: TaskScope = Task.scope()
    # Launch
    frame_task: Task(Frame) = Task.start(scope, render_frame, current_scene)
    ...
    # Collect: join returns the result, or re-raises the task's panic
    frame: Frame = Task.join(frame_task)
    present(frame)
end with
```

`Task.join_all(tasks)` collects a homogeneous fleet in order;
`Task.is_complete(t)` polls without blocking.

**Bounded waits.** `join` itself takes no timeout — the scope already
bounds every child's lifetime, so an unbounded join cannot outlive its
`with` block's failure paths. When a result is wanted *within a
budget*, the idiom is a channel plus `select … when timeout` and an
explicit kill (§13.3.2):

```brava
function compute_or_timeout(budget: Duration) return Result
    require none
    ensure  none
is
    with root: TaskScope = Task.scope()
        results_out: Sender(Result), results: Receiver(Result) = channel()
        worker: Task() = Task.start(root, run_computation, results_out)
        select
            when finished: Result = receive(results)
                return finished
            when timeout(budget)
                Task.kill(worker)
                return Result.TimedOut
        end select
    end with
end compute_or_timeout
```

An earlier design made `join` carry a mandatory timeout parameter at
every call site. It was dropped when scopes arrived: the deadlock
damage a forgotten timeout was guarding against is now bounded by the
scope (a hung child is killed when the scope exits), and the
select-with-timeout form expresses the bounded wait where one is
genuinely wanted, with the timeout policy next to the recovery code.

**Task(T) semantics.** A task that completes normally delivers its
return value through `join`; a task that panicked has the panic
re-raised in the joiner, where the joiner's `try` blocks can catch it.
`Task(T)` is a plain value, not Releasable — dropping it on the floor
is legal, because the scope owns the lifecycle, not the handle. (An
earlier proposal made `Task(T)` Releasable; it conflicted with
`List(Task(T))` and was abandoned in favour of scope-owned cleanup.)
Joining the same task twice violates `join`'s precondition: a task is
joined at most once.


## 4. panic_to: structural propagation

**The problem.** A task that panics terminates. When the joiner later
calls `join`, the panic is re-raised there. But if the task is
fire-and-forget and never joined, the panic would disappear. For
unrecoverable failures (a worker's invariant violated, a database
connection closed unexpectedly), silent loss is unacceptable.

**The chosen solution.** `Task.start` and `Task.detach` accept an
optional named parameter `panic_to: Sender(PanicRecord)` (§13.2.4).
When the spawned task's panic reaches its boundary, the runtime walks
the task's sink stack (§15.8) and then sends the `PanicRecord` on the
channel — unless a sink returned `StopSuppressPropagation`. The
monitoring task receives panic records from many tasks through one
channel and decides the policy (restart, log-and-continue, escalate,
shut down):

```brava
with root: TaskScope = Task.scope()
    errors_out: Sender(PanicRecord), errors: Receiver(PanicRecord) =
        channel(capacity = 16)

    Task.detach(root, read_sensor, 1, telemetry, panic_to = errors_out)
    Task.detach(root, read_sensor, 2, telemetry, panic_to = errors_out)
    Task.detach(root, read_sensor, 3, telemetry, panic_to = errors_out)

    # Supervisor loop
    while TRUE
        select
            when record: PanicRecord = receive(errors)
                log(f"task panicked: {record.info.source}:{record.info.line}")
                restart_sensor(record)
            when stop_signal: StopSignal = receive(shutdown)
                return
        end select
    end while
end with
```

If `panic_to` is omitted, the record is discarded after the sink
walk — the floor sink has already delivered the diagnostic. The
runtime does not filter `TaskCancelled` records; a parent that kills
its own children pattern-matches and drops them.

**Why.** Erlang's link/monitor is the acknowledged right answer for
"what happens when a task dies". `panic_to` is a typed-channel
version: same idea (the supervisor is notified), typed by
`PanicRecord`, and built from the same channel primitive already in
use. No new mechanism.

The supervisor task is an ordinary Brava task reading from a channel.
It can apply any policy the programmer wants. There is no
supervisor-tree framework built into the language — supervision
policies vary too much by domain.


## 5. Cancellation: async preemption

Cancelling a running task — because its scope is exiting, because
its parent panicked, because a supervisor decided so — is handled
by asynchronous preemption rather than cooperative polling. The
runtime delivers a `TaskCancelled` panic at the next safe point
in the target task (§13.5); the panic unwinds normally, every `with`
block releases its resource, every active `release` runs.

The user-facing surface is `Task.scope()` (returning a `Releasable`
`TaskScope` that binds the lifetime of started children to a
syntactic block) and `Task.kill(handle)` for explicit cancel of a
specific task — idempotent and asynchronous. `CancelToken` is
**not** a Brava feature; there is no polling, no `.check()` call,
no token threading.

```brava
with scope: TaskScope = Task.scope()
    Task.detach(scope, reader, raw_input, parsed)
    Task.detach(scope, processor, parsed, output)
    # if the main work returns or panics, both children are killed
    # and unwound before scope is released
    coordinate(...)
end with
```

This is safe in Brava because §C-7 (no shared mutable state visible
to two tasks) eliminates the corruption objection that makes async
preemption dangerous in most languages, and because LLVM stack maps
keep local invariants intact at safe points. The full design
rationale is in Chapter 20.


## 6. select is receive-only

**The problem.** Go's `select` handles both sends and receives on
channels with arbitrary multiplexing. This is powerful but complicates
the semantics: what happens when several sends are ready simultaneously?
What about when send-on-full and receive-on-empty cases appear
together? Programmers regularly report subtle bugs in Go select
statements that do both.

**The chosen solution.** Brava's `select` handles receives and
timeout, not sends (§13.3). A task that needs to send on one of
several channels uses `try_send` in a loop or sends unconditionally.

```brava
select
    when reading: Reading = receive(meter_channel)
        process_reading(reading)
    when command: Command = receive(control_channel)
        handle_control(command)
    when stop_signal: StopSignal = receive(shutdown_channel)
        return
end select
```

A select with no clauses ready blocks until one becomes ready; when
several channels are ready at once, the runtime picks one at random
(uniform pseudo-random), so no channel is systematically starved. A
`when timeout(d)` clause — at most one per select — bounds the wait:

```brava
select
    when reading: Reading = receive(meter_channel)
        process_reading(reading)
    when timeout(milliseconds(100))
        do_background_work()
end select
```

There is no `default` clause; a non-blocking poll is `try_receive`
(or `has_value` before the select, the idiom for priority channels —
§13.3.1).

**Why receive-only.** A send targets one specific destination;
wanting to "send on one of several" is almost always a design smell —
the real question is which destination applies, which is a
conditional, not a multiplex. The rare genuine case (a load-balancer
choosing among worker channels) uses `try_send` in a loop. Removing
send cases eliminates a family of subtle bugs and simplifies the
grammar.


## 7. Tasks and purity

A task's function body is pure or impure by the same rules as any
other function (§0.2). A pure function running in a started task is
still pure — its observable behaviour is a return value delivered via
`Task.join` (or a panic via `panic_to`). An impure function running
in a task is impure; it reaches the outside world through gateway
calls.

Channel operations are themselves impure: the `Concurrent` and `Task`
packages are built on the Threading gateway (§13.9), so a function
that calls `send` or `receive` is impure by the ordinary call-graph
rule, exactly like a function that reads a file. The values the
channel carries remain plain immutable Brava values.

**Why this matters.** Concurrency adds no new purity machinery. The
analysis is the same call-graph walk as everywhere else: the
computation stays pure, the communication edges are impure, and the
compiler's reasoning about parallelisation, memoisation, and ordering
of the pure parts is unchanged whether they run directly or inside a
task.


## 8. Observer pattern via channels

The observer / subscriber pattern (one publisher, many subscribers) is
expressed through channels, not cyclic references (Chapter 04 §10).

```brava
class Publisher(T) is
public
    function publisher() return Publisher(T)
        require none
        ensure  none
    is
        return Publisher(subscribers = List())
    end publisher

    function subscribe(p: Publisher(T),
                       s: Sender(T)) return Publisher(T)
        require none
        ensure  none
    is
        return Publisher(p, subscribers = p.subscribers & List(s))
    end subscribe

    function publish(p: Publisher(T), event: T)
        require none
        ensure  none
    is
        for s in p.subscribers
            if not try_send(s, event)
                # channel full: slow subscriber; policy at call site
            end if
        end for
    end publish
private
    subscribers: List(Sender(T))
end Publisher
```

A subscriber creates its own channel, hands the `Sender(T)` end to the
Publisher via `subscribe`, and consumes from the `Receiver(T)` end in
its own task. Unsubscription drops the subscriber's `Receiver(T)`; the
channel is then closed for sending (§13.8), and the Publisher prunes explicitly or wraps
its sends in a `try` that treats `ChannelClosed` as an
unsubscription.

**Why.** The observer pattern is event dispatch. Channels are Brava's
event-dispatch primitive. There is no "observer" built-in because
everything it needs (publish-subscribe fan-out, back-pressure policy,
typed events, clean unsubscription) is already in channels.


## 9. Concurrency is tasks, channels, and `select`

**The problem.** Many modern languages layer an async/await syntax on
top of threads to make non-blocking I/O compositional. The mechanism
works but has two downsides: it creates two colours of function (async
and non-async) that do not mix freely, and it requires the compiler
and runtime to implement coroutine-style suspension separately from
tasks.

**The chosen solution.** Brava's concurrency surface is three
primitives: tasks, channels, and `select`.

A blocking call (gateway read, channel receive, I/O) in a task blocks
only that task. Other tasks continue. The runtime multiplexes many
tasks onto a pool of OS threads with a preemptive work-stealing
scheduler (§13.10); a task blocked on a channel, `sleep`, or `select`
is parked by the runtime without holding a thread. Composition uses
channels: one task produces, another consumes, a third multiplexes.

**Why.** Tasks plus channels give a single mechanism for every
concurrency pattern: producer/consumer, fan-in, fan-out, request/
response, supervised workers. Every function — pure or impure, blocking
or not — composes the same way inside a task. The infrastructure is
already required by Brava's target domains (sensor readers, renderers,
supervisors), so one surface covers both I/O composition and
parallelism.


## 10. Channels are the coordination primitive

**The problem.** Mutex-based concurrency is the default in most
systems languages. The argument for it: locks are the only primitive
flexible enough to express every coordination pattern, especially
atomic updates that span multiple resources. The argument against:
every codebase that uses locks accumulates the same family of bugs —
forgotten unlocks, ordering violations causing deadlock, races from
forgotten locks, and "I thought this was protected" omissions
invisible at the call site.

**The chosen solution.** Channels are the coordination primitive
across tasks. Every value visible to two tasks is either immutable or
carried by a channel (§C-7).

**Where locks survive — outside the language.** Three cases need real
locks at the implementation level:

- **Runtime internals.** Channel queues, reference-count updates on
  objects crossing tasks, and the scheduler's run queue all need
  atomics or locks. Brava hides them; it cannot eliminate them.
  Channels cannot be implemented with channels.
- **Shared memory with a non-Brava peer.** A Brava program
  participating in a posix-shm protocol with a C process that uses a
  futex must speak that protocol. The lock lives in the gateway.
- **Device rings and DMA.** A CPU and a peripheral sharing a
  descriptor ring need memory barriers and atomic instructions. The
  peripheral is not going to `select` on a channel.

The common thread: locks become unavoidable exactly when Brava is
talking to something that is not a Brava task. Inside the language,
channels suffice.

**Atomic multi-resource updates.** When two pieces of state must
change together atomically, the actor owning that pair is the natural
single owner — the pair is state inside one task, and the update is a
local operation. Coordinated atomic update and single decision-maker
are isomorphic: every coordination scheme (mutex with lock ordering,
2PC coordinator, Raft leader, actor) makes some party the decider for
the duration of the update. Brava names the owner up front in the task
structure; lock-based code lets the owner emerge implicitly at runtime.

**Performance.** A well-tuned channel round-trip is in the
few-hundred-nanosecond range — same-thread handoff via the M:N
scheduler around 100–300 ns, cross-thread lock-free queue 200–500 ns.
Compared with an uncontended two-mutex sequence (~50–100 ns total)
that is roughly 3–5× slower, not a decision-driving difference. Under
contention the comparison inverts: a single-owner actor serialises
naturally with one shared cache line built for the access pattern,
while mutex contention causes cache-line ping-pong, lock convoys, and
adversarial scheduler interactions. Throughput often holds where
mutex-based code collapses.

**The hygiene framing.** Locks and channels have the same expressive
power. The difference is whether the single-owner role is explicit in
the source (channels — named in the type system, message flow
visible) or implicit at runtime (locks — whoever currently holds them,
invisible at the call site). Brava picks explicit. The cost is that
the owner must be named up front. The benefit is that the bad version
— two parties mutating shared state without naming who arbitrates —
is not expressible, not merely discouraged.


## 11. Deadlock and liveness

Scope-bound lifetimes and timeouts bound deadlock damage at runtime.
A hung child cannot outlive its `TaskScope` — scope release kills it
(§13.5). `select … when timeout` bounds the wait inside a loop.
`try_send` / `try_receive` let tasks react to channel state without
blocking, and `ChannelClosed` panics turn wait-forever-on-a-dead-peer
into a defined outcome (§13.8). Static liveness is model-checker
territory — session types and linear channel types are sound but
require additional type-system machinery the language does not
adopt. Brava's position is that scope-bound lifetimes, runtime
timeouts, and asynchronous kill give adequate practical safety for
the target domains.


## 12. Priority inversion: honesty, not prevention

Priority inversion — a high-priority task blocked on a low-priority
task — is a real-time systems concern. The inversion cases that arise
in Brava are:

- **Channel contention.** A high-priority task waiting on
  `receive(input)` where a low-priority producer is slow. The
  solution is bounded channels and drop-on-full policy (§1).
- **Gateway contention.** A high-priority task whose gateway call
  (file I/O, network) is queued behind a low-priority task's gateway
  call. The gateway's own scheduler (OS-level) determines the
  behaviour. Brava does not hide this; the scheduler choice is
  visible at the gateway signature.

Brava's position is honesty about what the runtime controls and what
it does not. There is no claim to be a hard-real-time language.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Channels | Channel ends `Sender(T)` / `Receiver(T)`, created as a pair by `channel()` / `channel(capacity = N)` | §13.1 |
| Task launch | `Task.start(scope, f, args)` / `Task.detach(scope, f, args)` | §13.2 |
| Task result | `Task(T)`; `Task.join(t)`, `Task.join_all(ts)` | §13.2.3 |
| Panic propagation | `panic_to = Sender(PanicRecord)` on start/detach | §13.2.4 |
| Cancellation | Async preemption; `Task.scope` + `Task.kill` (Chapter 20) | §13.5 |
| Multiplexing | `select` with receive clauses + `when timeout(d)` | §13.3 |
| Observer / pub-sub | Publisher class over channels | §13, Chapter 04 |

## Addendum: scope release discards the children's output

Releasing a `TaskScope` cancels every unjoined child as of the release, and what
such a child sends is unobservable afterwards. The alternative, delivering whatever
the child managed to send before the kill landed, makes the result depend on the
schedule. Dropping the child's channel ends and discarding values only those
children sent gives one outcome on every schedule: surviving ends see
`ChannelClosed`. A program that wants a child's result joins it before `end with`
(R-13-SCOPE-5).
