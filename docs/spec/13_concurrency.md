# 13. Concurrency

*Normative specification. For design rationale, see [`rationale/10_concurrency.md`](../rationale/10_concurrency.md) and [`rationale/20_async_preemption.md`](../rationale/20_async_preemption.md).*

## 13.0 Concurrency and Core

Core is single-task. A program that starts no task has one order of
execution, and its outcome follows from its entry arguments and from the
values its impure leaves return to it (§0.2.1). Concurrency stands on the
gateway side of the library: tasks are scheduled by the runtime or by the
operating system (§13.10), and the schedule is information that reaches a
program from outside it (R-00-PURITY-2). The packages of this chapter are
gateway tier (§0.2.2), built on the `Threading` gateway (§13.9).

*Status note (2026-12-13).* The text of this section is implemented: the
fixtures of R-13-DET-1 and R-13-DET-2 no longer claim that `Task` and
`Channel` are Core or that a program without `Concurrent` has one result on
every schedule (the three `permuted_schedules` runs stay as scheduler
regression tests under `--sched-seed`), the ownership of single-holder ends,
the shared ends, the `Concurrent` gate on `select` and the `Deadlock` panic
follow it, and the checker classes every task and channel operation impure.
The compiler computes no tier yet: when it does,
`Task`, `Channel` and `Concurrent` compute gateway tier, and no task or
channel operation becomes a compiler-provided Core operation (R-00-TIER-4).

<!-- R-13-DET-1, structural -->
Concurrency is provided by three packages, all of the gateway tier:

| Package | Provides |
|---|---|
| `Task` | `scope`, `start`, `detach`, `join`, `join_all`; release of a `TaskScope` (R-13-SCOPE-3) |
| `Channel` | `Sender(T)`, `Receiver(T)`, `channel()`, blocking `send` and `receive` on single-holder ends (R-13-DET-3) |
| `Concurrent` | `try_send`, `try_receive`, `select` and its `timeout` branch, shared channel ends, `CancelToken`, `kill`, `is_complete`, `panic_to`, remote links |

<!-- R-13-DET-2, normal -->
**Tasks interact through arguments, results and channels.** A task's
arguments are sendable values (§13.1.1), its result is its return value,
and `join` re-raises the panic of the task it joins. Tasks share no mutable
state: arguments, results and channels are the paths of information
between two tasks, so a value held by one task changes only by that task's
own statements.

**The schedule is input.** The order in which tasks run is chosen by the
scheduler (§13.10), and a program with tasks receives it. Beside the
operations of `Concurrent`, each of which observes or imposes a moment
(R-13-DET-5), it arrives in these ways:

1. the release of a scope cancels each child still running by injecting
   `TaskCancelled` at the child's next safe point (R-13-SCOPE-3,
   R-13-KILL-1), and the child may catch it (R-13-KILL-4): whether a child
   was cancelled, and where, is the schedule's choice;
2. a child's own panic walks the sinks in the child before any `join`
   (R-13-TCS-3, R-15-TERM-1), at a moment the schedule chooses;
3. `StackExhausted` and `AllocationFailure` strike the task that meets the
   limit (R-00-PURITY-7), and with several tasks the interleaving decides
   which one that is;
4. each task makes its calls to the other impure leaves (a write to the
   console, a reading of the clock) in its own program order, and the
   order between the calls of two tasks is the schedule's.

The operations of `Task`, `Channel` and `Concurrent` are therefore
**impure leaves** of the purity analysis (R-00-PURITY-1): each leaves
something behind besides its outcome (a task started, a message placed on
or taken from a channel, an end or a scope released), and a program that
uses them receives the schedule. A function that reaches one stays out of
constants, contracts and parallel chains, which require purity. A program
with tasks has the guarantees this chapter states: the isolation above, the
ownership of ends (R-13-DET-3), the defined outcomes of §13.8 and
R-13-DET-7, and the scheduling guarantees of §13.10. In single-worker mode
the interleaving is the same on every run of a given program with given
input (R-13-SCHED-1).

<!-- R-13-DET-3, robust, E_RELEASABLE_MOVED -->
**Single-holder channel ends are Releasable and have one owner.** `Sender(T)` and
`Receiver(T)` of the `Channel` package satisfy `Releasable`: `release` drops
the end, which closes the channel from that side (§13.8). A channel of the
`Channel` package has exactly one sender and exactly one receiver, and the
ownership rules of §15.4.1 keep each end to one owner at a time:

- `channel()` returns both ends in transit, and one `with` binds them
  (R-15-WITH-31): `with out: Sender(T), in: Receiver(T) = channel()`;
- `send` and `receive` borrow an end (R-15-WITH-17);
- `Task.start` and `Task.detach` move an end into the task's argument list,
  which owns it until the task ends (an end is task-movable, R-13-SEND-8,
  R-13-START-3, R-15-WITH-3/4). The
  task's function receives the end as an ordinary parameter, a borrow: it
  uses the end and lends it to helpers, and the task releases it when the
  task ends, whether by return, panic or kill;
- a use of an end after its move is `E_RELEASABLE_MOVED`, and an end held
  anywhere outside the owners of R-15-WITH-3 is `E_RELEASABLE_LEAK`.

A group cannot hold an end (R-15-WITH-6); a class holds one only when the
class is itself `Releasable` and releases it (R-15-WITH-7). A message does
not carry a single-holder end (R-13-SEND-1): a program whose channel
topology changes while it runs uses the shared ends of `Concurrent`. Under
this discipline each end's enabled operations (a `receive` on a non-empty
channel, a `send` on a channel with room) stay enabled until their owner
acts: one task alone decides when an end is used and when it closes.

**Analysis and its limits.** The single-holder discipline is checked by
the ownership rules of §15.4.1 (the same flow analysis as every Releasable),
on the type of the end:

- a plain local, constant or parameter-store that holds a `Sender(T)` or
  `Receiver(T)` is `E_RELEASABLE_LEAK`; a use after the move into
  `Task.start` or `Task.detach` is `E_RELEASABLE_MOVED`; the diagnostics are
  the Releasable ones, with no separate end codes;
- the shared ends of `Concurrent` (`SharedSender(T)`, `SharedReceiver(T)`,
  R-13-DET-6) are distinct types, ordinary reference-counted values with any
  number of holders, and the ownership analysis leaves them to their
  counts. The type, not the unit's imports, separates the two kinds, so
  one unit may hold both;
- the flow analysis does not follow an end through a call that stores it
  (a `Releasable` class field is the only store, R-15-WITH-7) or across
  tasks beyond the argument list of `start` and `detach`. Where it cannot
  decide, the run-time outcome is defined: each end is a counted holder, the
  last sender or receiver dropped closes the channel (§13.8), and a
  blocked task of a closed or never-fed channel gets `ChannelClosed` or
  `Deadlock` (R-13-DET-7).

<!-- R-13-DET-4, normal -->
**Single-holder channel operations block.** `send` blocks while the channel
is full and `receive` blocks while it is empty. With a single holder per
end, "the last sender is gone" and "the receiver is gone" in the
closed-channel outcomes of §13.8 name one task each.

<!-- R-13-DET-7, normal -->
**Deadlock is a defined outcome.** When every task of the program is
blocked in `join`, `send` or `receive`, and no `Concurrent` or external wait
is pending, no schedule can proceed. The runtime raises the `Deadlock` panic
(a resource panic, §15.6) at the blocked call of every blocked task. The
tasks unwind as for any panic and release their ends. While a `Concurrent`
or external wait is pending the program may still proceed, and the rule
applies once that wait has ended.

<!-- R-13-DET-5, normal -->
**Timing-dependent operations are `Concurrent`'s.** `try_send` and
`try_receive` (their result depends on when they run), `select` and its
`timeout` branch (a choice among arrivals, §13.3), channel ends with several
holders (several senders interleave; several receivers divide the stream),
`CancelToken` (a flag a task reads at a time of its own choosing),
`Task.kill` and `Task.is_complete` (timing observed or imposed from
outside), `panic_to` (a panic record delivered to a channel the parent
shares) and remote links (§17.8.3). Each of these lets a task observe or impose
a moment, and they are grouped in `Concurrent` so that a unit's imports
show the reader that it does so.

<!-- R-13-DET-6, normal -->
**Names.** `Concurrent` provides `SharedSender(T)` and `SharedReceiver(T)`,
which follow R-13-SEND-2 (message-type elements) and have the operations of
§13.1 and §13.3; `Concurrent.start` and `Concurrent.detach` take the
`panic_to` parameter of §13.2.4. Where a program imports both `Task` and
`Concurrent`, the qualified name selects (R-12-COLL-1). The spellings in
this paragraph are provisional.

## 13.1 Channels

<!-- R-13-CHAN-1, normal -->
A channel is a typed pipe between concurrent tasks, defined in the
`Channel` package (gateway tier, R-13-DET-1). It has two ends: the send
end, a `Sender(T)`, and the receive end, a `Receiver(T)`, both of element
type T. `channel()` creates a channel and returns both ends, send end
first; the caller destructures them:

```brava
use Channel

readings_out: Sender(Voltage), readings: Receiver(Voltage) = channel()
```

Each end goes to the tasks that use it: a producer is given the
`Sender`, a consumer the `Receiver`. Two targets of the two end types
with one element type are required (`E_TYPE`).

<!-- R-13-CHAN-2, normal -->
Channel operations; `send` and `try_send` take the send end,
`receive` and `try_receive` the receive end (the other end is
`E_TYPE`). `send` and `receive` are the operations of the `Channel`
package; `try_send` and `try_receive` belong to `Concurrent` (R-13-DET-5):

- `send(s, value)` — send a value into the channel through its
  `Sender` s.
- `receive(r)` — wait for and return a value from the channel through
  its `Receiver` r.
- `try_send(s, value)` — attempt to send without blocking. Returns
  TRUE if the value was sent, FALSE if the channel is full. Never
  blocks.
- `try_receive(r)` — attempt to receive without blocking. Returns
  `@T` — the value if one is available, NONE if the channel is empty.
  Never blocks.

`try_send` and `try_receive` enable backpressure-aware
producers and non-blocking consumers:

```brava
if not try_send(log_channel, message)
    # channel full, drop the log message
end if
```

<!-- R-13-CHAN-4, robust, E_TYPE -->
A channel end is not Iterable: neither `Sender(T)` nor `Receiver(T)`
declares the Iterable contract (§6.4), so a `for` over an end
(`E_FOR_NOT_ITERABLE`, R-10-LOOP-2), an end bound to an `Iterable(T)`,
and a collection or Query operation taking one as its source
(`first(r)`, `r.to_list()`) are `E_TYPE`. A consumer receives until
the channel closes (R-13-CLIFE-4):

```brava
try
    while TRUE
        process(receive(jobs))
    end while
when panic(e: ChannelClosed)
    # every sender gone and the channel drained
end try
```

<!-- R-13-CHAN-3, normal -->
Channels may be bounded for back-pressure:

```brava
requests_out: Sender(Request), requests: Receiver(Request) =
    channel(capacity = 100)
```

### 13.1.1 Sendable types and message types

Two predicates govern what crosses a task boundary. **Sendable** types may
be shared between tasks as arguments, results and captured values
(R-13-SEND-1). **Message** types are the narrower family a channel carries
(R-13-SEND-6); each has a bounded size known from the type alone, and each
has a canonical encoding, the layout of §16.11, so a message means the same
on every platform and on either side of a link (R-13-SEND-7).

<!-- R-13-SEND-1, normal -->
A type is **sendable** iff it belongs to the following closed family; a
type outside it, including every new library type until it is added here and
in the checker, is not sendable:

- a scalar: range, exact decimal, approximate, `Byte`, `Boolean`,
  enumeration;
- `String`;
- a group, class or union declared in Brava (not `is external`) whose
  every field or payload is sendable;
- `List(T)`, `Set(T)`, `Map(K, V)` and their bounded counterparts
  (§17.1.5) with sendable elements;
- `@T` where `T` is sendable;
- a function value (top-level functions only);
- `SharedSender(T)` and `SharedReceiver(T)` (the shared ends of
  `Concurrent`, R-13-DET-6) where `T` is a message type;
- the primitives designed for sharing: `CancelToken`, `Instant`, the random
  generators.

Every sendable value is immutable once shared (§7.4.1), or is a channel end
or a primitive whose changes go through the runtime's synchronised
operations.

A `Releasable` value has exactly one owner, confined to one task (§15.4.1).
Sending one would transfer ownership between tasks; ownership transfer in
a message is reserved for a later revision, and `Releasable` types are not
sendable. The one transfer defined is the move of a task-movable value into
a started task (R-13-SEND-8, R-13-START-3), which is an argument and not a
message.

<!-- R-13-SEND-8, robust, E_TYPE -->
A type is **task-movable** iff it is `Releasable` and belongs to the
following closed family; a `Releasable` type outside it, including every
new library type until it is added here and in the checker, is not:

- a single-holder channel end, `Sender(T)` or `Receiver(T)` (R-13-DET-3);
- the sockets of `Net` (§17.12): `TcpConnection`, `TcpListener` and
  `UdpSocket`;
- a `Releasable` class declared in Brava (not `is external`) that declares
  at least one field and whose every field is sendable or task-movable.

A task-movable value moves; it is never shared. Its owner gives it up when
the task starts, so the value and everything it holds are reachable from one
task only, and the rule that tasks share no mutable state (R-13-DET-2)
holds. A sendable field is safe to reach from the new task because sendable
values are immutable once shared (§7.4.1) or synchronised. `TaskScope` is
`Releasable` and not task-movable: a scope belongs to the task that opened it
(R-13-SCOPE-1).

<!-- R-13-SEND-2, robust, E_TYPE -->
A channel of `T`, and so each of its ends `Sender(T)` and `Receiver(T)`,
requires `T` to be a message type (R-13-SEND-6). A channel whose element
type is not a message type is a compile error at the `channel()` call
site. Task arguments, task results and captured values (§13.2) require
`T` to be sendable; a task-movable value is also accepted as a task
argument (R-13-SEND-8, R-13-START-3).

<!-- R-13-SEND-4, structural -->
| Type | Sendable | Message type | Wire-encodable |
|---|---|---|---|
| Range, exact decimal, approximate, `Byte`, `Boolean`, enumeration | Yes | Yes | Yes |
| `List(T)`, `Set(T)`, `Map(K, V)`, and `String` (= `List(CodePoint)`) | Yes, with sendable elements | No (unbounded) | No |
| `BoundedString(N)`, `BoundedList(T, N)` (`BoundedList(AsciiChar, N)` among them) | Yes, with sendable elements | Yes, with message-type elements | Yes, with wire-encodable elements |
| `BoundedSet(T, N)`, `BoundedMap(K, V, N)` | Yes, with sendable elements | Yes, with message-type elements | Only with an explicit layout (§16.11.5 derives none for sets and maps) |
| Group or union declared in Brava | Yes, when every field is sendable | Yes, when every field is a message type and the type is not recursive | Yes, when every field is wire-encodable |
| Class | Yes, when every field is sendable | No | No |
| `@T` | Yes, when `T` is sendable | Yes, when `T` is a message type and the type is not recursive | Yes, when `T` is wire-encodable |
| `SharedSender(T)`, `SharedReceiver(T)` | Yes, with `T` a message type | Yes, local channels only | No |
| `Sender(T)`, `Receiver(T)` (single-holder ends, `Releasable`) | No; task-movable, a task argument only (R-13-SEND-8) | No | No |
| Function value | Yes (top-level functions) | No | No |
| `CancelToken`, `Instant`, random generators | Yes | No | No |
| `TcpConnection`, `TcpListener`, `UdpSocket`; a `Releasable` class declared in Brava whose every field is sendable or task-movable | No; task-movable, a task argument only (R-13-SEND-8) | No | No |
| Any other type satisfying `Releasable` (`TaskScope`, an `is external` resource) | No | No | No |
| Any other type, including `is external` classes and gateway types | No | No | No |

<!-- R-13-SEND-6, robust, E_TYPE -->
A type is a **message type** iff its values have a size bounded by the
type alone and it appears in the Message column of R-13-SEND-4. The
conditions, stated positively:

- every collection in the type is a bounded collection (§17.1.5), and every
  text is a `BoundedString(N)` (or another bounded text type, such as
  `BoundedList(AsciiChar, N)`, the bounded form of an `Ascii`, R-17-ASCII-6);
- the type graph is acyclic: no group, union or `@T` reaches itself, so the
  nesting depth is fixed by the declarations;
- every component is itself a message type.

A message type is **wire-encodable** when, in addition, it contains no
channel end. The default layout of a wire-encodable type (R-16-LAYOUT-7)
has a total `encode` (R-16-LAYOUT-6). Data that is unbounded (a `String`, a
`List`, a recursive structure) moves between tasks as a task argument or
result, or as a stream of bounded messages closed by the end of the
channel.

<!-- R-13-SEND-7, normal -->
**The wire format is the layout.** A message crossing a link between
processes or machines is the encoding of its type's layout (§16.11): the
type's declared `layout`, or the default layout of R-16-LAYOUT-7. The
encoding is canonical (R-16-LAYOUT-6): equal values have equal bytes, every
accepted input re-encodes to itself, and the bytes mean the same on every
platform. Decoding untrusted bytes yields the value or a layout decode
error, in every case, within a work bound set by the type's maximum encoded
size. A type that has no layout (R-16-LAYOUT-7) is not wire-encodable.

A remote link (§17.8.3) states its weaker guarantees in its own types; the
channel ends it hands out are distinct from `Sender(T)` and `Receiver(T)`
and report link failure through their own results. A type used on a remote
link must be wire-encodable.

<!-- R-13-SEND-3, normal -->
Sendability and message-type membership are structural properties computed
by the compiler from the type definition. They have no annotation, no
qualifier and no opt-in. The predicate is the foundation of claim C5 of
[`docs/claims.md`](../claims.md):
every value visible to two tasks is either sendable (immutable, by §7.4.1)
or is a channel end.

A message type may still be refused by `channel()` when its values can hold
the channel's own receive end (R-13-CLIFE-6).

<!-- R-13-SEND-5, normal -->
Sending a value on a local channel shares it: the receiver gets the same
immutable storage, and its reference count is updated atomically
(R-00-PERF-3). Over a link the encoding is a copy, and the receiver holds
its own value; immutability makes the two indistinguishable to the program.
The task-state snapshot of `Task.start` / `Task.detach` (R-13-TCS-3) is
likewise an atomic count increment. Under the no-allocation profile (§14.5)
a channel used in the steady state is created at start-up with a capacity
and carries a message type, so a send never grows a buffer.

## 13.2 Task package

<!-- R-13-TASK-1, normal -->
Concurrency is provided by the `Task` package — ordinary
functions, no special syntax. There is no `spawn` keyword.

<!-- R-13-TASK-2, normal -->
Every task lives in a `TaskScope`. Scopes are the unit of
lifetime management: when a scope is released, every task in
it is killed and its unwind is awaited. There are **no
scopeless tasks**.

```brava
use Task

function main()
    require none
    ensure  none
is
    with root: TaskScope = Task.scope()
        # all task creation happens here, transitively
        worker_handle: Task(Result) = Task.start(root, run_job, payload)
        ...
        result: Result = Task.join(worker_handle)
    end with
end main
```

### 13.2.1 Scope creation

<!-- R-13-SCOPE-1, normal -->
A scope is created with `Task.scope()`:

```brava
function scope() return TaskScope
    require none
    ensure none
is ... end scope
```

<!-- R-13-SCOPE-2, normal -->
`TaskScope` is `Releasable`. Binding the scope to a `with`
block is the standard pattern; `main` carries the program-root
scope explicitly. Inside the `with` body, every `Task.start`
/ `Task.detach` call accepts that scope as its `parent`
argument.

<!-- R-13-SCOPE-3, normal -->
When the scope is released — by normal exit, early return, or
panic escaping the `with` body — the runtime:

1. Issues `kill` to every task in the scope that is still running
   (whether or not its `start` returned a token).
2. Waits for each child's unwind to complete (every active `with`
   release in reverse acquisition order).
3. Returns when every child's frames have been cleaned up.

<!-- R-13-SCOPE-5, normal -->
Scope release is ordered before everything a cancelled child does:
a child that has not been joined when the scope is released is cancelled
as of the release, and what it sends is not observable after it. The runtime
drops every channel end the child holds at the release, and a value that
only such children sent (buffered and not yet received) is discarded with the
channel's record, so a surviving end sees the same result on every schedule:
`ChannelClosed` once nothing else can send (R-13-CLIFE-3, R-13-CLIFE-7). A value
the parent received before the release is the parent's. To keep a child's
results, `join` it before `end with`.

<!-- R-13-SCOPE-6, robust, E_CHANNEL_SCOPE -->
**The ends of a channel stay in one scope.** The two ends of a
single-holder channel may be held only by tasks of a single scope and by
the task that owns that
scope. Giving an end to a task of a different scope, by `start`/`detach`
argument or by sending it, is `E_CHANNEL_SCOPE`. A task that outlives a scope
therefore never holds an end whose peer was held by a task cancelled at its
release: the cancelled children and the ends they held go together, and what a
survivor can receive is fixed before the release.

<!-- R-13-SCOPE-4, boundary -->
Pinning normal-exit semantics to *kill* gives scope exit a
bounded shape: scope-exit time = max child-unwind time.
*"I started a task, didn't join, didn't care about the
result"* is structurally expressed by simply not joining. To
recover a result, `join` (or `join_all`) explicitly before
`end with`.

A `Task(T)` token used after its scope was released (`join`, `is_complete`
or `kill` on a token kept past `end with`) names a reclaimed task: the use
raises `TaskCancelled`, as joining a task the scope killed does. It never
reads a freed task.

### 13.2.2 Starting a task

<!-- R-13-START-1, normal -->
`Task.start` returns a `Task(T)` handle; `Task.detach`
returns nothing. Use `start` when you care about the result,
`detach` when you do not.

Starting a task builds its record and its stack, so `start` and `detach`
allocate: under the certified no-allocation profile they are start-up
operations (R-14-NOALLOC-3), and each task body is steady-state code
(R-14-NOALLOC-2).

```brava
function start(parent: TaskScope, f: ..., args...) return Task(T)
    require <each arg sendable per §13.1.1>
    ensure  <token returned, computation running, parent tracks task>
is ... end start

function detach(parent: TaskScope, f: ..., args...)
    require <each arg sendable per §13.1.1>
    ensure  <computation running, parent tracks task, no token>
is ... end detach
```

<!-- R-13-START-2, normal -->
`Task(T)` is a **value, not Releasable**. Dropping it on the
floor is legal — the scope owns lifecycle, not the handle.
(Earlier proposals made `Task(T)` Releasable; that design
conflicted with `List(Task(T))` and was abandoned in favour of
scope-owned cleanup.)

<!-- R-13-START-3, robust, E_TYPE -->
Each argument to `start` and `detach` must be of a sendable
type (§13.1.1) or be a task-movable value (R-13-SEND-8); checked at the call
site like any other function argument. A task-movable argument is moved,
and is written as a `with` binding the caller owns (an acquisition is
bound by `with` first).
The move happens when `start` or `detach` succeeds: from then on the
caller's binding is dead (R-15-WITH-4), the task's argument list owns the
value (R-15-WITH-3), the task's function receives it as an ordinary
parameter, a borrow, and the task releases it when the task ends, by
return, panic or kill. If `start` or `detach` panics before the task
exists, nothing has moved: the caller still owns the value and its `with`
releases it as usual. Task-movable values are the only `Releasable` values
a task may be given.

The variadic story for `start` / `detach` is "small fixed set
of overloads or a tuple/group form"; the surface here is
illustrative until the arity mechanism is fixed.

### 13.2.3 Joining and killing

<!-- R-13-JOIN-1, normal -->
`join` blocks the caller until the target task completes. If
the target completed normally, `join` returns the function's
result. If the target panicked, the panic is re-raised in the
caller (the caller's `try` blocks catch it; otherwise it
walks the caller's sink stack).

```brava
function join(task: Task(T)) return T
    require <task not yet joined>
    ensure  <result is f's return value, or panic re-raised in caller>
is ... end join

function is_complete(task: Task(T)) return Boolean
    require none
    ensure  none
is ... end is_complete

function kill(task: Task(T))
    require none
    ensure  <task not running; idempotent>
is ... end kill

function join_all(tasks: List(Task(T))) return List(T)
    require <no element of tasks yet joined>
    ensure  count(join_all'result) == count(tasks)   # results in the order of tasks
is ... end join_all
```

<!-- R-13-JOIN-2, normal -->
`kill` is idempotent and asynchronous — see §13.5 for the
mechanism. `kill` and `is_complete` are `Concurrent`'s (R-13-DET-5); the
release of a `TaskScope` kills its unjoined children inside `Task` itself
(R-13-SCOPE-3); a child observes it as `TaskCancelled` (R-13-KILL-4).

### 13.2.4 Panic propagation: `panic_to`

*`panic_to` belongs to `Concurrent` (R-13-DET-5). A `Task.start` returns
the child's panic at `join` (R-13-JOIN-1).*

<!-- R-13-PANICTO-4, robust, E_RELEASABLE_MOVED -->
The `panic_to` end is a `Sender(PanicRecord)` of the `Channel` package: a
single-owner, releasable end that `start` or `detach` moves into the task. Passing the same end to a
second task is a use after move; a monitor of several children makes one channel
per child. Shared ends
(`SharedSender`) play no part in `panic_to`.

<!-- R-13-PANICTO-1, normal -->
`panic_to:` is an optional named parameter on both `start`
and `detach`:

```brava
errors_out: Sender(PanicRecord), errors: Receiver(PanicRecord) =
    channel(capacity = 16)

monitor_handle: Task() = Task.start(root, monitor_health,
                                    panic_to = errors_out)
```

<!-- R-13-PANICTO-2, normal -->
If supplied, the runtime sends a `PanicRecord` through the
send end after the spawned task's sink walk completes,
**unless** the walk returned `StopSuppressPropagation`
(§15.8.1). The record carries the annotations the sinks
attached during the walk (R-15-SINK-6), so a crash-dump path
a sink recorded reaches the parent. If `panic_to` is omitted,
the panic record is discarded after the walk; the floor sink
has already run.

<!-- R-13-PANICTO-3, robust, E_TYPE -->
`panic_to` requires a `Sender(PanicRecord)`; `PanicRecord` is a message type
(bounded strings, bounded collections, no recursive field, §17.26) so the
channel obeys R-13-SEND-6, and the runtime truncates a longer value when it
builds the record. The runtime
does not filter `TaskCancelled` records from the channel; if
the parent does not want them, it pattern-matches and drops
them. Parent code can distinguish a kill from an organic
panic by inspecting the record's payload.

### 13.2.5 Task-current state and scope snapshot

<!-- R-13-TCS-1, normal -->
A small, closed family of standard packages — `Panic`,
`Locale`, `Random`, `Logging`, `Tracing` — maintains
**task-current state** that every function in the task can
read without it being threaded explicitly through arguments.

<!-- R-13-TCS-2, normal -->
Task-current state is **per-task**, not process-global.
Concurrent tasks each have their own values; no
synchronisation is needed because no other task can read or
write them.

<!-- R-13-TCS-3, normal -->
When a task calls `Task.start` or `Task.detach`, the runtime
**snapshot-copies** every task-current slot from the parent
to the child before the child's body executes. The values
held in those slots are immutable (typically `List`s, `@T`s,
or values), so the snapshot is a reference-count bump on the
underlying buffers, not a content copy.

<!-- R-13-TCS-4, normal -->
After start returns, parent and child diverge. A subsequent
register/release in either task is local to that task and
does not affect the other.

<!-- R-13-TCS-5, robust, E_TYPE -->
User code cannot create new task-current state in v1; the
family is closed.

<!-- R-13-TCS-6, robust, E_TYPE -->
Several task-current-state APIs return a `Releasable`
`SinkHandle` or similar (for example, `Panic.register`
returns a handle that unregisters on `release`). These
handles cannot be sent on a channel and cannot be captured
into a task's argument list — they are not sendable. The
runtime's snapshot mechanism is what crosses the boundary,
not the user-visible handle.

### 13.2.6 The stack of a task

<!-- R-13-FIBER-1, normal -->
A task runs on a stack the runtime owns. `Task.start` and `Task.detach`
take one block of the Store (R-00-VERIFY-2) of 1 MiB (1,048,576 bytes) for
the task: its stack, and the record that keeps its resume point while it is
not running. The operating system creates no stack, fiber or thread for a
task. The block is charged to the memory budget like any block of the
Store, so a `start` or `detach` that finds no such block raises
`AllocationFailure` in the caller, the task not having begun.

<!-- R-13-FIBER-2, normal -->
The stack of a task has a fixed size: its block less the 128 KiB at the
block's low end that Brava code never uses (the room of the fatal filter,
R-15-CAT-7, and of the runtime's own frames). A call in the task that would
pass the limit raises `StackExhausted` in that task (R-15-CAT-8): the task's
own `try` may catch it, and otherwise it ends the task and `Task.join`
re-raises it in the joiner (R-13-JOIN-1). Other tasks and the program's own
stack are unaffected, and recursion that fits the size runs to its end. The
block carries no guard page: the compare of R-15-CAT-8 is the check.

<!-- R-13-FIBER-3, normal -->
When a task ends, by return, panic or kill, its block returns to the Store
and a task started later may take it. A program that starts and ends tasks
one after another therefore holds a bounded number of stacks, whatever the
number of tasks it starts.

<!-- R-13-FIBER-4, normal -->
Every worker of the pool (R-13-SCHED-1) switches between task stacks by
itself, without the operating system: a task that waits on one worker may
resume on another, on the stack it had, and tasks running at the same moment
on different workers each run on a stack of their own. A panic raised in a
task unwinds on that task's stack, to the task's own `try` or to its end
(R-15-TERM-1); a foreign fault there ends the process as it does on the
program's stack (R-15-CAT-7).

## 13.3 Select

*`select` and its `timeout` branch are provided by `Concurrent`
(R-13-DET-5).*

<!-- R-13-SELECT-1, normal -->
`select` waits on the receive ends of several channels; each
branch receives from a `Receiver` (a `Sender` is `E_TYPE`). Whichever
delivers first, that branch executes. When multiple channels are
simultaneously ready, the runtime selects one at random
(pseudo-random uniform choice). This guarantees fairness —
no channel is systematically starved.

```brava
select
    when reading: Reading = receive(meter_channel)
        process(reading)
    when command: Command = receive(control_channel)
        handle(command)
end select
```

<!-- R-13-SELECT-6, robust, E_TYPE -->
A branch binding is a declaration and is annotated with the
channel's element type (`when reading: Reading =
receive(meter_channel)`, R-04-ANNOT-1); omitting it is a compile
error.

### 13.3.1 Priority handling

<!-- R-13-SELECT-2, normal -->
Because `select` ordering is non-deterministic, a busy data
channel can starve a control channel. To ensure priority
signals are always handled, check them before entering
`select`:

```brava
while TRUE
    # Priority: high-priority channel checked first, every iteration.
    command: @Command = try_receive(control_channel)
    if command?
        handle(command)
        next when TRUE
    end if

    # Otherwise, whichever data channel delivers first.
    select
        when frame: Frame = receive(data_channel)
            process(frame)
        when timeout(milliseconds(100))
    end select
end while
```

<!-- R-13-SELECT-3, normal -->
Cancellation is delivered by the runtime as a
`TaskCancelled` panic (§13.5), not by checking a flag in
user code; loops have no cancel-check obligation.
A program that wants a task to stop on its own terms passes it a
`Concurrent.CancelToken` (R-17-CANCEL-2), a flag the task reads; it
is independent of the runtime's cancellation.

### 13.3.2 Timeout

<!-- R-13-SELECT-4, normal -->
A `when timeout` branch executes if no channel delivers
within the specified duration, measured on `Instant` time from
entry to the `select` (R-17-CLOCK-18): it never fires early and may
fire late.

```brava
select
    when reading: Reading = receive(meter_channel)
        process(reading)
    when command: Command = receive(control_channel)
        handle(command)
    when timeout(DEADLINE)
        log_warning("no response")
end select
```

<!-- R-13-SELECT-5, robust, E_TYPE -->
`timeout()` accepts a `Time.Duration` value only (§13.4). At
most one timeout branch per `select`. A timeout branch waits on the
clock, so a unit with one says `use Clock` (R-17-TIME-1); without it the
branch is `E_TYPE`.

## 13.4 Duration

<!-- R-13-DURATION-1, normal -->
`Duration` is the `Time` package's type (§17.14): an unsigned
integer count of microseconds, the language's one duration type.
`sleep`, `sleep_until` and `select … timeout` take it; `Concurrent`
defines no duration type. Construct one exactly with
`seconds(5)`, `milliseconds(100)` and the like (R-17-CLOCK-10).

## 13.5 Kill mechanism

<!-- R-13-KILL-1, normal -->
`Task.kill(handle)` and `TaskScope` release both inject a
`TaskCancelled` panic into the target task. Cancellation is
**asynchronous**: the runtime delivers the panic at the next
safe point in the target task; the panic unwinds normally
through every active `with` block.

### 13.5.1 Metadata, signal, PC rewrite, trampoline

<!-- R-13-KILL-2, normal -->
There are no compiler-inserted kill-checking instructions in
generated code. Hot paths carry zero kill-overhead.

<!-- R-13-KILL-3, normal -->
The mechanism (six-step) is:

1. The compiler emits **stack-map metadata** at points the runtime
   may suspend or redirect a task — function call sites, allocation
   points, channel/sleep/select entry. The metadata records live
   values and frame layout. No `if (killed) panic(...)` is inserted
   anywhere.

2. `Task.kill(handle)` sets the kill flag in the target task's
   per-task runtime structure and signals the worker thread (POSIX
   signal on Linux/macOS; APC or SuspendThread+SetThreadContext on
   Windows).

3. The signal handler inspects the worker's saved PC against the
   stack-map table:
   - If the PC falls in a covered region, the handler rewrites the
     saved PC to point at the cancel trampoline and returns; on
     signal return, execution resumes at the trampoline.
   - If the PC is not covered, the handler returns without action.
     The kill flag remains set; the next signal or naturally-reached
     covered point catches it.

4. The trampoline constructs the `TaskCancelled` panic value and
   enters the normal panic-unwind path. Every `with` release runs in
   reverse acquisition order. The task terminates by reaching its
   sink stack, after which the worker yields the task back to the
   scheduler.

5. Tasks **blocked** on `receive`, `send`, `sleep`, or `select` do
   not go through the signal path. The runtime detects the kill flag
   during blocked-task accounting and wakes the task directly into a
   `TaskCancelled` panic.

6. Tasks executing inside an `is external` call: the kill flag is
   set, but the trampoline cannot fire until execution returns from
   the foreign call into Brava code. Long-running blocking foreign
   calls delay the kill until they return, and a call that returns
   later than the grace period ends the process (R-13-KILL-5).
   Gateway functions that may block therefore accept their own
   timeout parameters.

The points of step 1, the waits of step 5 and the preemption points of
§13.10.1 are the task's **safe points**: a kill is delivered at one of
them and nowhere else. A function's safe points are the same in every
task that runs it, so the `try` union of R-15-TRY-1 reads them off the
function's own body (R-13-KILL-4).

The mechanism is the established async-preemption design — Go
since 1.14, HotSpot's safepoint-via-trap — known to work on
heterogeneous OS targets. See
[`rationale/20_async_preemption.md`](../rationale/20_async_preemption.md) for the full argument.

<!-- R-13-KILL-6, runtime -->
On BrOS, the safe-point lookup and PC rewrite are performed
by the kernel clock-interrupt handler when the target
computation's kill flag is set, rather than by a per-platform
signal handler. The mechanism is otherwise identical:
stack-map data is the same compiler-emitted artefact; the
cancel trampoline is the same Brava code; the unwind
discipline runs every active `with` release in reverse
acquisition order.

### 13.5.2 TaskCancelled

<!-- R-13-KILL-4, normal -->
`TaskCancelled` is a member of the closed §15.6 panic
catalogue (see §15.6 for the full table). It is a member of the
inferred panic union of every `try` whose body has a safe point —
a point of step 1 of R-13-KILL-3, a preemption point (R-13-SCHED-3) or
a wait — in every function, whether or not a task runs it, since a
function called from a task receives the task's kill at its own safe
points (R-15-TRY-1). A handler's `case` covers it like any other member
(R-15-TRY-3). Like any other panic in the catalogue, user code may
catch it or let it propagate: a library handler passes it on with
`when TaskCancelled` and `panic e` (R-15-TRY-10). A task that catches
`TaskCancelled` for last-rites work and returns is
well-formed:

```brava
function worker(input: Receiver(Job))
    require none
    ensure  none
is
    with file_handle: File = open_file("worker.log")
        try
            while TRUE
                job: Job = receive(input)
                process(job)
            end while
        when panic(e: TaskCancelled)
            write(file_handle, "stopped on cancel")
            return
        end try
    end with
end worker
```

<!-- R-13-KILL-5, normal -->
**A kill takes effect within the grace period.** A task that has not
ended when the grace period after its kill is over ends the process:
the runtime raises `KillTimeout`, a fatal panic (R-15-CAT-9). It does
not matter why the task is still there — it caught `TaskCancelled` and
went on, its last-rites work or a `release` did not return, or it is
inside a foreign call. No stack is abandoned while the process
continues, so in a program that goes on running every `with` release
of every ended task has run (R-00-VERIFY-1). The grace period is the
build manifest's `kill_grace_milliseconds` (R-14-MANIFEST-21), by
default 5 000 ms, measured on the platform's real `Instant` as a
sink's budget is (R-15-SINK-15). The rule covers a sink killed for
exceeding its budget as it covers any task.

*Non-normative status note.* The grace period starts at the kill
request. The runtime ends the process with `KillTimeout` at the next
preemption point or wait of the task, or from the scheduler while it is
blocked; a task the scheduler cannot reach, inside a foreign call, is
ended by the kill watchdog, one timer armed at each kill request whose
callback runs on a system thread. Only the Windows x64 target exists
today.

## 13.6 Sleep

<!-- R-13-SLEEP-1, normal -->
`Clock.sleep(d: Duration)` suspends the current task until
`mark() + d`, and `Clock.sleep_until(i: Instant)` until `i`
(§17.14.4). The runtime scheduler runs other tasks while this one
sleeps.

```brava
use Time
use Clock

function heartbeat_loop() require none ensure none is
    while TRUE
        emit_heartbeat()
        sleep(seconds(5))
    end while
end heartbeat_loop
```

<!-- R-13-SLEEP-2, normal -->
Every wait — `sleep`, `sleep_until` and a `select` timeout — measures
`Instant` time (R-17-CLOCK-12): it never wakes early and may wake
arbitrarily late (soft real-time). The bound provider declares its
timer granularity; nothing further about lateness is promised. A wait
does not follow the wall clock: to wait until a `Timestamp`, use
`Clock.sleep_until_timestamp` (R-17-CLOCK-18). Periodic loops use
`next_deadline` (R-17-CLOCK-13), which skips missed periods and keeps
phase.

<!-- R-13-SLEEP-3, normal -->
**Mock time.** Under the `ClockMocked` provider (R-17-CLOCK-21), time
advances only when a test advances it, or automatically, to the
earliest pending wake-up among all waits, once every task of the
program is blocked. A test of timeout logic therefore runs
deterministically and never deadlocks on a timer; if every task is
blocked and no wait is pending, the program is deadlocked exactly as
it would be under a real clock.

## 13.7 Examples

Fleet of homogeneous workers, await all:

```brava
function fetch_all(urls: List(Url)) return List(Result)
    require none
    ensure  none
is
    with root: TaskScope = Task.scope()
        mutable workers: List(Task(Result)) = List()
        for url in urls
            workers = workers.append(Task.start(root, fetch, url))
        end for
        return Task.join_all(workers)
    end with
end fetch_all
```

Supervisor with restart on child panic:

```brava
function run_supervisor(shutdown: Receiver(StopSignal))
    require none
    ensure  none
is
    with root: TaskScope = Task.scope()
        errors_out: Sender(PanicRecord), errors: Receiver(PanicRecord) =
            channel()
        mutable checker: Task() =
            Task.start(root, monitor_health, panic_to = errors_out)
        while TRUE
            select
                when record: PanicRecord = receive(errors)
                    # checker died organically; replace
                    checker = Task.start(root, monitor_health,
                                         panic_to = errors_out)
                when stop_signal: StopSignal = receive(shutdown)
                    Task.kill(checker)
                    exit when TRUE
            end select
        end while
    end with
end run_supervisor
```

Bounded timeout against a long computation:

```brava
function compute_or_timeout(budget: Duration) return Result
    require none
    ensure  none
is
    with root: TaskScope = Task.scope()
        results_out: Sender(Result), results: Receiver(Result) = channel()
        worker:  Task() = Task.start(root, run_computation, results_out)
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

Nested scopes for periodic fleet restart:

```brava
function run_periodic(interval: Duration)
    require none
    ensure  none
is
    with root: TaskScope = Task.scope()
        while TRUE
            with epoch: TaskScope = Task.scope()
                launch_fleet(epoch)
                sleep(interval)
            end with                  # fleet killed at epoch release
            exit when shutdown_requested
        end while
    end with
end run_periodic
```

## 13.8 Channel lifecycle

<!-- R-13-CLIFE-1, normal -->
Each end of a channel is reference-counted. Every holder of an
end — a binding that names it, a task given the end as a
`Task.start` / `Task.detach` argument or as its `panic_to`, a value
that contains the end, a message carrying it on a channel, a result
carrying it to a caller or joiner — holds a reference. A binding's
reference is dropped when the block that declares it ends (by
reaching its end, or by a `return`, `exit` or `next` leaving it); a
message's or result's reference passes to the binding that receives
it. When every reference to
one end has been dropped, the channel is **closed** from that side:
with no `Receiver` left it is closed for sending, with no `Sender`
left it is closed for receiving. A task's references are dropped when
the task ends at the latest, so a channel closes once the last task
holding one of its ends has ended.

### 13.8.1 Send to a closed channel

<!-- R-13-CLIFE-2, robust, E_TYPE -->
A `send` on a channel closed for sending panics with
`ChannelClosed` when it would block: the channel is full, or it is
unbounded. A sender therefore never blocks forever on a channel that
nobody will ever read.

<!-- R-13-CLIFE-3, normal -->
While the channel has remaining capacity, `send` succeeds on a
channel closed for sending — the value takes its place in the buffer,
and is dropped at once since no one can receive it (R-13-CLIFE-7). The
panic occurs only when the send would block.

### 13.8.2 Receive from a closed channel

<!-- R-13-CLIFE-4, robust, E_TYPE -->
`receive` on a channel closed for receiving returns the buffered
values in order, then, once the channel is empty, panics with
`ChannelClosed`. A `select` (§13.3) whose every receive end is closed
and empty panics with `ChannelClosed`; a branch whose channel is
closed and empty simply never delivers while another branch can.

### 13.8.3 Graceful shutdown

<!-- R-13-CLIFE-5, normal -->
For producers and consumers that expect the other end to
disappear, wrap channel operations in a `try` block:

```brava
function produce(out_channel: Sender(Item))
    require none
    ensure  none
is
    try
        while TRUE
            send(out_channel, produce_one())
        end while
    when panic(e: ChannelClosed)
        # receiver gone, exit cleanly
        return
    end try
end produce
```

`ChannelClosed` is defined in the `Panic` package (§17.26).

### 13.8.4 Channel ends inside channels

*This section describes shared ends (`Concurrent`, R-13-DET-6), which are
ordinary shared values. Single-holder ends are `Releasable` and are not
carried in messages (R-13-DET-3, R-13-SEND-1).*

A value sent on a channel may hold channel ends (R-13-SEND-4): a request
carries the `Sender` its reply goes to, a hand-over passes a `Receiver`.
An end keeps its channel, and so the channel's buffered values, alive
(R-13-CLIFE-1). The two rules below keep every channel reclaimable: a
channel that no one can read lets go of its values, and a channel can
never buffer its own receive end.

<!-- R-13-CLIFE-6, robust, E_CHANNEL_SELF_RECEIVER -->
**No receive end in its own queue.** For channel element types, let
T → U when a value of T can hold a `Receiver(U)` as one of its own
components. A `channel()` (unbounded or with a capacity) whose element
type lies on a cycle of this relation is a compile error,
`E_CHANNEL_SELF_RECEIVER`.

The components of a value are found through:

- the fields of a group or class;
- the payload of each union variant, and the value of each member of a
  union of existing types;
- the value of an `@T`;
- the elements of a `List` or `Set`, and the keys and values of a `Map`.

The walk ends at a channel end. A `Receiver(U)` gives the edge T → U and
nothing more: the U values it reaches are buffered in that other
channel, not held by the T value. A `Sender(V)` gives no edge. Nothing
else holds a value: a function value is a top-level function and
carries no data (§11.6), a `Task(U)` token's result belongs to the task,
which its scope reclaims (§13.2.1), and a `CancelToken` holds a flag.

```brava
group Msg is
    reply: Receiver(Msg)        # Msg → Msg
end Msg

out: Sender(Msg), inbox: Receiver(Msg) = channel()   # E_CHANNEL_SELF_RECEIVER

group Request is
    reply: Sender(Request)      # no edge: accepted
end Request
```

A cycle may pass through several types (`Ping` holds a `Receiver(Pong)`
and `Pong` a `Receiver(Ping)`); each `channel()` of a type on it is
rejected. In a generic function the rule applies to each instance: a
`channel()` whose element type mentions a type parameter is checked at
every call that fixes that parameter, through the generic functions
between them, and the diagnostic is reported at that call.

*Why.* A channel's buffer holding a receive end of the same channel,
directly or through the buffers of other channels, is a cycle of
references that no task can ever break: the end can only be taken out
of the buffer by receiving through itself. Every such cycle needs a
cycle of this relation among the element types, so rejecting the
relation's cycles rejects every program that could build one, and the
check is a small decidable walk over type declarations. `Sender` ends
are left out because R-13-CLIFE-7 already breaks every cycle through
them: once a channel's last `Receiver` is dropped its buffer is emptied,
so a chain of buffered values that no binding or task holds always ends
at a channel whose `Receiver` is itself buffered, and following those
`Receiver`s closes a cycle of the relation. Counting `Sender`s would
reject leak-free programs such as a request carrying its reply end.

<!-- R-13-CLIFE-7, normal -->
**A channel no one can read is emptied.** When the last `Receiver` of a
channel is dropped, the values buffered in it are dropped. From then on
a value that a `send` or `try_send` still accepts (R-13-CLIFE-3) is
dropped as it is accepted; it still takes its place in the channel's
capacity, so the send that finds the channel full panics with
`ChannelClosed` (R-13-CLIFE-2) and `try_send` returns FALSE exactly as
when the value is kept.

*Why.* No task can receive these values, so keeping them only holds
memory, and a buffered value that holds a `Sender` of its own channel
would keep the channel alive forever. Dropping them is unobservable
except through the values' own release (a value is freed when its last
holder drops it, R-00-PERF-3), and it is what lets R-13-CLIFE-6 leave
`Sender` ends out of its relation.

## 13.9 Implementation

<!-- R-13-IMPL-1, structural -->
The `Task`, `Channel` and `Concurrent` packages are built on the
Threading gateway:

```brava
gateway Threading is
    use Port

    type ChannelId is 0..65535

    function thread_spawn(entry: function() impure)
        require none
        ensure  none
    is external
    function make_channel() return ChannelId
        require none
        ensure  none
    is external
    function channel_send(id: ChannelId, data: ByteSequence)
        require none
        ensure  none
    is external
    function channel_receive(id: ChannelId) return ByteSequence
        require none
        ensure  none
    is external
    function channel_ready(id: ChannelId) return Boolean
        require none
        ensure  none
    is external
end Threading
```

<!-- R-13-IMPL-2, normal -->
A gateway can park a task while waiting for external I/O. Readiness that
arrives before the wait is recorded. An outstanding registration can
progress independently of other Brava tasks and excludes a Core
deadlock (R-13-DET-7). A completion for one registration cannot wake
another, including when the operating system reuses an endpoint
descriptor. The provider withdraws the registration on completion,
timeout or cancellation. On cancellation it completes this cleanup
before raising `TaskCancelled` and unwinding the owning scope.

## 13.10 Scheduling and preemption

<!-- R-13-SCHED-1, normal -->
The runtime uses a preemptive work-stealing scheduler. Tasks
are multiplexed onto a pool of OS threads, the *workers*, and a
task may resume on any worker after it yields. The pool's
ceiling is the manifest field `workers` (R-14-MANIFEST-20): its
default, 0, selects one worker per processor; `workers = 1` selects
single-worker mode. Workers start on demand: a program begins with
its own thread as the one worker, and another worker starts only
when a task is ready to run and no worker is idle to take it, up to
the ceiling, so a program runs as many workers as its tasks keep
busy. A program whose clock provider is
`ClockMocked` (R-17-CLOCK-21) always runs in single-worker mode.
In single-worker mode tasks interleave deterministically, so a
given program and input produce the same interleaving on every
run. Tasks share no mutable state — every value that crosses a
task boundary is sendable (R-13-START-3, R-13-SEND-1..5) — so a
run with several workers differs from a single-worker run only in
interleaving, and CPU-bound tasks run in parallel.

<!-- R-13-SCHED-2, normal -->
On BrOS, scheduling is performed by the BrOS kernel; the
work-stealing scheduler in this section does not apply. One
Brava task is one BrOS computation, and the BrOS tier-based
kernel scheduler is the only scheduler. Preemption is
performed directly by the clock interrupt; the should-yield
poll instruction at the preemption points listed in §13.10.1
is omitted by the BrOS backend. The compiler-emitted
safe-point markers remain as data, consumed by the kernel
ISR for kill delivery (§13.5).

### 13.10.1 Preemption points

<!-- R-13-SCHED-3, normal -->
The compiler inserts automatic preemption points at:

- Every function call.
- Every loop back-edge (`loop`, `for`, `while`).

The compiler may realise a preemption point by other means,
provided the scheduler is entered, the budget is charged and a
pending kill is delivered exactly as if a point stood on every
such back-edge.

<!-- R-13-SCHED-4, normal -->
At a preemption point, the runtime may suspend the current
task and switch to another. No task can monopolise a core
for longer than one loop iteration or one function body
without yielding.

### 13.10.2 Scheduling guarantees

<!-- R-13-SCHED-5, normal -->
The scheduler provides **soft real-time** guarantees:

- A runnable task (not blocked on a channel or I/O) will be scheduled
  within one scheduling quantum. The quantum is
  implementation-defined but typically 1–10 milliseconds.
- Under moderate load (fewer runnable tasks than cores), every task
  runs with negligible scheduling delay.
- Under heavy load (more runnable tasks than cores), tasks are
  time-sliced. Preemption points ensure fairness.

### 13.10.3 Hard real-time

<!-- R-13-SCHED-6, normal -->
The Brava scheduler does not provide hard real-time
guarantees (bounded worst-case latency). For applications
that require sub-millisecond deterministic scheduling — audio
drivers, motor control, interrupt handlers — the
latency-critical code should run on a dedicated OS thread
with OS-level priority, accessed through a gateway.
