## 17.8 Concurrency and Task

Three packages cover concurrency, all of the gateway tier (§13.0): Core
is single-task. **Task** provides the lifecycle primitives: scopes,
`start`, `detach`, `join`, `join_all`. **Channel** provides the
single-holder channel ends and the blocking `send` and `receive`.
**Concurrent** provides the operations that observe or impose a moment: `try_send`, `try_receive`, `select`, shared ends, `CancelToken`,
`kill`, `is_complete`, `panic_to` and remote links. The time types —
`Duration`, `Instant`, `Timestamp` — are `Time`'s, and waiting —
`sleep` — is `Clock`'s (§17.14).

### 17.8.1 Channel and Concurrent

**Channel** (gateway tier, built on the Threading gateway) holds the two
ends of a channel, the parameterised
classes `Sender(T)` and `Receiver(T)` (message-type element, R-13-SEND-2),
the `channel()` constructor that returns both ends, bounded and unbounded,
and the blocking operations `send` on a `Sender` and `receive` on a
`Receiver`. Each end is `Releasable` and has one owner (R-13-DET-3).

**Concurrent** (gateway, built on the Threading gateway) holds `try_send`
on a `Sender` and `try_receive` on a `Receiver`, `select` (statement,
§13.3) over receive ends, the shared ends `SharedSender(T)` and
`SharedReceiver(T)`, `Task.kill`, `Task.is_complete`, the `panic_to`
parameter of `start` and `detach`, and the typed ends of remote links. See
§13.1 / §13.3 / §13.8 for the full normative surface. `Concurrent` defines
no duration or time type: `select … timeout(d)` and `sleep` take
`Time.Duration` (§13.4, §17.14).

`Concurrent` also provides `CancelToken`, a cooperative cancellation
flag:

```brava
    type CancelToken is class      # value; sendable
        # opaque
    end CancelToken

    function cancel_token() return CancelToken
        require none
        ensure  none
    function cancel(t: CancelToken)
        require none
        ensure  none
    function is_cancelled(t: CancelToken) return Boolean
        require none
        ensure  none
```

<!-- R-17-CANCEL-1, normal -->
`cancel_token()` returns a fresh token whose flag is clear. Every copy
of a token names the same flag, so a token passed to a task (it is
sendable, R-13-SEND-1) is shared with its creator. `cancel(t)` sets the
flag; setting it again leaves it set. `is_cancelled(t)` is TRUE once
`cancel` has been called on any copy of `t`, in any task, and FALSE
before: the store and the read are sequentially consistent, so a task
that reads the flag after another task's `cancel` returned sees TRUE.

<!-- R-17-CANCEL-2, normal -->
A `CancelToken` is a request that the program honours by reading it: a
task that polls `is_cancelled` decides when and how to finish, and
returns normally. It is distinct from killing a task. Killing
(`Task.kill`, `TaskScope` release) is the runtime's cancellation of
R-13-SELECT-3: it delivers a `TaskCancelled` panic to the task at its
next preemption point (§13.5) and needs no flag. `cancel` on a token
delivers nothing and never interrupts a task; a task that does not
read the token runs to completion. Use `kill` to stop a task
unconditionally, and a `CancelToken` when the task must finish its
current unit of work itself (flush a file, send a final message).

### 17.8.2 Task

The listing shows the surface of `Task` (gateway tier). `kill`,
`is_complete` and
`panic_to` are `Concurrent`'s (R-13-DET-5) and are removed from `Task`;
the entries below that mention them describe the `Concurrent` forms.

```brava
package Task is
public

    type Task(T) is class           # value; NOT Releasable
        # opaque
    end Task

    type TaskScope is class        # Releasable
        # opaque; release kills all live children and waits
    end TaskScope

    function scope() return TaskScope
        require none
        ensure  <empty scope returned>

    function start(parent: TaskScope, f: ..., args...) return Task(T)
        require <each arg sendable per §13.1.1>
        ensure  <token returned, computation running,
                 parent tracks task>

    function detach(parent: TaskScope, f: ..., args...)
        require <each arg sendable per §13.1.1>
        ensure  <computation running, parent tracks task,
                 no token returned>

    function join(task: Task(T)) return T
        require <task not yet joined>
        ensure  <result is f's return value, or panic re-raised
                 in caller>

    function is_complete(task: Task(T)) return Boolean
        require none
        ensure  none

    function kill(task: Task(T))
        require none
        ensure  <task not running; idempotent>

    function join_all(tasks: List(Task(T))) return List(T)
        require <no element of tasks yet joined>
        ensure  count(join_all'result) == count(tasks)   # results in the order of tasks

end Task
```

<!-- R-17-TASK-1, normal -->
`Task(T)` is a non-Releasable token; dropping it is legal — scope
owns lifecycle. `TaskScope` is Releasable; binding it to a `with`
block is the standard pattern. `TaskScope.release()` kills every
live task in the scope, awaits each unwind, and returns. The kill
walk runs identically on normal `with` exit and on panic-driven
exit. To recover a result, `join` (or `join_all`) explicitly before
`end with`.

`panic_to:` is a named parameter on both `start` and `detach`:

```brava
errors_out: Sender(PanicRecord), errors: Receiver(PanicRecord) =
    channel(capacity = 16)
monitor: Task() = Task.start(root, monitor_health, panic_to = errors_out)
```

<!-- R-17-TASK-2, normal -->
If supplied, the runtime sends a `PanicRecord` on the channel after
the child's sink walk completes, unless the walk returned
`StopSuppressPropagation` (§15.8.1). If omitted, the child's
panic record is discarded after its sink walk (the floor sink has
already run).

The arity story for `start` and `detach` (how to pass the function's
arguments) resolves to a small fixed set of overloads or a
tuple/group form; the surface above is illustrative until that
mechanism is fixed.

See §13 for the kill mechanism (stack-map metadata + signal + PC
rewrite + trampoline), `TaskCancelled` semantics, and worked
examples.

### 17.8.3 Remote links

A remote link carries typed values between two Brava programs over a
transport the runtime owns: a child's standard streams (§17.33.4) or,
in time, a network connection. Its ends are distinct from `Sender(T)`
and `Receiver(T)` and state the link's weaker guarantees in their own
results (§13.1.1): a value can be lost with the link, and every operation
has a deadline.

```brava
    class Link(Out, In) is Releasable
    class RemoteSender(T) is Releasable
    class RemoteReceiver(T) is Releasable

    type LinkErrorKind is
        (TypeMismatch, VersionMismatch, Closed, LinkLost,
         DecodeFailed, TimedOut, EndUnavailable)
    group LinkError is Equatable, Formattable
        kind:    LinkErrorKind
        message: String = ""
    end LinkError

    function take_sender(link: Link(Out, In)) return Result(RemoteSender(Out), LinkError)
        require none
        ensure  none
    function take_receiver(link: Link(Out, In)) return Result(RemoteReceiver(In), LinkError)
        require none
        ensure  none
    function send(end: RemoteSender(T), value: T, deadline: Instant) return Result(Streams.ByteOffset, LinkError)
        require none
        ensure  none
    function receive(end: RemoteReceiver(T), deadline: Instant) return Result(T, LinkError)
        require none
        ensure  none
```

<!-- R-17-LINK-1, robust, E_TYPE -->
**Message types.** Each of a link's two message types must be
wire-encodable (R-13-SEND-3) with a finite maximum encoded size: every
collection it holds is bounded (R-17-BOUNDED-1). A link type naming
another type is a compile error. The bound lets a receiver reject an
oversized frame before reading it, so a peer cannot make it read
without limit. Where a function returns a `Link(Out, In)` with `Out`
and `In` free, the declared type of the binding it initialises fixes
them.

<!-- R-17-LINK-2, normal -->
**Ends.** `take_sender` and `take_receiver` each move one end out of a
link, once; a second take is `EndUnavailable`. One task can send while
another receives. Releasing the `Link` releases the ends not taken.
Releasing a `RemoteSender` ends the stream of values in that direction:
the peer's receive returns `Closed` once it has the values sent before.
The transport closes when both ends of both programs are released or
the link is lost.

<!-- R-17-LINK-3, normal -->
**Handshake.** Before either end exists, each program sends its wire
version and the layout fingerprints (R-17-LINK-4) of the type it sends
and the type it receives, and checks the peer's. A different wire
version is `VersionMismatch`; a peer that sends a type other than the
one received here, or receives a type other than the one sent here, is
`TypeMismatch`. A program built from a different definition of a
message type therefore fails at the start, never mid-conversation.

<!-- R-17-LINK-4, normal -->
**Fingerprints.** The layout fingerprint of a type is a digest the
compiler computes from the type's layout (§16.11): field order, widths,
bounds, variant tags and nesting, not names. Two types with the same
layout have the same fingerprint and the same encoding, and are the
same message type on the wire; two layouts that differ have different
fingerprints, a digest collision aside.
Wire version 1 uses SHA-256 over the canonical layout description.

<!-- R-17-LINK-5, normal -->
**Send and receive.** `send(end, value, deadline)` encodes `value` by
its layout and hands the whole frame to the link, returning the frame's
size in bytes, including the length prefix and marker. An input that
cannot be encoded by its layout returns `DecodeFailed` and leaves the
link usable. A send returns `TimedOut` when the link cannot accept the frame by
`deadline`; a value is handed whole or not at all, and a timed-out send
leaves the link usable. Handed is not received: a value handed before
the link is lost may or may not have reached the peer, and nothing
reports which. `receive(end, deadline)` returns the next value, in the
order the peer sent them, or:

- `Closed` once the peer has released its `RemoteSender` and every
  value it sent has been received;
- `TimedOut` when no value arrives by `deadline`, the link staying
  usable;
- `LinkLost` when the transport ends otherwise — the peer program ended
  or failed, or the connection broke — on this and every later
  operation of the link, in either direction;
- `DecodeFailed` when the bytes received are not a valid encoding of
  the type or exceed its maximum size; the link is then lost.

A `RemoteReceiver` may be a branch of `select` (§13.3); the branch
delivers the `Result` its `receive` would return.

<!-- R-17-LINK-6, normal -->
**Wire.** A link's bytes are frames of the length-delimited framing of
§17.35.1. The first frame each way is the handshake; each later frame
is a value's layout encoding, or the end of the values in that
direction. The encoding is canonical (R-16-LAYOUT-6), so a link means
the same on every platform and between builds of different compilers.
The wire belongs to the runtime: no program reads or writes it.

A version 1 handshake payload is one version byte (`1`) followed by
the 32-byte outgoing layout fingerprint and the 32-byte incoming
layout fingerprint. After the handshake a payload starts with one
marker byte. Marker `1` is followed by the value's layout encoding,
which may be empty. Marker `0` with no following bytes ends that
direction.
