# 34. Out-of-process service gateways

[§16.12](../spec/16_gateways.md#1612-out-of-process-service-adapters)
specifies the boundary. This chapter works through the use cases and
proposes a common implementation. Public package names, signatures and
wire encodings follow qualification of the examples below.

## 1. Use cases and failure traces

### Command-line converter

Brava starts a process per conversion. The adapter supplies the input,
closes the input stream, drains output and diagnostics, and waits for
the exit status. It publishes the converted document once it has both
a successful exit and a complete, validated result.

A child can fill its diagnostics pipe while Brava is still writing
input. The adapter must service both directions, including diagnostics,
within the operation's limits. A timeout, non-zero exit or truncated
result fails the conversion. EOF on stdout can precede any of those
outcomes. Partial output remains unpublished. A retry starts a new
invocation and is suitable for a conversion whose only intended effect
is the output Brava publishes.

### SQLite worker

Brava starts a worker for the application. The worker opens and owns
the database connection. The `Db` adapter sends statements and typed
parameters, receives bounded row batches, and reserves a connection
across an explicit transaction. The worker supplies connection and
cursor identifiers for that session.

If the worker exits after commit and before the reply arrives, the
adapter invalidates the session's handles and reports an unknown commit
outcome. Reopening the database starts a fresh session. Where the
application requires safe retries, it can record an operation identifier
in the same transaction and inspect that record before replay. The
same ambiguity applies to writes committed by a single statement.

### Existing remote service

A client connects to an already running database or job queue,
establishes the protocol's required peer identity and authentication,
and sends a request in the peer's existing format. The peer owns its
process lifetime. Closing the connection releases local resources.

A failed connection or rejected authentication precedes the service
request. A lost reply after job submission can leave a job running.
Reconnect and use the job's stable identifier or a protocol-defined
status query when available. The transport can retry connecting under
its connection policy. Replaying a submitted operation requires the
service's delivery or idempotency contract.

### File or device events

The client subscribes and receives messages initiated by the source.
The adapter delivers them through a bounded queue. A source that
supports replay supplies a sequence position or resume token.

A slow consumer can fill the queue. Backpressure is useful only when
the source or its protocol can honour it. After a queue overflow or a
disconnect, replay from the last confirmed position where supported.
Otherwise the client reports a gap and rebuilds its view from a
snapshot or rescan where one exists. File watches and transient device
events can therefore expose different recovery guarantees.

### GUI worker

The worker owns the toolkit, event loop and window objects. Brava
sends commands and receives UI events in both directions. The worker
handles operations that must return synchronously on its own thread.
Questions that can wait become explicit requests and responses.

If the worker exits, its windows and session identifiers are gone.
The application can start a new worker and rebuild the UI from its own
state. It must discard messages and identifiers from the old session,
even if the new worker happens to reuse the same numeric values. A
command timed out mid-session may already have taken effect. The
protocol may provide a state query or a command acknowledgement.

### Media and large files

The client and worker transfer bounded chunks. The receiver controls
how much output can queue, and the protocol distinguishes a complete
result from partial data. Offline processing can wait within a budget.
Live playback assigns a deadline to the work that feeds each interval.

A worker that stops reading eventually fills an OS buffer. A slow
worker can also miss a playback deadline while the connection is
healthy. Offline processing can fail the operation and discard the
unfinished result. Live playback needs a service decision such as
dropping a frame or ending the stream. Measure throughput and latency
with OS pipes or sockets before committing to a real-time profile.

### Third-party document parser

The launch configuration grants the worker access to its input and
places it under explicit resource and permission limits. Brava passes
the document as bytes or through a deliberately granted file capability.
The adapter validates the returned structure before use.

A worker can crash, exceed a resource budget, emit malformed data, or
attempt to access another file. Brava treats malformed results as
ordinary errors, stops a worker that exceeds its deadline, and relies
on host policy to enforce the requested access restrictions. If the
platform cannot apply a required restriction, fail before launching.
Process isolation protects the address space. The worker's platform
permissions determine which other resources it can affect.

## 2. Common design

```text
                       Brava process                        Separate process
 App -> typed client -> launch or connect adapter
          |                       |                         worker or service
          |              Process / Net -> OS pipe or socket <-------> |
          +--------- service protocol over bounded transport ---------+
```

| Part | Responsibility |
|---|---|
| `Process` and `Net` | Start a fresh process image or open a socket, acquire handles, and perform OS I/O through permitted interfaces. |
| Shared session code | Own local resources, service both directions, apply buffer limits and deadlines, and make EOF, partial transfer, exit and timeout observable. A launched session also supervises its child. |
| Typed service adapter | Choose the protocol, encode and validate messages, correlate replies where the protocol requires it, and determine what completion, cancellation or loss of a session means. |
| Worker or existing service | Own remote state, perform the operation, and return results according to the selected protocol. |

We can compose this from `Process` children and pipes, `Net` connections,
and the `Streams` byte contracts. The initial shape is two acquisition
paths. A launched session owns the process and its pipes. A connected
session owns the connection. Scoped ownership covers partial startup
and teardown. Closing one direction, receiving EOF, observing process
exit and receiving a complete reply are distinct events. The adapter
defines which events establish success for its service.

### Provider configuration

The existing `is separate` mechanism selects a Brava adapter at link
time. Configuration supplied to that adapter identifies a worker
executable and argument vector or an existing peer. It also supplies
the bounds, deadlines and launch restrictions the client needs. Peer
identity requirements belong with the selected protocol and transport.
The adapter makes compatibility checks before accepting work where
the protocol supports them. This allows several configured connections
to use one compiled adapter and a scripted Brava provider to exercise
its callers in tests. The first implementation can keep registration
typed and service-specific while the shared configuration fields are
being qualified.

### Protocols and failure reporting

For a worker protocol that Brava defines on both sides, begin with
bounded, length-delimited messages and an explicit version check.
The existing `Protobuf` framing operations are a candidate for stream
framing. Payload encoding and message types are protocol choices.
A SQLite provider and a SQL Server provider can implement the same
database protocol. A converter's existing stdout format and a remote
service's existing protocol use their own framing and startup sequence.

The shared layer can report a partial write or local cancellation.
The service layer can report a definitive rejection, successful
completion, acknowledged cancellation, or an unknown outcome as its
protocol permits. The client binds a reply and any remote handle to the
session that created it. Late replies can be drained and discarded where
the protocol supports that, or the client can retire the session when
continuing would leave framing or ownership ambiguous.

## 3. Qualification and design decisions

Use four implementations to qualify the common layer before freezing
the public API. Run the transport and lifecycle cases on Windows and
Linux, and exercise the typed decoders with scripted peers.

| Reference implementation | Acceptance evidence |
|---|---|
| Command-line converter | Valid output, simultaneous input and diagnostics, partial output with failure, timeout during transfer, and child cleanup after cancellation. |
| SQLite worker | Typed parameters and row batches, transaction sequencing, rejected malformed or oversized frames, and worker loss both before and after commit. |
| Event source | Unsolicited events, a full receiver queue, a visible gap, replay when supported, and stale messages after resubscription. |
| Existing remote service | Authentication failure, disconnect before submission, lost reply after acceptance, and reconnect without replaying an uncertain request. |

For both launch and connect, exercise short reads and writes, arbitrary
stream partitions, EOF partway through a message, partial acquisition,
and shutdown while a transfer is pending. Check that memory stays within
the configured bounds and that each local handle is released exactly
once. A worker with a required permission policy needs a separate launch
test on each platform that claims support for that policy.

The remaining use cases expose requirements to revisit once the base
works. A composable event loop may call for bidirectional dispatch.
Media may expose a need for larger batches or a transport suited to
its latency budget. Permission profiles and process-tree supervision
need platform evidence before they become portable API promises.
### First library design

Use two resource types for acquisition. A worker session owns the child
and the granted pipe endpoints. A connected session owns the connection
and releases it independently of the peer's lifetime. Both expose byte
input and output through the existing `Streams` contracts. Keep
diagnostics and process exit status on the worker session. A caller that
observes stdout EOF can still drain diagnostics and collect exit status.
These roles use the existing scoped `Process.Child` and
`Net.TcpConnection` declarations. The common gateway API is fixed in
§17.39. `Service.exchange_framed_worker` is the single-request profile
for workers that implement compatible length-delimited framing.

Use the existing manifest binding to choose an adapter and typed
run-time settings to choose a worker or endpoint. A worker descriptor
names the executable, arguments, environment, and any required launch
restrictions. A connected adapter takes the endpoint and whatever peer
identity or authentication its protocol requires. An application can
open several differently configured sessions through the same adapter.
This requires the existing provider mechanism and ordinary Brava values.

Use the `Protobuf` length-delimited frame format as the starting point
for new worker protocols over byte streams. The bound is chosen by the
typed adapter. Each protocol defines its own version exchange, payload
schema, and result types. The converter and HTTP reference cases keep
their existing formats. For the first database provider, allow one
outstanding request per connection. A transaction reserves that
connection until commit or rollback. Subscriptions have bounded queues
and can receive unsolicited events independently of request completion.
An adapter that needs several in-flight operations must define how it
correlates replies and retires identifiers after cancellation or loss.

The lifecycle implementation carries absolute deadlines through both
pipe and socket transfers. A bounded stream can therefore use the
existing framing operations while preserving the original deadline.
Release closes unclaimed input, allows a configured grace period, and
waits for native termination before discarding the process handle. A
cancelled task proceeds to forced shutdown without consuming a pending
cancellation in cleanup. The OS still has to complete its launch and
termination calls. Windows starts a deadline-bound child suspended so
it can refuse to run the image if the native launch call returns late.

The launch policy distinguishes handle inheritance from tree containment.
Windows filters inherited handles and can contain a tree in a job.
Linux can restrict inherited descriptors and rejects a tree-containment
request because ordinary process groups permit escape. These policies
leave access to files or networks governed by the worker's OS identity.

The reference scenarios use an outer watchdog. The lifecycle cases also
check an expired startup, a blocked pipe read, a partial frame over a
live socket, and shutdown after a worker receives EOF. The SQLite runner
supplies an extra handle to the Brava process and the worker verifies
that it did not inherit the handle. The four scenarios pass with
proof checking enabled on Windows and Linux. The Linux qualification
uses a runtime built in an isolated checkout, with that checkout's TLS
error handling for its existing HTTP dependencies. The bounded process and
connection operations are recorded in §17.33.1 and §17.35. `Sql` is the
first adapter over the common API. It exchanges an atomic batch with a
database worker so the connection and transaction have one owner and
one deadline. SQL Server can supply the same exchange with its own
driver and SQL dialect.
