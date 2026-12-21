## 17.39 Service gateways

<!-- R-17-SERVICE-1, normal -->
The common service gateway API consists of bounded process acquisition
and channel ownership in `Process` (§17.33.3), connections and links
in `Net` (§17.12), and the framing of §17.35.1. Worker settings are
values. The existing §12.14 provider binding selects a Brava adapter
when a package uses separate slots. The adapter selects and validates
the service's protocol. These API and lifecycle rules apply together
with the process boundary in §16.12.

<!-- R-17-SERVICE-2, normal -->
`Service.WorkerProgram` specifies the argument vector, environment,
optional shutdown grace, and its `Process.Containment` (§17.33.2).
`exchange_framed_worker(worker, greeting, request, maximum, deadline)`
starts one worker, which inherits only its standard streams
(R-17-PROC-7). Its stdin and stdout are wired to channels
(R-17-PROC-10) and its diagnostics are inherited. It expects one exact
greeting frame, writes one request frame, and reads one reply frame,
in the length-delimited framing of §17.35.1. The maximum bounds every frame.
One absolute deadline bounds startup and both directions of the
exchange. Scope release reaps the worker before the call returns.

<!-- R-17-SERVICE-3, normal -->
`LaunchFailed`, `PipeFailed`, `AdmissionFailed`, and `RequestNotSent`
report failure before passing the request to the transport. A failed
send or missing, truncated or oversized reply is `ReplyUncertain`.
The adapter validates reply contents and interprets the service
outcome. A framed worker may complete an operation before losing its
reply. The exchange performs no automatic replay.
