## 17.50 HttpServer

<!-- R-17-HTTPD-1, normal -->
`HttpServer` serves HTTP/1.1 and HTTPS to clients on behalf of
*services*: business applications written as ordinary Brava programs
that receive typed requests and return typed replies. A deployment is
a tree of processes:

```text
supervisor (the deployment's main program)
 └─ front end                         one process, owns every connection
     ├─ worker pool of service A      linked children, one pool per service
     ├─ worker pool of service B
     └─ ...
```

- The **supervisor** reads the configuration, validates the whole of it
  (R-17-HTTPD-3), starts the front end as a linked child (R-17-PROC-13)
  and sends it the configuration over the link. It restarts the front
  end when it ends unexpectedly, forwards each new configuration version,
  and asks the front end to drain at shutdown. It opens no socket, holds
  no private key and runs no service code.
- The **front end** owns everything that touches the network or a
  secret: listeners, TLS, parsing, limits, routing, authentication,
  CORS, static content, rate limits, and the check of every reply. It
  reads its own server identities (R-17-NET-15), so a private key never
  crosses a link. It starts and supervises each service's worker pool.
- A **worker** is a Brava program that serves one service. It receives
  `ServiceRequest` values and returns `ServiceReply` values over its
  link to the front end, through `serve_worker` (R-17-HTTPD-6). It sees
  no socket, no TLS state, no credential and no other client.

Separate address spaces are the default because a fault or a compromise
in service code then reaches nothing the front end protects: no key, no
other client's connection and no credential. A service whose whole work
is static content is served by the front end itself (R-17-HTTPD-12).

```brava
package HttpServer is
    use Net
    use Process
    use Concurrent    # Link
    use Time          # Duration, Instant
public

    MAX_CONTENT = 16_777_216             # largest request or reply content on a link
    MAX_FIELDS = 32                      # declared header fields per request
    MAX_ROUTE_PARAMETERS = 16

    type Method is (Get, Head, Post, Put, Delete, Options, Patch)
    type StatusCode is 100..599
    type Content is BoundedList(Byte, MAX_CONTENT)
    type FieldName  is BoundedString(64)
    type FieldValue is BoundedString(8_192)
    type ClientKey  is BoundedString(64)
    type RequestId  is BoundedString(64)
    type TraceParent is BoundedString(55)
    type IdempotencyKey is BoundedString(255)
    type IdentityName is BoundedString(255)
    type RouteText is BoundedString(8_192)
    type QueryText is BoundedString(8_192)
    type FieldList is BoundedList(Field, MAX_FIELDS)
    type ParameterList is BoundedList(Field, MAX_ROUTE_PARAMETERS)

    group Field is
        name:  FieldName
        value: FieldValue
    end Field

    type Identity is
        (Anonymous,
         Certificate(name: IdentityName),      # a verified client certificate
         Token(subject: IdentityName))         # a verified session or bearer token

    group ServiceRequest is
        method:      Method
        route:       RouteText                 # the matched route pattern
        parameters:  ParameterList
        query:       QueryText
        fields:      FieldList                 # declared fields only
        identity:    Identity
        client:      ClientKey
        request_id:  RequestId
        trace:       @TraceParent
        idempotency: @IdempotencyKey
        deadline:    Instant
        content:     Content                   # validated in the declared media type
    end ServiceRequest

    group ServiceReply is
        status:  StatusCode
        fields:  FieldList
        content: Content
    end ServiceReply

    type Event is BoundedList(Byte, 65_536)    # one Server-Sent Events message

    # Workers

    MAX_EVENTS = 2_147_483_647
    type EventNumber is 1..MAX_EVENTS
    type Handler is function(ServiceRequest) return ServiceReply impure panics any
    type EventSource is function(ServiceRequest, EventNumber) return Event impure panics any

    function serve_worker(handler: Handler, deadline: Instant)
        return Result(Boolean, Process.ProcessError)
        require none
        ensure  none
    function serve_event_worker(handler: Handler, events: EventSource, deadline: Instant)
        return Result(Boolean, Process.ProcessError)
        require none
        ensure  none
    function decode(request: ServiceRequest) return Result(T, ServiceReply)
        require none
        ensure  none
    function reply(status: StatusCode, value: T) return ServiceReply
        require none
        ensure  none

    # Front end and supervisor

    function run_front_end(deadline: Instant) return Result(Boolean, Process.ProcessError)
        require none
        ensure  none
    function supervise(configuration_path: String) return Result(Boolean, Process.ProcessError)
        require none
        ensure  none
end HttpServer
```

`decode` and `reply` are generic in `T`, the service's own request or
reply type, fixed by the declared type of the binding (as for
R-17-LINK-1); `T` must be a bounded type with a JSON mapping (§17.25).
`supervise` runs the supervisor from a configuration file
(R-17-HTTPD-3); `run_front_end` is the front end's whole program, which
receives its configuration over its parent link.

<!-- R-17-HTTPD-2, normal -->
**Every scale from one configuration.** The same front end serves a
single machine and a fleet. A front end holds no state that another
front end needs: no session store (tokens are self-contained,
R-17-HTTPD-11), no request tied to the connection that carried it, and
rate limits that are local to each front end (R-17-HTTPD-14). Each node
runs its own supervisor and front end, front ends sit behind any
standard load balancer, and workers may be local children or remote
Brava programs reached by `connect_link` (R-17-NET-11). Every boundary
between nodes uses a standard protocol: HTTP/1.1, TLS 1.3, PROXY
protocol version 2 and typed links over mutual TLS. Pool sizes, queue
bounds, limits and listeners are configuration values, so capacity
changes never need code changes.

### 17.50.1 Configuration

<!-- R-17-HTTPD-3, normal -->
**Configuration.** The configuration is one file in a strict JSON
format, read and validated whole by the supervisor, and passed to the
front end as one bounded typed value with a version number. It lists:

- **Listeners**: address, port, and for HTTPS the identities (pairs of
  chain and key file paths) and the host names each serves. Plain HTTP
  listens only on a loopback address unless the configuration states
  otherwise for a listener explicitly.
- **Trusted balancers**: the addresses allowed to send a PROXY protocol
  header (R-17-HTTPD-14).
- **Services**: each one's declaration (R-17-HTTPD-4).
- **Limits** where the defaults of R-17-HTTPD-13 and R-17-HTTPD-14 are
  changed.

A configuration that fails validation is refused whole with a message
naming the first failure, and nothing starts (or, on reload, the running
version stays). Validation refuses, among the rest: an unknown field; a
route claimed by two services; a CORS policy that R-17-HTTPD-10 forbids;
a redirect host list that is not a list of DNS names; a limit outside
its allowed range; a service whose worker program cannot be located.

**The file.** The file is one JSON object (RFC 8259) in UTF-8, at most
1 MiB, with no duplicate member and no member that this list does not
name. A member marked optional takes the default given; every other
member is required. Durations are whole numbers of milliseconds or
seconds, as the member's name says.

```text
{ "version": 1,                                   1 .. 2^31-1, grows on each reload
  "listeners": [                                  1 .. 64
    { "address": "127.0.0.1", "port": 8080,       an IP literal and a port, 1 .. 65535
      "hosts": ["example.test"],                  1 .. 64 DNS names this listener serves
      "identities": [                             optional; present means HTTPS, 1 .. 16
        { "chain": "site.pem", "key": "site.key" } ],
      "public_plain": false } ],                  optional, default false
  "balancers": ["10.0.0.5"],                      optional, default none; IP literals
  "front_ends": 1,                                optional, 1 .. 1024, default 1 (R-17-HTTPD-14)
  "drain_seconds": 30,                            optional, 1 .. 3600, default 30
  "counters": { "address": "127.0.0.1", "port": 9090 },   optional; a loopback address
  "limits": {                                     optional; each member optional
    "connections_per_client": 64,                 1 .. 65536
    "connections": 10000,                         1 .. 1048576
    "handshakes_per_second": 20,                  1 .. 10000
    "handshake_burst": 40,                        1 .. 100000
    "buckets": 1000000 },                         1024 .. 16777216
  "services": [                                   1 .. 256
    { "name": "orders",                           1 .. 64 characters, a lower_snake word
      "routes": [ { "host": "example.test", "path": "/orders/{id}" } ],
      "methods": ["GET", "POST"],
      "media_type": "application/json",           optional, default none
      "fields": ["If-Match"],                     optional, 0 .. MAX_FIELDS field names
      "body_limit": 65536,                        optional, 0 .. MAX_CONTENT, default 0
      "authentication": { "token_verifier": "<base64 Ed25519 public key>" },
                                                  optional; or { "client_certificate": "anchors.pem" }
      "rate": { "per_second": 10, "burst": 20 },  optional; 1 .. 100000 each
      "pool": { "program": "orders", "arguments": [],
                "workers": 4,                     1 .. 1024
                "queue": 64,                      0 .. 65536
                "queue_deadline_milliseconds": 1000 },   1 .. 600000
      "reply_deadline_milliseconds": 5000,        optional, 1 .. 600000, default 60000
      "cors": { "origins": ["https://app.example.test"], "methods": ["GET"],
                "fields": [], "credentials": false, "max_age_seconds": 600 },   optional; max_age 0 .. 86400
      "redirect_hosts": [],                       optional, DNS names
      "static": "site",                           instead of "pool": a directory
      "events": [ { "path": "/feed", "lifetime_seconds": 3600 } ] } ] }   optional; lifetime 1 .. 86400
```

- A service has exactly one of `pool` and `static`; `pool` may hold
  `"remote": [{ "host", "port", "peer_name" }]` instead of `program`,
  `arguments` and `workers` (R-17-HTTPD-2).
- `methods` are the upper-case tokens of `Method`. A route's `path`
  starts with `/`; each segment is literal or a whole `{parameter}`
  segment, at most `MAX_ROUTE_PARAMETERS` per route. Every route `host`
  is one of the `hosts` of some listener, and each `hosts` entry of an
  HTTPS listener is named by one of its identities.
- A listener without `identities` on an address that is not loopback
  needs `"public_plain": true`; `public_plain` on a listener with
  `identities` is refused.
- Paths in `chain`, `key`, `client_certificate` and `static` are
  relative to the configuration file's directory.

Validation also refuses, in the order of the members: two listeners, or
the `counters` endpoint and a listener, on one socket (the same port on
the same address or on a wildcard address); a balancer named twice; a
service name used twice; two routes with the same host whose patterns
match the same paths (patterns that differ only in parameter names); a
static service with a method other than `GET` and `HEAD`, a
`media_type`, a `body_limit` above 0 or `events`; a `body_limit` above 0
without a `media_type`, and a `media_type` with a `body_limit` of 0; the
field `Authorization` in `fields` of a service with `token_verifier`
(the token never reaches a worker); a `rate.burst` below `front_ends`;
an `events` path that is not a pattern of one of the service's routes,
or is named twice. The supervisor also locates each `program`, and the
standard front-end program `brava_http_front_end`, as `Process.locate`
does. The rule that each host of an HTTPS listener is named by one of
its identities needs the certificates, so the front end applies it when
it loads them (a `*.` name stands for exactly one label), and refuses
the version otherwise.

**Reload and drain.** The supervisor reads the file again each second;
a changed text that passes validation is forwarded over the link as the
next version, and a refused one is reported on standard error while the
running version stays. The front end applies it to connections accepted
afterwards; connections in flight finish under the version they started
with. Identities are loaded from their files at each reload, so certificate
rotation is a reload. A version whose number does not grow, or that
changes the listeners or the `counters` endpoint (address, port, or
whether a listener has identities), is refused: changing the set of
listeners needs a restart. Draining stops accepting and takes no new
version; a request that reaches the queue while the front end drains is
`503` with `Retry-After: 1`. Requests in flight finish until the drain
deadline, `drain_seconds` after the drain began, and the front end then
ends; the supervisor ends it after that deadline. The end of the
supervisor ends the front end's parent link, which is the front end's
order to drain (R-17-PROC-12). A front end that ends unexpectedly is
restarted with the running version after a backoff from 100 ms doubling
to 30 s, reset once a front end has run for 30 s; one that refuses or
ends before it applies the first version ends `supervise` with `Err`.

<!-- R-17-HTTPD-4, normal -->
**Service declaration.** Each service declares everything the front end
needs to answer on its behalf without waking a worker:

| Field | Meaning |
|---|---|
| `name` | Unique within the configuration |
| `routes` | Host names and path patterns; a pattern is literal segments and named `{parameter}` segments |
| `methods` | The methods accepted, a subset of `Method` |
| `media_type` | The request content's media type: `application/json`, `application/x-www-form-urlencoded`, `application/octet-stream` or none |
| `fields` | Request header fields passed to the worker, at most `MAX_FIELDS` |
| `body_limit` | Largest request content, at most `MAX_CONTENT` |
| `authentication` | `None`, `ClientCertificate(anchors)` or `TokenVerifier(key)` (R-17-HTTPD-11) |
| `rate` | Requests per second and burst for each client key |
| `pool` | Worker program and arguments, number of workers, queue bound, queue deadline; or `remote` link endpoints |
| `reply_deadline` | Longest time a worker may take for one request |
| `cors` | The CORS policy (R-17-HTTPD-10), or none |
| `redirect_hosts` | Hosts other than the request's own that a `Location` may name |
| `static` | A directory the front end serves itself (R-17-HTTPD-12), instead of a pool |
| `events` | Routes whose reply is an event stream, with the longest stream lifetime (R-17-HTTPD-9) |

### 17.50.2 Services and workers

<!-- R-17-HTTPD-5, normal -->
**Pools.** The front end starts each service's pool as `Contained`
linked children (R-17-PROC-8, R-17-PROC-13) and owns them. A request
waits in the service's queue, bounded by the declared queue bound, until
a worker is free; it then goes to that worker over the worker's link.

- **One request at a time per link.** The front end sends the next
  request on a link only after the previous reply has arrived, so a
  reply can only belong to the request before it. A service's
  concurrency is the number of its workers.
- A request still queued at its queue deadline, or arriving at a full
  queue, gets `503`.
- A worker that ends, or whose link is lost, while it holds a request
  gives that request `502`. A worker that has not replied by the reply
  deadline gives `504`; the front end then ends the worker and starts a
  replacement. **A request is never sent twice**: after `502` or `504`
  the outcome is unknown, and only the client may repeat it, with an
  `Idempotency-Key` for the service to recognise.
- A client that disconnects does not stop its request: the worker
  finishes and the reply is discarded.
- Failed workers are restarted with exponential backoff, from 100 ms to
  30 s. While a service has had more failures than successes over its
  last 32 requests, it is *degraded*: new requests get `503` at once
  instead of waiting in its queue, and one request in 32 is let through
  to test recovery.
- When the front end ends, its pools end with it (R-17-PROC-8).

The pool's rules in detail:

- Each worker has a life number, renewed at every start; a report from
  an earlier life (a late reply, a late end) changes nothing. A reply is
  taken only from the worker that holds that request, so it can never
  answer another one.
- The backoff is the pool's: a failed worker is started again after it,
  and it then doubles, from 100 ms up to 30 s; a reply resets it to
  100 ms.
- Over the last 32 outcomes, a reply is a success; a `502`, a `504`, a
  handler panic, and any other worker that ends on its own are
  failures. An event stream that the front end cuts (the client left,
  the response was to `HEAD`, an event failed its check, the lifetime
  passed) ends its worker without counting as a failure.
- A `503` from a full queue or a queue deadline carries
  `Retry-After: 1`; one from a degraded service carries the pool's
  current backoff in whole seconds, rounded up (1 to 30). Every pool failure closes the
  connection, and its record adds `failure=` and the cause:
  `queue_full`, `queue_deadline`, `degraded`, `worker_ended`,
  `reply_deadline` or `handler_panic` (R-17-HTTPD-15).
- A worker's link carries a `WorkerRequest` (the `ServiceRequest` with
  the time left until the reply deadline in place of the `Instant`,
  which is local to a process, and whether the route is an event route)
  and brings back `WorkerMessage` values: the reply, the events of a
  stream, or the news that the handler panicked.

The pools are reachable from Brava as well as from the front end, so a
test or another front end drives them with the same code:

```brava
    type PoolAnswer is
        (Ticketed(ticket: TicketNumber),
         Answered(reply: ServiceReply),
         Unanswered(cause: FailureCause, retry: RetrySeconds),   # 500, 502, 503 or 504
         EventArrived(event: Event),
         StreamClosed)

    function pool_setting(service: Service, program: String) return @PoolSetting
    function start_worker_pool(scope: TaskScope, setting: PoolSetting) return SharedSender(PoolInput)
    function submit(pool: SharedSender(PoolInput), request: ServiceRequest, stream_seconds: @StreamSeconds)
        return PoolCall
    function next_answer(call: PoolCall) return PoolAnswer
    function cut(pool: SharedSender(PoolInput), call: PoolCall)
```

`pool_setting` reads a local pool's setting from a service and its
located program (`NONE` for a remote pool or a static service);
`start_worker_pool` starts the pool in `scope`, which ends it;
`submit` hands a request to the pool and returns once the pool has
given it a ticket; `next_answer` gives the call's answers in order (the
reply or the failure; after a reply that opened a stream, its events,
then `StreamClosed`); `cut` ends a stream early. The decisions are taken
by `HttpServerPool`, a pure state machine over the scripted clock or
the real one, so the scripted front end and the front end share them.

<!-- R-17-HTTPD-6, normal -->
**Workers.** A worker calls `serve_worker(handler, deadline)`: it takes
its parent link (R-17-PROC-13) by `deadline`, then receives each
`ServiceRequest`, calls `handler`, and sends back the `ServiceReply` it
returns, until the link ends, which is `Ok(TRUE)`. A handler is business
code: its type is `impure panics any`, so it may reach a database or a
file, and it may panic. A panic in `handler` is answered with the
front end's `500` and the worker ends with `Ok(FALSE)`, so the pool
replaces it with a fresh process; task cancellation passes through.
A service with event routes calls `serve_event_worker(handler, events,
deadline)`: after a `200` reply on an event route the worker sends
`events(request, 1)`, `events(request, 2)` and so on, until one is
empty (R-17-HTTPD-9); a panic in `events` ends the stream and the
worker. `serve_worker` ends every stream at once with an empty event.

- `decode(request)` turns the request content into the service's own
  type `T`. Content that is not valid in the declared media type is
  `Err` holding a `400` reply; content that is valid but does not fit
  `T` (a missing member, a value outside its range, an unknown member)
  is `Err` holding a `422` reply. Business code therefore handles only
  values of its own types. The content is read by the JSON mapping of a
  bounded type (`Json.decode_as`, §17.25.1): content that is not UTF-8 or
  not one JSON text (a duplicate key included) is the `400`, and each
  misfit of R-17-JSON-8 (a missing or unknown member, a value outside its
  type) the `422`. Each reply carries `Content-Type: application/json`
  and the content `{"misfit":"<misfit>","path":"<member path>","detail":"<detail>"}`,
  path and detail cut to 1024 characters.
- `reply(status, value)` encodes a value of the service's reply type as
  JSON content (`Json.encode_as`, R-17-JSON-11) with that status and the
  field `Content-Type: application/json`. Content longer than
  `MAX_CONTENT` bytes is a panic, which the front end answers `500`.
- The front end checks content syntax before a request is queued (`400`
  and `415` there need no worker), so `decode` meets malformed content
  only from a front end of another build, which the link's fingerprint
  check refuses first (R-17-LINK-3).

### 17.50.3 Requests

<!-- R-17-HTTPD-7, robust -->
**Parsing.** The front end parses requests with the client parser's
rules (R-17-NET-7) in the server direction, and rejects every ambiguity
instead of repairing it. Each failure ends with the response named, and
the connection closes after it.

- The request line is `method SP target SP HTTP/1.1`, with no empty
  line before it. Its parts are checked in order once its CRLF has
  arrived: a version that is not `HTTP/` DIGIT `.` DIGIT is `400` and
  another version than `HTTP/1.1` is `505`; then a method token outside
  `Method` is `501` (a token longer than 32 octets is refused as soon as
  it is seen); then the target. Anything else malformed is `400`.
- The target is origin-form (RFC 3986 `absolute-path [ "?" query ]`,
  percent-encoding well formed), or `*` with `OPTIONS`; any other form,
  absolute-form included, is `400`. A target over 8 KiB is `414`. Percent-encoding is decoded once,
  after routing has split the path into segments; an encoded `/` or NUL
  in a segment is `400`, and so is a segment that is not UTF-8 after
  decoding or that is `.` or `..`.
- Exactly one `Host` field is required, holding a DNS name or a
  bracketed IPv6 literal and an optional port of at most 65535 (`400`
  otherwise); the port is not compared. A `Host` the accepting
  listener does not serve is `421`, so an IP literal is always `421`. Over HTTPS, a `Host` outside the names of
  the identity the handshake used is `421` (R-17-NET-17).
- Lines end in CRLF; a bare CR or LF is `400`. Field names are tokens
  with no whitespace before the colon; values hold visible octets, SP,
  HTAB and obs-text only, so any other control octet (CR, LF and NUL
  among them) is `400`, and so is obsolete line folding. The header section is at most 64 KiB and 100
  fields (`431`).
- Framing is `Content-Length` or `Transfer-Encoding: chunked` exactly.
  Both together, `Content-Length` values that are not one decimal number
  (repeated identical values are one), a `Transfer-Encoding` list that
  is malformed, holds an empty element or names more than one coding,
  or malformed chunks are `400`; a well-formed list naming a coding
  other than `chunked` is `501`. A chunk-size line is at most 1 KiB and
  16 hex digits, extensions are parsed and ignored, and trailer fields
  are parsed under the header limits and discarded. Content beyond the service's
  `body_limit` is `413`, from `Content-Length` before reading or from
  the running count while reading chunks.
- `Expect: 100-continue` is honoured by reading the content without
  sending `100`; any other expectation is `417`. `Upgrade` is ignored.

<!-- R-17-HTTPD-8, normal -->
**Order of checks.** The cheapest refusal comes first, so hostile
traffic costs as little as possible: connection limits at accept, then
the TLS handshake, then the request line and header limits, then `Host`
and routing (`404`, `421`), the method (`405`), authentication (`401`),
the rate limit (`429`), content limits and media type (`413`, `415`),
content syntax (`400`), and only then the queue (`503`) and the worker.
The front end answers a CORS preflight (R-17-HTTPD-10) after routing and
before the method check, since a browser sends it without credentials;
`OPTIONS *` is answered after `Host` with `204` and an `Allow` listing
the methods of every service with a route on that host, and `OPTIONS`.
A static request (R-17-HTTPD-12) passes the same checks and is then
served by the front end, also while it drains: it reaches no queue. A
rate's token is taken only by a request that is answered or reaches the
queue or the static directory, never by one whose content is still
arriving.

**Content syntax.** Content declared `application/json` is one JSON text
(§17.25). Content declared `application/x-www-form-urlencoded` is empty
or `name=value` pairs joined by `&`: each name is non-empty, each octet
is unreserved, `*`, `+` (a space) or `%` and two hex digits, and each
name and value is UTF-8 once decoded. Any other content is `400`.

### 17.50.4 Replies

<!-- R-17-HTTPD-9, normal -->
**Reply check.** Before sending any byte of a worker's reply, the front
end checks it; a reply that fails is replaced by `500`, and the failure
is logged without the reply's content.

- The status is one a service may send: `200`, `201`, `202`, `204`,
  `205`, `301`, `302`, `303`, `304`, `307`, `308`, `400`, `401`, `403`,
  `404`, `409`, `410`, `412`, `422`, `428`, `429`, `451`, `500`, `501`,
  `503`. Every other code is produced only by the front end, or never.
  The list grows only by named profiles that this section defines; the
  first edition defines none.
- `201` and the redirect codes carry a `Location` that is an absolute
  path or an `https` URL; a URL naming a host other than the request's
  own needs that host in `redirect_hosts`. Every `Location` is checked,
  whatever the status: an absolute path is RFC 3986 `absolute-path
  [ "?" query ]` and does not start with `//`; a URL has a DNS name as
  its host, an optional port and no user information; neither has a
  fragment. `401` carries `WWW-Authenticate`, each value starting with an
  authentication scheme; `429` and `503` carry `Retry-After`, as
  delay-seconds (1 to 10 digits) or an IMF-fixdate.
- `204`, `205` and `304` have no content.
- Reply fields are tokens with valid values, and a worker may not set
  framing or connection fields (`Content-Length`, `Transfer-Encoding`,
  `Connection`, `Date`, `Upgrade`, `Keep-Alive`, and the other hop-by-hop
  fields `Proxy-Connection`, `TE` and `Trailer`) or CORS fields
  (`Access-Control-*`); the front end writes those itself. `Location`,
  `Retry-After` and `Content-Type` appear at most once.
- The record of a refused reply names the reason, never a field value
  or the content (R-17-HTTPD-15).

**Front-end responses** carry a fixed `text/plain` body naming the
status and nothing taken from the request. Responses to `HEAD` carry
the fields of the `GET` response and no content.

**Event streams.** On a route declared in `events`, a worker's `200`
reply opens a stream: the front end sends `text/event-stream` with
chunked framing, and the worker then sends `Event` values over its link
until it sends an empty event, the client disconnects, or the route's
stream lifetime passes. The worker serves no other request while its
stream is open.

- The reply that opens a stream passes the reply check, has no content
  and no `Content-Type`; the front end writes `Content-Type:
  text/event-stream`, `Transfer-Encoding: chunked` and `Connection:
  close`, and the connection closes when the stream ends.
- An event is one Server-Sent Events message: UTF-8 with no CR and no
  NUL, lines that are each a comment (starting with `:`) or a field
  `data`, `event`, `id` or `retry` (whose value is digits), with no
  empty line inside and at most one line feed at its end. The front end
  ends each event with the empty line and sends it as one chunk.
- An event that fails this check ends the stream: the front end sends
  the last chunk, and ends and replaces the worker. So do a lifetime
  that passes and a client that leaves. A `HEAD` request on an event
  route gets the head of the stream and no events.
- The record of a stream adds `stream=` and how it ended: `finished`,
  `lifetime`, `head`, or `refused_event` with the reason.

### 17.50.5 Policies in the front end

<!-- R-17-HTTPD-10, normal -->
**CORS.** A service's `cors` policy lists allowed origins, methods and
request fields, whether credentials are allowed, and the preflight
cache lifetime. The front end answers preflight `OPTIONS` requests
itself with `204` and adds `Access-Control-*` fields to replies.

- The `Access-Control-Allow-Origin` value is the request's `Origin` only
  when that origin is in the list, and the list holds exact origins: at
  least one, each `http` or `https`, `://`, a lower-case DNS name or a
  canonical IP literal (IPv6 in brackets), and a port only when it is not
  the scheme's default, as a browser serialises an origin (RFC 6454). `*`
  is not an exact origin. The policy's `methods` are methods the service
  declares, and its `fields` are field names, each once.
- The `null` origin is never allowed, and credentials are allowed only
  with an explicit origin list, never with `*`. A policy that breaks
  either rule is refused when the configuration is validated.
- A request whose `Origin` is not allowed gets no CORS fields, so the
  browser blocks it; the front end still answers the request itself.
- A request whose one `Origin` is in the list gets
  `Access-Control-Allow-Origin` naming it, `Vary: Origin`, and
  `Access-Control-Allow-Credentials: true` when the policy allows
  credentials, on every response to it: the worker's reply, a static
  file, and the front end's own answers after routing (`401`, `429` and
  the rest), so a browser application can read them.
- A preflight is an `OPTIONS` request with `Origin` and
  `Access-Control-Request-Method` to a route of a service with a policy.
  Its `204` carries the CORS fields above, with
  `Access-Control-Allow-Methods` (the policy's methods),
  `Access-Control-Allow-Headers` (the policy's fields, when it has some)
  and `Access-Control-Max-Age`, only when the origin is allowed, the one
  requested method is one of the policy's and every requested field is
  one of the policy's (compared without case); otherwise it carries only
  `Vary: Origin`.

<!-- R-17-HTTPD-11, normal -->
**Authentication.** Cryptographic authentication happens in the front
end, and the worker receives only its outcome as `identity`.

- `ClientCertificate(anchors)` requires a TLS client certificate that
  validates against the anchors; its name becomes `Certificate(name)`.
- `TokenVerifier(key)` requires a bearer token in `Authorization`: a
  self-contained token, signed with Ed25519 by a logon service, carrying
  a subject and an expiry. The front end verifies the signature and the
  expiry; the subject becomes `Token(subject)`. The token itself never
  reaches a worker.
- The token is a JSON Web Token (RFC 7519) in compact form, signed with
  EdDSA over Ed25519 (RFC 8037): three parts in base64url without padding
  (canonical, the unused bits zero), joined by `.`. The request carries
  exactly one `Authorization` field: `Bearer` (any case), one or more
  spaces and the token. The signature over the first two parts is checked
  with `key` first, so nothing else of an unsigned token is read. Then the
  header is a JSON object with `alg` equal to `EdDSA` and no member but
  `alg` and `typ` (equal to `JWT`); the claims are a JSON object whose
  `sub` is a string of 1 to 255 characters and whose `exp` is a whole
  number of seconds since 1970-01-01T00:00:00Z later than the front end's
  clock; a `nbf` claim, when present, is a whole number not later than
  it. Other claims are not read.
- A client certificate is requested in the TLS handshake of a listener
  that serves a service with `ClientCertificate`, and the name of a
  certificate whose chain validates against the service's anchor file
  becomes `Certificate(name)`.
- A missing or invalid credential is `401` with `WWW-Authenticate`:
  `Bearer` when no token was sent, `Bearer error="invalid_token"` when
  one was sent and failed (RFC 6750), and `Certificate` for a service
  with `ClientCertificate`. A
  service may still run its own logon as business logic: a logon
  service checks a password (Argon2id) and returns a token signed with a
  key that only it holds.

<!-- R-17-HTTPD-12, normal -->
**Static content.** A service with `static` is served by the front end
from that directory: `GET` and `HEAD` only, the path mapped below the
directory with no `..` segment and no symbolic link followed out of it.
Each file gets a strong `ETag` from its SHA-256 and a `Last-Modified`.
`If-None-Match` and `If-Modified-Since` give `304`; `If-Match` and
`If-Unmodified-Since` that fail give `412`. Media types come from a
fixed table of file extensions, with `application/octet-stream` for the
rest. `Range` is ignored: the whole file is sent with `200`.

- The file is named by the request path's segments that the route's
  parameter segments matched, joined by `/` below the directory; a route
  with no parameter, and an empty last segment, name `index.html` there.
  Routing has already refused `.`, `..`, an encoded `/` and NUL in a
  segment (R-17-HTTPD-7). A file that does not exist is `404`.
- The `ETag` is the file's SHA-256 in lower-case hexadecimal, quoted;
  `Last-Modified` is its modification time as an IMF-fixdate.
- The preconditions are evaluated as RFC 9110 section 13.2.2 orders
  them: `If-Match` (strong comparison; `*` matches the file), else
  `If-Unmodified-Since`; then `If-None-Match` (weak comparison; `*`
  matches), else `If-Modified-Since`. A failing `If-Match` or
  `If-Unmodified-Since` is `412`; a matching `If-None-Match`, or a file
  not modified since `If-Modified-Since`, is `304` with the `ETag` and
  `Last-Modified`. A malformed `If-Match` fails; a malformed
  `If-None-Match`, and a date that is not exactly one valid IMF-fixdate,
  are ignored.
- The extension table, compared without case: `html` and `htm`
  `text/html; charset=utf-8`; `css` `text/css; charset=utf-8`; `js` and
  `mjs` `text/javascript; charset=utf-8`; `json` and `map`
  `application/json`; `txt` `text/plain; charset=utf-8`; `csv`
  `text/csv; charset=utf-8`; `md` `text/markdown; charset=utf-8`; `xml`
  `application/xml`; `svg` `image/svg+xml`; `png`, `gif`, `webp`, `avif`
  `image/` and the extension; `jpg` and `jpeg` `image/jpeg`; `ico`
  `image/vnd.microsoft.icon`; `woff`, `woff2`, `ttf`, `otf` `font/` and
  the extension; `wasm` `application/wasm`; `pdf` `application/pdf`;
  `webmanifest` `application/manifest+json`; `mp4` and `webm` `video/`
  and the extension; `mp3` `audio/mpeg`; `ogg` `audio/ogg`; `wav`
  `audio/wav`.
- `200` and `304` keep the connection; `404` and `412` close it, as
  every front-end error does.

### 17.50.6 Connections and limits

<!-- R-17-HTTPD-13, robust -->
**Deadlines.** Counted from accept: the TLS handshake and the request
head within 10 s, the whole request within 60 s, and each reply within
60 s of the request's end, except event streams (R-17-HTTPD-9). Progress
never extends a deadline. A late head gets `408` when the connection can
still carry it, and the connection closes otherwise. An idle persistent
connection closes after 30 s.

- The head and request deadlines of a later request on a persistent
  connection count from its first byte, or from the previous response
  when its bytes were already waiting.
- A connection that sends no byte of its first request by the head
  deadline closes without a response: there is no head to answer. A late
  head of which some bytes arrived gets `408`; late content closes the
  connection without a response.
- The 60 s for a reply are the service's `reply_deadline_milliseconds`
  (R-17-HTTPD-5), whose default they are.

**Persistence and closing.** Requests on one connection are handled in
order: the next is read only after the previous reply is sent. A
connection closes after a front-end error response, at the client's
`Connection: close`, or after 1,000 requests. Over HTTPS, closing sends
`close_notify`. Before the transport closes, input is read and
discarded for up to 64 KiB or 2 s, so a reset does not destroy the
client's copy of the last response. The input read and discarded is
what the front end had received and not used when it decided to close,
and what arrives within the 2 s after, at most 64 KiB in all.

<!-- R-17-HTTPD-14, robust -->
**Client keys and limits.** Every connection has a client key: its
IPv4 address, or its IPv6 address truncated to the /64 prefix. A PROXY
protocol version 2 header is read only on connections from a trusted
balancer address, and then supplies the client address; a PROXY header
from any other address ends the connection. `X-Forwarded-For` is never
read.

- Connections are capped per client key (default 64) and per front end
  (default 10,000). At the per-client cap a new connection is closed
  before TLS; at the front-end cap accept waits.
- New TLS handshakes are rate-limited per client key (default 20 per
  second, burst 40).
- Each service's `rate` is a token bucket per client key. A request over
  it gets `429` with `Retry-After` set to the seconds until a token is
  available. Where several front ends share a fleet, each enforces the
  declared rate divided by the configured number of front ends.
- The bucket table is bounded (default 1,000,000 keys); when full, the
  least recently used bucket is dropped.

The details:

- An IPv4-mapped IPv6 address (`::ffff:a.b.c.d`) is its IPv4 client. An
  IPv6 key is written as its /64 prefix followed by `/64`.
- A connection from a trusted balancer must start with a PROXY version 2
  header; the connection ends without a response when it does not, when
  the header is not version 2, its command is neither `LOCAL` nor
  `PROXY`, its address part is longer than 2,048 bytes or too short for
  its family, or its family is neither TCP over IPv4 nor TCP over IPv6.
  `PROXY` gives the source address; `LOCAL` (the balancer's own check)
  and an unspecified family keep the balancer's address. TLVs are
  ignored. A connection from any other address that starts with the
  version 2 signature or the version 1 text `PROXY ` ends without a
  response. The header is read before TLS, within the head deadline.
- A bucket counts in units of 1/(`front_ends` x 1000) of a token, so each
  front end's share of a rate is exact: it holds at most `burst` x 1000
  units, refills `per_second` units each millisecond, and a request costs
  `front_ends` x 1000 units. A key without a bucket starts full. A
  refused request still counts as a use of its bucket.
- The handshake rate is per front end, not divided by `front_ends`. The
  handshake buckets and the services' buckets share the one bounded
  table. The per-client cap and the handshake rate are applied at accept,
  after the PROXY header and before TLS; a refused connection is closed
  without a byte read.

<!-- R-17-HTTPD-15, normal -->
**Records.** Each response is logged with request id, client key,
service, method, route pattern, status, sizes and timings. Logs never
contain content, credentials, tokens, cookies, query strings or header
values. The request id and the `traceparent` field (generated when the
client sent none) are passed to the worker, so a request can be traced
across nodes. Counters per service and status, with latency histograms,
are served on a configured loopback listener.

- A record is one line of `name=value` parts: `request` (the request
  id), `client` (the client key), `method`, `service`, `route` (the
  pattern), `status`, `received` and `sent` (octets), `milliseconds`
  (from the start of the request's deadline clock, R-17-HTTPD-13, to the
  response) and `version`, then the parts a rule adds (`failure=`,
  `stream=`, `refused_reply=`, and `preflight` for a CORS preflight). A
  name that does not apply has the value `-`.
- The front end keeps a client's `traceparent` when it sent exactly one
  valid W3C Trace Context version `00` value, and generates one
  otherwise.
- The counters are served in the Prometheus text exposition format
  (version 0.0.4): `brava_http_responses_total` and the histogram
  `brava_http_response_milliseconds` (bounds 1, 5, 10, 25, 50, 100, 250,
  500, 1000, 2500, 5000, 10000, 30000 and 60000 ms), each labelled with
  `service` (`-` before routing) and `status`.

### 17.50.7 Deployment

<!-- R-17-HTTPD-16, normal -->
**Privileged ports.** On Linux, ports below 1024 need the
`CAP_NET_BIND_SERVICE` capability. The front-end executable is granted
that one capability as a file capability
(`setcap cap_net_bind_service=+p`), the supervisor starts it
`Uncontained` so that it can take effect (R-17-PROC-18), and the front
end calls `Process.drop_privileges` as soon as its listeners are bound
and before it starts any worker. The supervisor and the workers never
hold the capability, and every process runs as an ordinary user.
Windows has no privileged ports.

### 17.50.8 Status codes

<!-- R-17-HTTPD-17, normal -->
Every status the server sends is produced by the party this table names,
in the cases the rules above give. *Front end*: only the front end sends
it. *Service*: a worker's reply may carry it (R-17-HTTPD-9). *Both*: the
front end in its own cases, and a worker in its own. Every code not
listed is never sent.

| Code | Party | Front end sends it when |
|---|---|---|
| 200 | Both | static content served |
| 201, 202 | Service | |
| 204 | Both | CORS preflight; `OPTIONS` with `Allow` |
| 205 | Service | |
| 301, 302, 303, 307, 308 | Service | |
| 304 | Both | static content not modified (R-17-HTTPD-12) |
| 400 | Both | malformed request or content syntax (R-17-HTTPD-7) |
| 401 | Both | missing or invalid credential (R-17-HTTPD-11) |
| 403 | Service | |
| 404 | Both | no route matches |
| 405 | Front end | method not declared; with `Allow` |
| 408 | Front end | request head deadline (R-17-HTTPD-13) |
| 409, 410 | Service | |
| 412 | Both | static precondition failed |
| 413 | Front end | content over `body_limit` |
| 414 | Front end | target over 8 KiB |
| 415 | Front end | media type not the declared one |
| 417 | Front end | an expectation other than `100-continue` |
| 421 | Front end | `Host` not served, or outside the TLS identity used |
| 422 | Service (through `decode`) | |
| 428 | Service | |
| 429 | Both | rate limit (R-17-HTTPD-14) |
| 431 | Front end | header section over its limits |
| 451 | Service | |
| 500 | Both | worker panic, or a reply that fails the check |
| 501 | Both | unknown method token, unknown transfer coding |
| 502 | Front end | worker ended or link lost while holding the request |
| 503 | Both | queue full, queue deadline, degraded service, draining |
| 504 | Front end | reply deadline passed |
| 505 | Front end | HTTP version other than 1.1 |

### 17.50.9 The scripted front end

<!-- R-17-HTTPD-18, normal -->
`HttpServerScript` runs the front end's logic on one scripted
connection, with no socket, no process and no file, so every rule of
this section that does not need the network can be tested
deterministically. It applies the same validation (R-17-HTTPD-3), the
same order of checks, the same parser, policies and reply check as the
front end; only the transport, the workers, the files and the clock are
scripted.

```brava
package HttpServerScript is
    use HttpServer
public

    type ListenerNumber is 1..64                 # the configuration's listener count
    type ModifiedSeconds is 0..253_402_300_799   # up to 9999-12-31T23:59:59Z
    type PauseMilliseconds is 1..86_400_000

    type WorkerAction is
        (Answer(reply: ServiceReply),   # the worker returns this reply
         HandlerPanic,                  # the handler panics (R-17-HTTPD-6)
         Vanish,                        # the worker ends while it holds the request
         Stall,                         # the worker never replies
         Stream(reply: ServiceReply,    # an event route's reply, then its events;
                events: List(List(Byte)),   # each is checked as an Event (R-17-HTTPD-9)
                ends: Boolean))         # TRUE: the worker then sends the empty event

    group ScriptedFile is
        path:             String        # below the service's `static` directory
        content:          List(Byte)
        modified_seconds: ModifiedSeconds   # seconds since 1970-01-01T00:00:00Z
    end ScriptedFile

    group ScriptedPause is              # the client falls silent for milliseconds
        after:        ElementCount      # once it has sent this many bytes of input
        milliseconds: PauseMilliseconds
    end ScriptedPause

    group ScriptedCertificate is        # a client certificate the handshake verified
        name:    String
        anchors: List(String)           # the `client_certificate` files it validates against
    end ScriptedCertificate

    group ScriptedConnection is
        configuration: String                  # the configuration file's text
        client:        String = "192.0.2.1"    # the client's IP literal
        listener:      ListenerNumber = 1      # 1-based index of the listener accepting
        tls_names:     @List(String) = NONE    # names of the identity a handshake used;
                                               # NONE: plain HTTP
        client_certificate: @ScriptedCertificate = NONE   # HTTPS only
        input:         List(Byte)              # every byte the client sends
        pauses:        List(ScriptedPause) = List()   # when the client falls silent
        closes:        Boolean = FALSE         # the client ends its output after `input`
        draining:      Boolean = FALSE         # a drain began before the connection
        workers:       List(WorkerAction) = List()   # one per request a worker receives
        files:         List(ScriptedFile) = List()
        reloads:       List(String) = List()   # configuration texts the supervisor forwards
                                               # after the connection is accepted
    end ScriptedConnection

    group ScriptedOutcome is
        output:  List(Byte)             # every byte the front end sent, in order
        records: List(String)           # the records it wrote (R-17-HTTPD-15), one per response
        discarded: ElementCount = 0     # input read and discarded at the close (R-17-HTTPD-13)
        counters: String = ""           # the counters endpoint's text afterwards (R-17-HTTPD-15)
    end ScriptedOutcome

    function exchange(connection: ScriptedConnection)
        return Result(ScriptedOutcome, String)
        require none
        ensure  none
end HttpServerScript
```

`exchange` validates the configuration and returns `Err` with the
message that names the first failure when it is refused; worker
programs are not located and identity files are not read. Each text of
`reloads` is then validated and applied as the next version (R-17-HTTPD-3)
in order; one that is refused makes the result `Err` with
`reload <n>: ` and the reason, and an applied one changes only
connections accepted afterwards, so it never changes this connection's
outcome. Each record names the version the response was served under
(`version=<n>`). On a
listener with `identities`, `tls_names` stands for the names of the
identity the handshake chose, so a host that no identity names is not
refused there. Otherwise it runs the connection until the
front end closes it, or until the client, having sent all its input
and not closed, has been idle for the idle limit of R-17-HTTPD-13. The
run keeps its own simulated clock, starting at 2026-01-01T00:00:00Z,
which advances only while the front end waits, so the deadlines of
R-17-HTTPD-13 pass without real time and the outcome depends only on
`connection`. Each request that reaches a worker takes the next entry of
`workers`; a request that finds the list empty is answered as `Vanish`.
A `Stall` lasts until the service's reply deadline. The rate buckets
start full, and the connection counts as the client key's only one.

The input arrives at once except where `pauses` stops it: the bytes
before each pause arrive when it begins, the rest when the last pause
ends, so a head or content can be trickled past its deadline. A
connection from a `balancers` address starts its input with the PROXY
header, which stands before the TLS handshake. `client_certificate`
stands for the client certificate the handshake verified. A static
request is answered from `files`; a file that is not there is `404`.
A request id is the request's number on the connection in 16
hexadecimal digits, and a generated `traceparent` is `00-`, the number
in 32 digits, `-`, the number in 16 digits and `-00`, so records are
deterministic.
