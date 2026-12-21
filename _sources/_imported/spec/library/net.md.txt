## 17.12 Net

<!-- R-17-NET-1, normal -->
`Net` reaches other machines. Brava talks to a network peer over
channels, as it does to a child (§17.33): a connection to a foreign
peer exchanges bytes through a channel pair (R-17-NET-3), a connection
to a Brava peer is a typed remote link (R-17-NET-11), and datagrams are
messages (R-17-NET-6). The runtime owns the sockets; no program reads or
writes one. HTTP requests and name resolution run to completion and
return a value, as `Process.run` does. `Net` is built on a gateway, and
its operations return `Result` except `release`, which returns no value.

```brava
package Net is
    use Channel       # Sender, Receiver
    use Concurrent    # Link, LinkError
    use Time          # Instant
public

    type Port      is 0..65_535
    type HttpStatus is 100..599
    type ByteCount is 0..MAX_LENGTH unit Octet     # use Information
    type ByteChunk is BoundedList(Byte, 65_536)
    type DatagramHost is BoundedString(255)
    type FailureReason is BoundedString(256)

    EVENT_CAPACITY: Count = 64        # messages buffered toward the program
    CHUNK_BYTES:    Count = 65_536    # largest Received payload

    group NetError is Equatable, Formattable
        reason: String
        link:   @Concurrent.LinkError = NONE    # a failed link handshake
    end NetError

    group NetTransferError is Equatable, Formattable
        reason: FailureReason
    end NetTransferError

    # HTTP

    group HttpResponse is
        status: HttpStatus
        headers: Map(String, String)
        body: List(Byte)
    end HttpResponse

    function http_get(url: String)
        return Result(HttpResponse, NetError)
        require none
        ensure  none
    function http_get(url: String,
                      headers: Map(String, String))
        return Result(HttpResponse, NetError)
        require none
        ensure  none
    function http_post(url: String,
                       headers: Map(String, String),
                       body: List(Byte))
        return Result(HttpResponse, NetError)
        require none
        ensure  none
    function http_put(url: String,
                      headers: Map(String, String),
                      body: List(Byte))
        return Result(HttpResponse, NetError)
        require none
        ensure  none
    function http_delete(url: String)
        return Result(HttpResponse, NetError)
        require none
        ensure  none
    function http_delete(url: String,
                         headers: Map(String, String))
        return Result(HttpResponse, NetError)
        require none
        ensure  none

    # TCP: a foreign peer

    type ConnectionEvent is
        (Received(bytes: ByteChunk),
         Accepted(total: ByteCount),
         PeerFinished,
         Lost(error: NetTransferError),
         Finished)

    class TcpConnection is Releasable
    public
        function connect(host: String, port: Port, deadline: @Instant)
            return Result(TcpConnection, NetError)
            require none
            ensure  none
        function take_output(c: TcpConnection) return Result(Sender(ByteChunk), NetError)
            require none
            ensure  none
        function take_events(c: TcpConnection) return Result(Receiver(ConnectionEvent), NetError)
            require none
            ensure  none
        function release(c: TcpConnection)
            require none
            ensure  none
    end TcpConnection

    class TcpListener is Releasable
    public
        function listen(port: Port)
            return Result(TcpListener, NetError)
            require none
            ensure  none
        function accept(listener: TcpListener, deadline: @Instant)
            return Result(TcpConnection, NetError)
            require none
            ensure  none
        function release(listener: TcpListener)
            require none
            ensure  none
    end TcpListener

    # TCP: a Brava peer

    group LinkIdentity is
        certificate_chain: List(List(Byte))   # DER, this program's certificate first
        private_key:       List(Byte)         # PKCS#8 DER, for the first certificate
        trust_anchors:     List(List(Byte))   # DER certificates that may vouch for the peer
    end LinkIdentity

    function connect_link(host: String, port: Port, identity: LinkIdentity,
                          peer_name: String, deadline: Instant)
        return Result(Concurrent.Link(Out, In), NetError)
        require none
        ensure  none
    function accept_link(listener: TcpListener, identity: LinkIdentity, deadline: Instant)
        return Result(Concurrent.Link(Out, In), NetError)
        require none
        ensure  none
    function peer_name(link: Concurrent.Link(Out, In)) return @String
        require none
        ensure  none

    # TLS server role

    type ServerName is BoundedString(253)
    type AlpnName   is BoundedString(255)

    class ServerIdentity is Releasable
    public
        function load(chain_path: String, key_path: String, now: Timestamp)
            return Result(ServerIdentity, NetError)
            require none
            ensure  none
        function names(identity: ServerIdentity) return List(ServerName)
            require none
            ensure  none
        function release(identity: ServerIdentity)
            require none
            ensure  none
    end ServerIdentity

    class TlsServerSettings is Releasable
    public
        # identities: SNI chooses among them, the first is the default;
        # protocols: ALPN in server preference order (empty: no ALPN)
        constructor TlsServerSettings(identities: List(ServerIdentity),
                                      protocols: List(AlpnName))
            require none
        constructor TlsServerSettings(identity: ServerIdentity,
                                      protocols: List(AlpnName))
            require none
        function release(settings: TlsServerSettings)
            require none
            ensure  none
    end TlsServerSettings

    group TlsSession is
        server_name: @ServerName             # the SNI name the client sent
        identity:    Count                   # 1-based index of the identity used
        protocol:    @AlpnName               # the ALPN protocol agreed
    end TlsSession

    function accept_tls(listener: TcpListener, settings: TlsServerSettings,
                        deadline: Instant)
        return Result(TcpConnection, NetError)
        require none
        ensure  none
    function tls_session(c: TcpConnection) return @TlsSession
        require none
        ensure  none

    # UDP

    group Datagram is Formattable
        data: ByteChunk
        host: DatagramHost
        port: Port
    end Datagram

    type DatagramEvent is
        (Arrived(datagram: Datagram),
         Oversized(host: DatagramHost, port: Port),
         SendFailed(datagram: Datagram, error: NetTransferError))

    class UdpSocket is Releasable
    public
        function open() return Result(UdpSocket, NetError)
            require none
            ensure  none
        function bind(port: Port)
            return Result(UdpSocket, NetError)
            require none
            ensure  none
        function take_outgoing(s: UdpSocket) return Result(Sender(Datagram), NetError)
            require none
            ensure  none
        function take_incoming(s: UdpSocket, max_bytes: ByteCount)
            return Result(Receiver(DatagramEvent), NetError)
            require none
            ensure  none
        function release(s: UdpSocket)
            require none
            ensure  none
    end UdpSocket

    # DNS

    function resolve(hostname: String)
        return Result(List(String), NetError)
        require none
        ensure  none

end Net
```

`connect_link`, `accept_link` and `peer_name` are generic in the link's
message types `Out` and `In`, which the declared type of the binding
they initialise fixes (R-17-LINK-1).

<!-- R-17-NET-2, structural -->
- `TcpConnection`, `TcpListener`, `UdpSocket` and their channel ends
  implement `Releasable`. Their factories return an owning `Result`,
  which a `with` takes apart with a `when Err` arm (R-15-WITH-26,
  R-15-WITH-33). All are task-movable (R-13-SEND-8): a `with` binding of
  one moves into a started task, which owns it and releases it when the
  task ends, by return, panic or kill (R-13-START-3). A server accepts
  each connection and hands it off:

```brava
function serve(connection: TcpConnection) require none ensure none is
    # connection is borrowed; the task releases it when serve ends
    ...
end serve

function accept_all(listener: TcpListener, root: TaskScope)
    require none ensure none
is
    while true
        with connection: TcpConnection = accept(listener, NONE)
            Task.detach(root, serve, connection)     # moves into the task
        when Err(failure)
            Io.print_line(failure.reason)
        end with
    end while
end accept_all
```

<!-- R-17-NET-3, normal -->
- **A connection's channels.** `take_output` and `take_events` each move
  one end of a connection to the caller, once; a second take returns
  `Err` with reason `"invalid argument"`.
- **Output** is a `Sender(ByteChunk)` on an unbounded channel, so a
  send never waits. Each message holds at most `CHUNK_BYTES` bytes.
  The runtime transmits the bytes in order as the
  peer's window allows. Releasing the `Sender` ends this side's output:
  once every byte sent before it has been transmitted, the peer reads
  end of stream. When the connection is lost, the runtime keeps
  receiving and drops what arrives, so a send never meets a closed
  channel (R-13-CLIFE-2).
- **Events** arrive on a `Receiver(ConnectionEvent)` bounded at
  `EVENT_CAPACITY` messages, in the order the runtime observes them:
  `Received(bytes)` for each chunk read, nonempty and at most
  `CHUNK_BYTES` bytes; `Accepted(total)`, the running count of output
  bytes the transport has taken, coalesced so that only the latest total
  waits in the channel; `PeerFinished` once, when the peer ends its
  output in order; `Lost(error)` once, when the connection fails
  (reset, timeout, protocol violation); and `Finished` last, once both
  directions have ended or the connection is lost. After `Finished` the
  channel is closed for receiving.
- A full event channel stops the runtime reading from the peer, so the
  transport's flow control slows a peer that sends faster than the
  program receives. Output buffering is the program's own: a program
  that forwards bytes it received from elsewhere bounds it by sending
  no further than a chosen margin past the latest `Accepted` total.
- **Release** closes the connection at once. Bytes sent but not yet
  transmitted are discarded and the peer sees a reset; a program that
  needs its output delivered releases its `Sender`, waits for `Finished`
  or an `Accepted` total equal to what it sent, then releases the
  connection. A channel end the caller took stays the caller's and
  then delivers `Lost` or `Finished`.

<!-- R-17-NET-4, normal -->
- `https://` establishes TLS 1.3 before sending HTTP request bytes.
  The client offers `TLS_AES_128_GCM_SHA256` and
  `TLS_CHACHA20_POLY1305_SHA256`, groups `x25519` and `secp256r1`,
  and handshake signatures `rsa_pss_rsae_sha256`,
  `ecdsa_secp256r1_sha256` and `ed25519`. The corresponding schemes
  can verify certificate signatures. RSA PKCS#1 v1.5 with SHA-256 is
  accepted for certificate signatures only.
- Every RSA public key the client uses, whether it checks a certificate
  signature in the path or the server's `CertificateVerify`, has a
  modulus of at least 2048 bits; a shorter key is rejected when it is
  parsed and the handshake returns `Err`. The floor holds for every key,
  trust anchors included, because a key decides the security of every
  signature it checks. The same parse rejects a public exponent outside
  `3 ≤ e < 2^32` or even: the cost of a public operation grows with the
  exponent's length, and the peer must not choose what a verification
  costs.
- Path validation rejects a server certificate whose subject public key
  the handshake cannot verify a `CertificateVerify` with, before it
  searches for a path: the key is an `rsaEncryption` key of at least 2048
  bits, a P-256 (`secp256r1`) point, or an Ed25519 key. Any other leaf key
  (another curve, DSA, RSASSA-PSS-only, a shorter RSA modulus) fails the
  connection as early as possible, as a leaf `keyUsage` without
  `digitalSignature` does.
- The client verifies the certificate path against the configured system
  trust anchors and checks the requested DNS name or IP address. The
  server certificate, intermediates, and the selected trust anchor all
  have to be valid at the current UTC instant, without validity leeway.
  An absent or empty trust store or a failed chain or identity check
  returns `Err`. This profile has no TLS downgrade, early data,
  resumption or revocation checks. The HTTP client presents no
  certificate of its own; a link presents one and trusts only its own
  anchors (R-17-NET-11). A close-delimited HTTPS body is complete only
  on authenticated TLS closure.
- A DNS reference identity is matched against the certificate's DNS
  subject alternative names as RFC 9525 section 6.3 describes: a
  wildcard is the whole left-most label and stands for exactly one
  label. A wildcard also needs at least two labels after it, so `*.com`
  and `*.local` match no name: the client has no public-suffix list and
  cannot tell a registrable domain from a public suffix, and a wildcard
  over a single label would claim every name under a suffix that no one
  certificate holder owns.
- A TLS connection fails closed. Every failure of the handshake or of the
  record layer, a timed-out read and a task cancellation among them, ends
  the connection: the client first sends the alert RFC 8446 defines for
  the failure (the fatal alert of the protocol error, `illegal_parameter`
  among them for a server key share that yields no shared secret,
  `internal_error` for a failure of the client's own computation such as
  entropy, key generation or the key schedule, or `user_canceled` then
  `close_notify` for a handshake abandoned without one, or
  `close_notify` after the handshake, section 6.1) and then shuts the
  transport down in both directions, so every later read or write on the
  connection fails at once, through any copy of its session state, and no
  byte that arrives afterwards is delivered. A failed connection's record
  state is no longer one both peers share, and RFC 8446 section 6.2
  requires a party that meets a fatal error to close the connection
  without sending or receiving further data. The alert is sent where the
  write side sits between records: after a protocol error, at a timeout or
  a cancellation while the client waits to read, and at the deadline or a
  cancellation during path validation or the `CertificateVerify` check. A
  cancellation
  at any other point, a write that may leave a record half sent among
  them, shuts the transport down without an alert, since no consistent
  record state remains to send one in.
- An explicit distrust entry always wins over trust. A distrust entry
  identifies a subject public key: a certificate is distrusted when its
  `SubjectPublicKeyInfo` equals that of any certificate on the distrust
  list, and a distrusted certificate is never used as a trust anchor or an
  intermediate and is never accepted as the server certificate, even when
  the same certificate is also configured as an anchor. A distrust
  decision is made against a key, typically one known to be compromised
  or misused, and every certificate binding that key carries the same
  risk, whether it is the listed certificate, a re-signed encoding of it
  (an ECDSA signature has a second valid form computable without any
  key) or a reissue with another serial number or validity; trust in an
  issuer cannot override that decision. The rule applies alike to the
  server certificate, intermediates and anchors, and to every distrust
  source below. On Windows the distrust list is the current user's
  `Disallowed` system store. Linux has no standard operating-system
  distrust source, so there no system entry is read. Where trust is
  supplied explicitly instead of read from the system (the scripted
  provider and controlled test trust), its own distrust list applies.
- On Windows the trust anchors are the certificates of the current user's
  `Root` system store, which includes the machine's roots, that the store
  allows for server authentication. A root is not an anchor when its store
  properties disable it, list allowed purposes without server
  authentication, list server authentication among its disallowed
  purposes, give it a disallowed-after date, or carry a root-program
  NotBefore restriction that covers server authentication, because those
  properties record the platform owner's restriction of that root, and a
  restriction the client cannot apply exactly (a date cannot be applied to
  a path) fails closed. As Microsoft defines the pair, a NotBefore date
  applies to the purposes its NotBefore purpose list names, or to every
  purpose when there is no list; so the restriction covers server
  authentication when the date has no list, when the list names server
  authentication (with or without a date), or when the date's list is
  empty. A NotBefore restriction of other purposes only leaves the root an
  anchor for server authentication, as Windows itself treats it. A
  property that cannot be read or decoded fails closed. A root that
  Windows has not yet fetched through its automatic root update is absent from the store
  and therefore not trusted; this fails closed.
- On Linux the trust store is the first of these files that can be
  opened, in this order: `/etc/ssl/certs/ca-certificates.crt`,
  `/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem`,
  `/etc/pki/tls/certs/ca-bundle.crt`, `/etc/ssl/cert.pem`. If that file
  cannot be read to its end, exceeds 16 MiB or holds no certificate, the
  trust store is empty; later files are not tried. The
  environment variables `SSL_CERT_FILE` and `SSL_CERT_DIR` are not
  consulted, because trust must not be redirectable through the process
  environment.
- A trust bundle is read as RFC 7468 PEM certificates. A malformed entry
  (invalid base64, an over-long line or certificate, an entry nested in
  another or left open, a stray end line) is skipped and counted, and the
  remaining entries are used: skipping only removes certificates, so it
  cannot widen trust. A bundle over 16 MiB or with more than 4,096 entries
  is refused whole, which leaves the trust store empty.
- The Store clears allocator-backed TLS key material before it reuses
  the storage. Replacing a traffic key releases the preceding
  protection state when its final owner drops it.

<!-- R-17-NET-5, normal -->
- `connect` and `accept` wait until `deadline` (`NONE`: no limit) and
  return `Err` with reason `"timed out"` when it passes; `connect_link`
  and `accept_link` take a mandatory deadline covering the connection,
  TLS and the link handshake. A program waits on a connection's or
  socket's channels with `receive` and `select … timeout` (§13.3),
  which leave other runnable tasks free to proceed. Task cancellation
  withdraws a pending wait before unwinding and propagates through the
  task's normal unwind (R-13-KILL-5).
- Each `http_*` call has one 60-second deadline from call start through
  the final response byte, including resolution, connect, TLS and
  request transmission. The deadline bounds the whole operation, the
  computation in it included: path validation and the `CertificateVerify`
  check look at it before every signature verification and between
  candidate paths and end at it, so a server cannot hold a call past its
  deadline with a certificate chain that is costly to validate.
  `resolve` has a 10-second deadline. A call's
  own deadline returns `Err` with reason `"timed out"`.
- A response header section is limited to 64 KiB and a response body to
  64 MiB. Exceeding either bound returns `Err` with reason
  `"limit exceeded"`.

<!-- R-17-NET-6, normal -->
- UDP is connectionless, and a datagram is a message. `take_outgoing`
  moves out a `Sender(Datagram)` on an unbounded channel: each
  datagram sent on it is transmitted whole to its `host` and `port`,
  empty datagrams included; one the transport refuses comes back as
  `SendFailed` on the incoming channel when it has been taken, and is
  dropped otherwise, as the network may drop any datagram. Sending
  from an unbound socket uses an ephemeral port.
- `take_incoming(s, max_bytes)` on a bound socket moves out a
  `Receiver(DatagramEvent)` bounded at `EVENT_CAPACITY` messages. Each
  datagram that fits in `max_bytes`, a `ByteCount` (a quantity in
  `Information.Octet`: `take_incoming(s, 2_048 * Octet)`), arrives whole as `Arrived`, with its
  sender. A larger one is consumed and reported as `Oversized` with its
  sender. While the channel is full the runtime reads nothing, and the
  system drops datagrams as its buffers fill. `take_incoming` on an
  unbound socket, or either take twice, returns `Err` with reason
  `"invalid argument"`.

<!-- R-17-NET-7, normal -->
- The overloads accepting headers use the supplied header map. URL,
  header names and header values containing CR, LF or NUL return `Err`
  before I/O. Caller-supplied `Host`, `Content-Length`,
  `Transfer-Encoding`, `Connection` and `Upgrade` fields also return
  `Err`, comparing field names without regard to ASCII case.
- Each call uses HTTP/1.1 and one request per connection, with
  `Connection: close`. The supported URL schemes are `http` and
  `https`, with default ports 80 and 443. User information is
  rejected and the fragment is dropped. Complete final responses,
  including 3xx, 4xx and 5xx statuses, are returned as values. The client
  performs no redirects, decompression or proxying. A `101` response
  or an `Upgrade` offer returns `Err`.
- Parse HTTP/1.1 framing before projecting response fields into the map.
  Apply the status-specific body rules and informational responses.
  Support fixed-length, chunked with trailers, and close-delimited
  bodies. Invalid or ambiguous framing and incomplete bodies return
  `Err`. Field names must be ASCII tokens and become lowercase. Field
  value octets map one-to-one to the corresponding ISO-8859-1 code
  points. Repeated fields are joined in arrival order with `", "`,
  except `set-cookie`, which is joined with U+000A. A field value
  cannot contain U+000A.

<!-- R-17-NET-8, normal -->
- `resolve`, `connect`, `connect_link` and an outgoing datagram's
  `host` accept numeric IPv4 and IPv6
  literals. Numeric addresses bypass DNS. Preserve an IPv6 scope
  identifier where supplied. Render IPv6 addresses using RFC 5952,
  with the scope suffix where present. Render IPv4 in dotted decimal.
- A DNS host name is ASCII, with labels of at most 63 octets and a
  maximum of 253 octets excluding an optional final dot. Callers
  supply A-labels for internationalized names. The candidate order is
  AAAA answer order followed by A answer order, with duplicates removed
  after their first occurrence. TCP connect tries candidates sequentially.
- Use the configured local host mappings and nameservers. For unicast
  DNS over UDP, use an unpredictable 16-bit transaction ID and
  unpredictable source port. Ignore a response unless its source
  address and port, transaction ID, and question match the query.
  Retry a truncated reply over TCP. Follow at most eight CNAME links.
  Try each nameserver twice, with two seconds per attempt, in
  configuration order under the overall resolution deadline.

<!-- R-17-NET-9, normal -->
- `listen` prefers the dual-stack IPv6 wildcard and falls back to the
  IPv4 wildcard when dual-stack operation is unavailable. An occupied
  port returns `Err` with reason `"address in use"`. Port zero is an
  invalid argument to `listen` and `bind`.

<!-- R-17-NET-10, normal -->
- `NetError.reason` is one of `"invalid argument"`, `"name not found"`,
  `"unreachable"`, `"refused"`, `"address in use"`, `"timed out"`,
  `"closed by peer"`, `"protocol violation"`, `"TLS failure"`,
  `"certificate rejected"`, `"limit exceeded"`, `"cancelled"`,
  or `"resource exhausted"`. A failed link handshake also carries its
  `LinkError` in `link`. Native numeric statuses and messages do
  not appear in a public error. The last category covers resource
  exhaustion reported by the networking service.

<!-- R-17-NET-11, normal -->
**Links to Brava peers.** `connect_link(host, port, identity,
peer_name, deadline)` and `accept_link(listener, identity, deadline)`
open a remote link (§17.8.3) over a TCP connection. Before any value
crosses it, in order:

1. TLS 1.3 is established under the profile of R-17-NET-4, with both
   sides authenticated by certificate: each presents
   `identity.certificate_chain`, proves possession of
   `identity.private_key`, and checks the peer's chain against
   `identity.trust_anchors` and the current UTC, with no validity
   leeway. The connecting side also checks that the peer's certificate
   names `peer_name`. The system trust store plays no part: a link
   trusts exactly the anchors its program names.
2. The link handshake of R-17-LINK-3 runs inside TLS.

A failure at step 1 is `Err` with reason `"TLS failure"` or
`"certificate rejected"`; at step 2, `Err` with reason
`"protocol violation"` and the `LinkError` in `link`. No value is sent
before both steps succeed (R-16-SVC-1). Every link over a network is
authenticated and encrypted; there is no plain form.

- `identity` is checked before any connection is made: no trust anchor,
  no certificate, or a key that cannot be read is `"invalid argument"`;
  more than 8 certificates is `"limit exceeded"`; a key that is not the
  first certificate's, or a certificate that cannot be read, is
  `"certificate rejected"`.
- The peer's chain must lead to one of `identity.trust_anchors` with the
  extended key usage of its role: `serverAuth` for the accepting side's
  certificate, `clientAuth` for the connecting side's. The ClientHello
  names `peer_name` (SNI). A link offers no ALPN and no tickets.
- `"certificate rejected"` means that this side rejected the peer's
  certificate, or that the peer presented none. Any other failure before
  the peer's link handshake has arrived — an alert, a record that does
  not authenticate, a connection that ends — is `"TLS failure"`: a
  connecting side cannot tell that the peer accepted its certificate
  until the peer's link handshake arrives. A close_notify before the
  peer's link handshake is `"protocol violation"` with `LinkLost`; a
  link handshake that does not agree ends with close_notify. The deadline
  passing is `"timed out"`.

<!-- R-17-NET-12, normal -->
`peer_name(link)` returns the name the peer's certificate carries — its
first DNS name (subjectAltName), or, when it has none, the last common
name of its subject, which must be 1 to 253 printable ASCII characters —
for a link opened by `accept_link` or `connect_link`, and `NONE` for any
other link. A peer certificate that carries no such name is
`"certificate rejected"` at step 1, on either side. A
server decides on that name, which the anchors it trusts have vouched
for, what the peer may do.

<!-- R-17-NET-13, normal -->
`identity.private_key` is used for the handshake and never sent,
logged or written. A link's lifetime, its values and its failures are
those of R-17-LINK-2 and R-17-LINK-5; the end of the connection is
`LinkLost`.

### 17.12.2 TLS server role

<!-- R-17-NET-15, normal -->
**Server identities.** `load(chain_path, key_path, now)`, a function of
class `ServerIdentity`, reads a certificate chain and its private key from
two files and keeps the key where no program can read it. `now` is the
wall-clock time the leaf is checked at (a `Timestamp`: certificate
validity is UTC, which an `Instant` does not measure).

- `chain_path` holds 1 to 8 PEM `CERTIFICATE` blocks, the leaf first;
  `key_path` holds exactly one unencrypted PKCS#8 `PRIVATE KEY` block in
  strict DER. Each file is at most 1 MiB. The key is an ECDSA key on
  P-256 (`secp256r1`) or an Ed25519 key; any other key is `Err` with
  reason `"invalid argument"`.
- The files are read by RFC 7468. Text outside the blocks is ignored;
  a file with a block of another label, a block whose base64 is not
  canonical or that holds a header or a blank line, or an unterminated
  block is `Err` with reason `"invalid argument"`, as is a file that
  cannot be read, a chain with no block and a key file with more than one
  block or an `ENCRYPTED PRIVATE KEY` block. A file over 1 MiB and a chain
  of more than 8 blocks are `Err` with reason `"limit exceeded"`.
- The key file holds an RFC 5208 `PrivateKeyInfo` (version 0, no
  attributes): for P-256, `id-ecPublicKey` with the named curve
  `secp256r1` and an RFC 5915 `ECPrivateKey` (version 1, a 32-octet
  scalar in 1 to n - 1, optional parameters naming `secp256r1`, an
  optional uncompressed public key that must be the scalar's); for
  Ed25519, `id-Ed25519` with no parameters and a 32-octet seed (RFC 8410).
  Every element is in DER and nothing follows the key. Anything else is
  `Err` with reason `"invalid argument"`.
- The leaf must be valid at `now`, carry `digitalSignature` when it has a
  `keyUsage` extension, and carry `serverAuth` when it has an
  `extendedKeyUsage` extension (`anyExtendedKeyUsage` alone does not
  count). The key must match the leaf: `load` derives the public key from
  the private key, compares it with the leaf's, and signs and verifies one
  test message. Every certificate of the chain must be one the X.509
  reader of the client accepts, and every DNS name of the leaf must be
  printable ASCII of at most 253 octets. Any failure is `Err` with reason
  `"certificate rejected"`. The chain is not validated against a trust
  store: the client does that.
- The private key is read into Store secret storage. `load` erases every
  intermediate copy it makes, the file bytes included, before it
  returns. `ServerIdentity` is not `Formattable` and offers no access to
  the key, so a program can neither print, log nor send it, and an
  identity cannot cross a link (it is not a message type). `release`
  erases the key.
- `names(identity)` returns the leaf's DNS subject alternative names in
  certificate order.

<!-- R-17-NET-16, normal -->
**Accepting a TLS connection.** `accept_tls(listener, settings,
deadline)` accepts one connection and completes a TLS 1.3 server
handshake on it before it returns. The result is a `TcpConnection` whose
channels (R-17-NET-3) carry application data: bytes sent on its output
are protected records, and `Received` delivers decrypted bytes. Release
sends `close_notify` before the transport closes when the write side
sits between records. `tls_session(c)` returns what the handshake
decided, and `NONE` for a connection without TLS. The deadline covers
the accept and the whole handshake; at the deadline the handshake ends
with the rules of R-17-NET-4 and the result is `Err` with reason
`"timed out"`. Every handshake failure is `Err` with reason
`"TLS failure"`, and the client never reaches the program. Settings
with no identity are `Err` with reason `"invalid argument"` before any
connection is accepted.

`TlsServerSettings` is a Releasable class, as `ServerIdentity` is: a
group cannot hold a Releasable member (R-15-WITH-6). Its constructor
borrows the identities and keeps what the handshake needs of each: the
key, still in the identity's secret storage, is shared, not copied, so
it is erased once the identity and every settings value built from it
are released (R-17-NET-15). The second constructor takes one identity.

<!-- R-17-NET-17, normal -->
**Server handshake profile.** The server mirrors the client profile of
R-17-NET-4: TLS 1.3 only, the same two cipher suites, the same groups and
the same signature schemes.

- A ClientHello whose `supported_versions` lacks `0x0304` ends with
  `protocol_version`. Nothing downgrades.
- The cipher suite is the first in the client's order that the server
  supports. The group is taken from the client's key shares, `x25519`
  before `secp256r1`. When the client lists a supported group but sent no
  share for one, the server sends one HelloRetryRequest; a second
  ClientHello that still offers no acceptable share ends with
  `illegal_parameter`. Every key share is validated as the client
  validates the server's.
- **Server name.** A `server_name` extension carries at most one
  `host_name` entry (entries of other name types are ignored); the name
  is a DNS host name of printable ASCII without a final dot, not an IP
  address literal, and valid under the host-name rules of R-17-NET-4.
  Anything else ends with `illegal_parameter`. The name is compared and
  reported in its canonical lower-case form.
- **Identity selection.** With a `server_name` extension, the identity is
  the first in `settings.identities` whose leaf names that host under the
  RFC 9525 matching of R-17-NET-4; without one, or with no match, it is
  the first identity. The identity's signature scheme must be one the
  client lists in `signature_algorithms`; otherwise the next matching
  identity is tried, and when none fits the handshake ends with
  `handshake_failure`. `tls_session` reports the name the client sent,
  so the application can check that a request's host falls within the
  identity used.
- **ALPN.** When the client offers ALPN, the protocol is the first entry
  of `settings.protocols` that the client offers; when there is none,
  the handshake ends with `no_application_protocol`. A client that
  offers no ALPN gets none, and with an empty `settings.protocols` the
  server ignores ALPN.
- **HelloRetryRequest.** The suite, the identity and the protocol are
  chosen from the first ClientHello. The second ClientHello must repeat
  the first in everything but `key_share`, which holds exactly one share,
  of the group requested; anything else ends with `illegal_parameter`.
  The server sends no cookie, so a `cookie` extension is
  `illegal_parameter`.
- The server sends ServerHello, EncryptedExtensions, Certificate,
  CertificateVerify and Finished, and a ChangeCipherSpec for middlebox
  compatibility when the client's `legacy_session_id` is nonempty. The
  client's Finished is verified before any application data is
  delivered.
- This profile sends no NewSessionTicket and accepts no PSK and no early
  data: every connection makes a full handshake. Alerts, record limits
  and the fail-closed rules of R-17-NET-4 apply with the roles swapped.

<!-- R-17-NET-18, normal -->
**Server signatures.** CertificateVerify is signed with the identity's
key in constant time.

- ECDSA P-256 with SHA-256 uses a hedged RFC 6979 nonce: HMAC-DRBG seeded
  with the private key, the message hash and 32 fresh bytes from the
  system entropy source (RFC 6979 §3.6). Scalar multiplication uses
  complete addition formulas with no branch or memory access that
  depends on secret data, and inversion is by Fermat's theorem.
- Ed25519 signs as RFC 8032 specifies.
- Every signature is verified with the public key before it is sent.
  A signature that fails is never sent: the handshake ends with
  `internal_error`. This catches a fault in the signing computation
  before it can leak the key.
- Every secret intermediate value is erased before the signing
  operation returns.

<!-- R-17-NET-19, normal -->
**Links accepted with a server identity.** `accept_link`
(R-17-NET-11) uses this server role, adds CertificateRequest, and
validates the client's chain against the link's own anchors.

- The CertificateRequest has an empty certificate_request_context and one
  extension, signature_algorithms, listing `ecdsa_secp256r1_sha256` then
  `ed25519`: the schemes of the keys an identity may hold (R-17-NET-15).
  A client signs its CertificateVerify with its key's scheme, over the
  client context string of RFC 8446 section 4.4.3; with no certificate,
  it sends an empty Certificate and no CertificateVerify.
- A client chain is validated as R-17-NET-11 says, at the UTC of the
  accept. The server ends the handshake with an alert: an empty
  Certificate is `certificate_required` (116) and `"certificate
  rejected"`; a chain that does not lead to an anchor, has expired, has
  no clientAuth usage or carries no name (R-17-NET-12) is
  `unknown_ca` (48), `certificate_expired` (45), `bad_certificate` (42)
  or `unsupported_certificate` (43) / `certificate_unknown` (46) as the
  validation reports, and `"certificate rejected"`; a CertificateVerify
  that does not verify is `decrypt_error` (51), one with a scheme the
  request did not list `illegal_parameter` (47), a missing one
  `unexpected_message` (10), each `"TLS failure"`.
- A client that receives no CertificateRequest answers
  `unexpected_message` and fails with `"TLS failure"`.
- After its Finished the server protects every record, alerts included,
  with its application traffic key (RFC 8446 section 7.3).

### 17.12.1 SMTP submission

<!-- R-17-NET-14, normal -->

Call `Net.smtp_submit(host, port, hello_name, security, envelope, message, deadline)`
to perform one SMTP transaction. The result is `Result(SmtpDelivery, SmtpFailure)`.
The envelope, mailbox, security and result types are in `NetSmtp`.
The caller specifies the server, nonzero TCP port, EHLO identity and absolute
monotonic deadline. A numeric EHLO identity is sent as an SMTP address
literal. The deadline covers resolution, connection, TLS and
the transaction. The transport uses the same resolver, socket ownership
and TLS 1.3 trust profile as the Net HTTP client.

- `ImplicitTls` authenticates the server before reading the SMTP greeting.
  `RequiredStartTls` requires the STARTTLS extension in the EHLO reply
  and a 220 reply to STARTTLS. After authenticated TLS begins, the client
  discards the first EHLO's capabilities and issues EHLO again.
  `Cleartext` explicitly selects a trusted local submission path.
  The profile uses TLS server authentication and no SMTP AUTH credentials.
  Secure modes fail if TLS is unavailable or the service cannot be authenticated.
- The caller supplies distinct envelope and message values. `NetSmtp.mailbox`
  accepts ASCII dot-atom local parts and DNS domains with the local-part
  case preserved. `MailSender` permits an explicit null reverse path.
  Use one or more recipients. The message is seven-bit DATA with CRLF
  line breaks and at most 1,000 octets per line including CRLF before
  dot-stuffing. A final unterminated line gets CRLF. The transport applies
  SMTP dot transparency and the final DATA terminator.
- The client sends commands sequentially and reads complete SMTP replies,
  including multiline replies, before proceeding. The returned recipient
  decisions follow the input order and carry each RCPT reply code. If all
  recipients are rejected, return `RecipientsRejected` with those
  decisions. A negative DATA reply returns `MessageRejected` with its
  reply code and the recipient decisions. At least one successful RCPT
  and a positive final DATA reply are required for `Ok`. This reports acceptance by the receiving
  server. The client makes one submission attempt.
- Exceeding a wire limit, a malformed reply, a deadline, connection and
  TLS errors, and server refusal have distinct typed outcomes. Reply
  lines are limited to 512 octets including CRLF and a multiline reply
  to 65,536 octets. The transaction sends QUIT and awaits its reply
  while the session remains usable and the deadline permits. A shutdown
  failure after a final positive DATA reply leaves the acceptance result
  intact. The socket is released on success, failure or cancellation.

[RFC 5321](https://www.rfc-editor.org/rfc/rfc5321.html),
[RFC 3207](https://www.rfc-editor.org/rfc/rfc3207.html),
[RFC 8314](https://www.rfc-editor.org/rfc/rfc8314.html).
