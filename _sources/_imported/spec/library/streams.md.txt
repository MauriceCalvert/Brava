## 17.35 Streams

`Streams` defines byte I/O over concrete endpoints. Generic operations
accept types satisfying the stream contracts and call their methods
directly. Offsets count bytes from zero and use the nonnegative signed
64-bit range. An individual transfer is limited to `MAX_CHUNK_BYTES`
(65,536 octets). Larger transfers use successive chunks.

`ReadLimit`, `WriteCount`, `ByteOffset` and `MemoryCapacity` are integer
quantity types in `Information.Octet` (R-02-UNIT-4), and `MAX_CHUNK_BYTES`
is the named quantity `65_536 * Octet`: `read_bytes(source, 4_096 * Octet)`,
`seek(stream, 0 * Octet)`. A bare `4_096` is `E_UNIT_MISSING`, the literal
zero excepted. The byte lists and their `count` stay plain numbers;
`count(bytes) * Octet` is the size of a list as a quantity and
`size / Octet` the number a subscript or a slice takes.

<!-- R-17-STREAM-1, normal -->
A `ByteReader` takes a mutable loan and a positive `ReadLimit`, and
returns `Result(ReadStep, StreamError)`. `Data` holds a nonempty byte
list no longer than the requested limit. A short read may precede
more data. `EndOfStream` repeats until the endpoint is repositioned.
A `ByteWriter` takes a mutable loan and a byte list of at most
`MAX_CHUNK_BYTES` bytes. Success accepts a positive prefix of nonempty
input and reports its length. Empty input succeeds with zero bytes.
An error from one primitive call reports no progress in that call.
`ByteSeeker` adds `position` and absolute `seek`.

<!-- R-17-STREAM-2, normal -->
`MemoryReader(bytes)` reads from its byte-list value. The initial cursor
is zero, and copies of the reader advance independently. Seeking to
any position through the length inclusive succeeds. A seek beyond the
length returns `InvalidOffset` and leaves the position intact.
`memory_writer(capacity)` creates empty bounded output. A write may
accept the prefix that fits. Nonempty input to a full writer returns
`CapacityExceeded`. `snapshot` produces the current bytes as an
independent list value.

<!-- R-17-STREAM-3, normal -->
`write_all` writes a list in successive chunks, reporting the total
accepted prefix on success or failure. `copy_bytes` accepts a maximum
total byte count and stops on that count or EOF. It returns the number
accepted and which condition stopped it. It does not read after the
limit. An error identifies the failing side, the accepted count and
any bytes already read but still unwritten. Helpers return
`InvalidProgress` when a concrete implementation violates the transfer
bounds they rely on.

`read_exact` reads a caller-supplied byte count within `MemoryCapacity`
and returns those bytes. It does not consume bytes beyond that count.
Early EOF returns `UnexpectedEnd` with the bytes received so far.

<!-- R-17-STREAM-5, normal -->
`read_buffer(capacity)` and `write_buffer(capacity)` create bounded
adapter state. The caller continues to own the endpoint and lends it
alongside the buffer. `read_buffered` serves unread bytes before
performing another read-ahead. `reset_read_buffer` discards read-ahead
and clears EOF, for use after repositioning the endpoint.
`write_buffered` accepts a prefix that fits in the buffer. When the
buffer is full it first flushes buffered bytes. `flush` reports how
many pending bytes the endpoint accepted and keeps the remaining
suffix on error. The caller explicitly flushes before releasing
an endpoint whose output should be complete.

<!-- R-17-STREAM-4, normal -->
`File.open_reader(path)` and `File.open_writer(path, mode)` acquire
regular-file endpoints under `with … when Err`. Both accept `String`
and `OsName` paths. `Truncate` creates or empties the file, `Append`
creates or appends to it, and `CreateNew` fails if the path exists.
`FileReader` provides absolute seek and position. Each endpoint closes
its handle on release. Open, transfer, and seek run on a bounded native
worker queue. A caller waits through the scheduler completion boundary.
If the caller is cancelled, the worker retains the endpoint and buffer
until it has retired the operation. A cancelled operation that has
already started can still have affected the file.

Streams serve data a program reads and writes: files, the console and
values in memory. A program talks to a child process or a network peer
through channels (§17.33, §17.12), whose bytes the runtime moves; the
framing helpers below also apply to the bytes such a channel carries.

### 17.35.1 Protobuf framing

<!-- R-17-PROTOBUF-FRAME-1, normal -->
`Protobuf` reads and writes size-delimited encoded messages through
`ByteReader` and `ByteWriter`. A message frame is an unsigned base-128
length in one through five bytes followed by exactly that many bytes.
The maximum representable length is 2,147,483,647. Each call also takes
a caller-supplied maximum. The reader rejects oversized frames before
consuming the body. It reports `EndOfFrames` only before a new prefix
and reports truncation inside a prefix or body. The writer reports
the number of wire bytes accepted, including the prefix. A framing
error reports the wire bytes transferred before the error. Message
bytes are opaque to the framing package.

<!-- R-17-PROTOBUF-FRAME-2, normal -->
Hostile input (R-00-INPUT-3, R-00-INPUT-5). A prefix has one spelling and
at most `MAX_PREFIX_BYTES = 5` bytes: a longer prefix, a length above
2,147,483,647, and a non-minimal prefix (a final byte of zero after other
bytes, as `0x80 0x00` for zero) are `InvalidLength`. A claim above the
caller's maximum is `TooLarge`, decided before the body is read or
allocated. `MAX_FRAME_DEFAULT = 67,108,864` is the maximum for a caller
with no reason for another. Truncation at any byte is `TruncatedFrame`.

### 17.35.2 Schema-aware Protobuf messages

<!-- R-17-PROTOBUF-SCHEMA-1, normal -->
A `MessageSchema` maps Protobuf field numbers to `FieldSpec` values.
The declared field kind selects unsigned, two's-complement or Zigzag
varints, booleans, fixed-width 32- and 64-bit words, bytes, UTF-8
strings, or embedded messages. `decode_message` returns ordered
`MessageField` values and retains undeclared fields in their wire
value form. A declared repeated numeric field accepts packed and
unpacked input. `encode_message` writes unpacked field occurrences in
the order supplied.

<!-- R-17-PROTOBUF-SCHEMA-2, normal -->
For embedded fields, a `SchemaRegistry` maps schema numbers to child
schemas. The codec validates embedded messages up to 64 levels deep.
An `EmbeddedValue` holds the validated child bytes, which callers
can decode with the child schema. `read_message` and `write_message`
compose the message codec with delimited framing on any `ByteReader`
or `ByteWriter`. The caller supplies a maximum encoded size.
Framing and message errors have distinct result variants.
