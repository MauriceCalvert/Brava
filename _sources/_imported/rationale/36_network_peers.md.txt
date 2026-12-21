# 36. Network peers

[§17.12](../spec/library/net.md) specifies `Net`. This chapter records
why a connection is a pair of channels and a connection to a Brava
program is a remote link. It applies the principle of [chapter 35](35_process.md): Brava
communicates over channels; byte streams are the operating system's,
and stay for files and the console.

## 1. The problem

A socket is a byte stream with partial reads and writes, flow control,
half-close, resets and timeouts. Exposing it makes every program handle
those mechanics, and makes a program that reads and writes the same
connection from one task choose an order that can deadlock against a
peer doing the same. Two Brava programs on two machines also need what
a child process gets for free: to know who is on the other end.

## 2. What Brava chose

1. **A foreign peer is a pair of channels.** Output is an unbounded
   `Sender(ByteChunk)`; everything the peer and the transport report —
   data, progress, orderly end, loss, `Finished` — is one bounded stream
   of `ConnectionEvent`s. Exactly the shape of a foreign child (§17.33),
   so a program that talks to one can talk to the other.
2. **Peer-controlled data is bounded; the program's own is paced.** The
   event channel is bounded, so a fast peer is slowed by the transport's
   own flow control. Output never blocks a sender, which keeps one task
   from deadlocking; a program that forwards data it did not create
   bounds its buffering with the `Accepted` total, the same pacing as
   `InputTaken` for a child.
3. **Release is immediate; delivery is explicit.** Releasing a
   connection closes it at once. A program that needs its bytes
   delivered ends its output and waits for `Finished` or the matching
   `Accepted` total. A release that waited for an unknown peer would
   have no bound.
4. **A Brava peer is a remote link, always authenticated and
   encrypted.** `connect_link` and `accept_link` run TLS 1.3 with a
   certificate on both sides, then the link handshake of §17.8.3. There
   is no plain link over a network: an unauthenticated typed channel
   would hand a stranger the program's message types (R-16-SVC-1). A
   link trusts only the anchors its program names, not the system
   store, because a link is between parties that know each other.
5. **Datagrams are messages.** UDP needs no stream at all: outgoing
   datagrams go on a `Sender(Datagram)`, incoming ones arrive as
   events, and a full incoming channel leaves the system to drop
   datagrams, as the network may.
6. **Requests that complete stay functions.** `http_*` and `resolve`
   run to completion and return a value, as `Process.run` does; a
   program that only asks questions uses no channel.

## 3. What was rejected

- **`TcpConnection` as `ByteReader`/`ByteWriter`** (R-17-STREAM-6,
  retired). It put the socket's mechanics in every program.
- **A bounded output channel.** It restores backpressure on the program
  but brings back the single-task deadlock with a peer that also
  writes before it reads.
- **Plain links on a trusted network.** "Trusted" is a deployment fact
  the program cannot check; encryption and authentication are cheap
  next to the failure they prevent.
- **Client certificates in the HTTP client.** Out of scope for the
  request functions; a program that needs mutual authentication with
  another Brava program uses a link.
