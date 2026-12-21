## 17.33 Process

<!-- R-17-PROC-1, normal -->
`Process` starts other programs and talks to them over channels. It
describes a run in platform-neutral terms: a program, an argument
list, a working directory, an environment and the wiring of the three
standard streams. A foreign program's standard streams reach Brava as
channels of bytes (R-17-PROC-10); a Brava program started as a child
talks to its parent over a typed remote link (R-17-PROC-13). Every rule
of this section holds on every target; the notes headed *Realisation*
say how a target meets it and are informative.

`Process` is an API package built on a gateway (§16): its policy —
program resolution, validation, the capture loop of `run`, the release
sequence — is Brava in `Process` itself, and its few platform
operations are the `is separate` slots of the consumer package
`ProcessHost` (§12.14). The build binds one provider to `ProcessHost`:
`ProcessHostWindows`, `ProcessHostLinux`, or the deterministic test
provider `ProcessHostScripted` (R-17-PROC-17). The runtime moves bytes
between a child's operating-system streams and its channels; no program
sees those streams. Every function of `Process` that starts, waits on,
signals or communicates with a child is impure (R-00-PURITY-1);
`command`, `text` and `text_replacing` are pure.

A native build binds `ProcessHost` and `Clock` to the providers for
its target in the manifest (§14.3). Windows uses `ProcessHostWindows`
and `ClockWindows`. Linux uses `ProcessHostLinux` and `ClockLinux`.

```brava
package Process is
    use File          # OsName
    use Environment   # EnvEntry
    use Channel       # Sender, Receiver
    use Concurrent    # RemoteSender, RemoteReceiver, LinkError
    use Memory        # optional types
    use Streams       # NativeErrorCode
    use Time          # Duration, Instant
public

    # ---- Describing a run ------------------------------------------

    type EnvironmentPlan is
        (Inherit,
         Extend(entries: List(Environment.EnvEntry)),
         Replace(entries: List(Environment.EnvEntry)))

    type CaptureLimit  is 1..MAX_LENGTH
    type EventCapacity is 1..65_536
    type ByteChunk is BoundedList(Byte, 65_536)
    type FailureMessage is BoundedString(256)
    type StreamName is (StandardInput, StandardOutput, StandardError)

    type Input  is (NoInput, InheritInput, FromChannel, Feed(bytes: List(Byte)), LinkInput)
    type Output is (Discard, InheritOutput, ToChannel,
                    Capture(limit: CaptureLimit), ToStandardOutput, LinkOutput)
    type Containment is (Contained, Uncontained)

    group Command is
        program:     File.OsName
        arguments:   List(File.OsName)     = List()
        directory:   @File.OsName          = NONE
        environment: EnvironmentPlan       = Inherit
        stdin:       Input                 = NoInput
        stdout:      Output                = Discard
        stderr:      Output                = Discard
        containment: Containment           = Contained
        grace:       @Duration             = NONE
        events:      EventCapacity         = 64
    end Command

    function command(program: String, arguments: List(String))
        return Result(Command, ProcessError)
        require none
        ensure  none

    # The Command for a Brava program to be linked: stdin LinkInput,
    # stdout LinkOutput, stderr InheritOutput.
    function linked(program: File.OsName, arguments: List(File.OsName)) return Command
        require none
        ensure  none

    # ---- Program resolution ----------------------------------------

    function locate(program: File.OsName, plan: EnvironmentPlan)
        return Result(File.OsName, ProcessError)
        require none
        ensure  none

    # ---- Outcomes --------------------------------------------------

    type ExitCode     is 0..4_294_967_295
    type SignalNumber is 1..127
    type ExitStatus   is (Exited(code: Process.ExitCode), Signalled(signal: SignalNumber))
    type ByteTotal    is 0..MAX_LENGTH
    type ArgumentPosition is 0..MAX_LENGTH

    type ProcessErrorKind is
        (InvalidCommand, InvalidName, NotFound, NotExecutable,
         PermissionDenied, Unrepresentable, ContainmentUnavailable,
         EndUnavailable, NotLinked, TimedOut, OutputLimit,
         ResourceExhausted, HostFailure)

    group ProcessError is Equatable, Formattable
        kind:        ProcessErrorKind
        message:     String               = ""
        position:    @ArgumentPosition    = NONE    # InvalidName, Unrepresentable
        stream:      @StreamName          = NONE    # OutputLimit
        partial:     @Completed           = NONE    # TimedOut, OutputLimit from run
        link:        @LinkError           = NONE    # a failed link handshake
        native_code: @NativeErrorCode     = NONE
    end ProcessError

    group ChildFailure is Equatable, Formattable
        kind: ProcessErrorKind
        message: FailureMessage
        native_code: @NativeErrorCode = NONE
    end ChildFailure

    # ---- What a child reports --------------------------------------

    type ChildEvent is
        (OutputChunk(stream: StreamName, bytes: ByteChunk),
         OutputEnded(stream: StreamName),
         InputTaken(total: ByteTotal),
         InputClosed(accepted: ByteTotal),
         Ended(status: ExitStatus),
         Failed(error: ChildFailure),
         Finished)

    # ---- A running child -------------------------------------------

    class Child is Releasable
    public
        function start(command: Command, deadline: @Instant)
            return Result(Child, ProcessError)
            require none
            ensure  none
        function take_input(child: Child)  return Result(Sender(ByteChunk), ProcessError)
            require none
            ensure  none
        function take_events(child: Child) return Result(Receiver(ChildEvent), ProcessError)
            require none
            ensure  none
        function take_link(child: Child, deadline: Instant)
            return Result(Concurrent.Link(Out, In), ProcessError)
            require none
            ensure  none
        function status(child: Child) return @ExitStatus
            require none
            ensure  none
        function terminate(child: Child) return Result(ExitStatus, ProcessError)
            require none
            ensure  none
        function release(child: Child)
            require none
            ensure  none
    end Child

    # ---- The child's side of a link --------------------------------

    function drop_privileges() return Result(Boolean, ProcessError)
        require none
        ensure  none
    function parent_link(deadline: Instant) return Result(Concurrent.Link(Out, In), ProcessError)
        require none
        ensure  none

    # ---- Running to completion -------------------------------------

    group Completed is Equatable, Formattable
        status: ExitStatus
        stdout: List(Byte)
        stderr: List(Byte)
    end Completed

    function run(command: Command, deadline: @Instant)
        return Result(Completed, ProcessError)
        require none
        ensure  none

    function text(bytes: List(Byte)) return @String
        require none
        ensure  none
    function text_replacing(bytes: List(Byte)) return String
        require none
        ensure  none

end Process
```

`take_link` and `parent_link` are generic in the link's message types
`Out` (sent) and `In` (received), which the declared type of the
binding they initialise fixes (R-17-LINK-1).

### 17.33.1 Describing a run

<!-- R-17-PROC-2, normal -->
**Names are operating-system names.** The program, each argument, the
directory and every environment name and value are `OsName`s
(R-16-OSNAME-1), so a child can be given any name the platform holds,
text or not. An `OsName` holding U+0000 cannot cross to a child; such a
name is `InvalidName`. `command(program, arguments)` is the `String`
form: it converts each string with `from_string` for `OsName` and returns
`Err` with kind `InvalidName` and the `position` of the first string
the platform cannot hold (the program is position 0, the arguments
1..n).

<!-- R-17-PROC-3, normal -->
**Program resolution.** Before any provider is called, `Process`
resolves `program` to an absolute path, by one rule on every target:

- A `program` that contains a directory separator names a file: it is
  made absolute against the child's directory (`directory`, else the
  parent's working directory).
- A `program` without a separator is searched in the directories of
  the `PATH` variable as the child's environment plan defines it, in
  order. In each directory the name is tried with each of the target's
  executable suffixes, in order, and then as given. Only absolute
  entries are searched: an empty or relative entry is skipped, so the
  current directory is searched only when `PATH` names it by an
  absolute path.
- The first existing regular file is the program. None is `NotFound`;
  a file the platform will not execute is `NotExecutable`.

`locate(program, plan)` applies this rule and returns the path, so a
caller can see exactly what `start` and `run` would execute.

*Realisation.* The directory separator is `/` on Linux and `\` or `/`
on Windows; `PATH` separates entries with `:` on Linux and `;` on
Windows; the executable suffixes are none on Linux and `.exe`, `.com`
on Windows. Every provider receives the resolved absolute path
(Windows: as `lpApplicationName`).

<!-- R-17-PROC-4, normal -->
**The argument list is the contract.** The child receives `program`'s
resolved path as its argument 0 and `arguments` as its arguments 1..n,
exactly: no shell, no word splitting, no expansion. When the target
cannot deliver the list so that the child's `Args` (§17.13) read it
back exactly, the program is not started: the result is
`Unrepresentable`, with the `position` of the first argument concerned
(0 when the program itself is the cause).

*Realisation.* Linux passes the list itself (`execve`). Windows passes
one command line, which the child parses; `ProcessHostWindows` builds
it by the rule of the parser that will read it:

- For a program that parses by the C runtime's rule — nearly every
  program, and the default — the line is quoted by that rule, which the
  child reads back exactly.
- For the system `cmd.exe`, the line is its switches followed by the
  final argument verbatim (`cmd.exe /d /s /c script`): `cmd.exe` reads
  its switches and takes the rest of the line as its command, so the
  command arrives as written. A switch holding a space or a quote, or
  an argument after the command, is `Unrepresentable`.
- A `.bat` or `.cmd` file is run by Windows through `cmd.exe`, whose
  rules cannot carry an argument list exactly; it is `Unrepresentable`
  at position 0. Such files run through `Shell` (§17.41), whose caller
  writes `cmd.exe` syntax on purpose.

A program that parses its command line by a private rule cannot be
identified from outside; it receives the line quoted by the C runtime's
rule.

<!-- R-17-PROC-5, normal -->
**Environment.** `Inherit` gives the child the parent's variables at
the moment of the start. `Extend(entries)` gives it the parent's
variables with each name `entries` sets taking `entries`' value.
`Replace(entries)` gives it exactly `entries`. A name set twice in
`entries` is `InvalidCommand`; names compare as the target compares
them (case-insensitively on Windows).

<!-- R-17-PROC-6, normal -->
**Stream wiring.** Each standard stream is wired once, at the start:

| Wiring | The child sees |
| --- | --- |
| `NoInput` | an input that is at end of stream from the first read |
| `InheritInput`, `InheritOutput` | the parent's own stream |
| `FromChannel` | an input carrying what the parent sends on the input channel (R-17-PROC-10) |
| `ToChannel` | an output whose bytes reach the parent as `OutputChunk` events (R-17-PROC-10) |
| `Feed(bytes)` | an input carrying `bytes`, then end of stream |
| `Discard` | an output that accepts and drops every byte |
| `Capture(limit)` | an output whose bytes `run` collects, up to `limit` |
| `ToStandardOutput` | for stderr: the destination of stdout, one interleaved stream |
| `LinkInput`, `LinkOutput` | the transport of a remote link to the parent (R-17-PROC-13) |

`ToStandardOutput` is a wiring for `stderr`; on `stdout` it is
`InvalidCommand`. `LinkInput` and `LinkOutput` go together, on `stdin`
and `stdout`; either alone, or `LinkOutput` on `stderr`, is
`InvalidCommand`. `Feed` and `Capture` are serviced by `run`
(R-17-PROC-14); `start` rejects a command using them with
`InvalidCommand`, since the caller of a started child receives its own
events.

### 17.33.2 What a child receives

<!-- R-17-PROC-7, normal -->
**Inheritance.** A child receives exactly three handles from its
parent: its standard input, output and error, as wired. Every other
handle of the parent — files, sockets, other children's pipes — stays
in the parent.

*Realisation.* Windows: `STARTUPINFOEX` with a
`PROC_THREAD_ATTRIBUTE_HANDLE_LIST` naming exactly the three handles.
Linux: the child moves its three descriptors to 0, 1 and 2 and closes
every descriptor from 3 up (`close_range`) before `execve`.

<!-- R-17-PROC-8, normal -->
**Containment.** A `Contained` child is its process tree: every process
it starts, and every process those start, belongs to it, and no process
of the tree can leave it. Terminating or releasing the child ends the
whole tree. A target that cannot enforce this for the start at hand
returns `ContainmentUnavailable` before the program runs. An
`Uncontained` child is the direct process only: terminating it ends
that process, and the processes it started continue.

*Realisation.* Windows: the child is created suspended, assigned to a
job object that ends its processes when closed and allows no
breakaway, then resumed. Linux creates the child inside its own cgroup
v2 group within a delegated subtree (`CLONE_INTO_CGROUP`). A new
cgroup namespace under `nsdelegate` confines migration to that group.
The child runs in new user and PID namespaces, with its own user and
group IDs mapped, and cannot gain privilege across exec. The parent
terminates the tree through `cgroup.kill` and waits for it to empty.
Where delegation or the necessary namespace controls are unavailable,
the start returns `ContainmentUnavailable`.

<!-- R-17-PROC-18, normal -->
**Privileges.** A child gains no privilege from its parent beyond the
rights of its user. Linux: the child clears its ambient capability set
before `execve`, so a capability reaches a child only through the file
capabilities of its own executable, and only for an `Uncontained` child,
since a `Contained` child cannot gain privilege across exec
(R-17-PROC-8). Windows: privileges belong to the user's token, so a
child holds the privileges its parent holds; a parent that has called
`drop_privileges` passes on the reduced token.

`drop_privileges()` removes every privilege the calling process holds
beyond those of an ordinary process of its user, permanently, and
returns `Ok(true)`. A program calls it once it has done the work that
needs the privilege: a server, after binding its listening ports. Linux:
it clears the permitted, effective, inheritable and ambient capability
sets and sets `no_new_privs`, so no later exec regains a capability.
Windows: it removes every privilege from the process token that can be
removed (`SE_PRIVILEGE_REMOVED`). A step the system refuses is `Err`
with kind `HostFailure`. Some privileges may already be gone and others
kept, so a program that needed the drop ends rather than continuing
with privileges it cannot account for.

### 17.33.3 Starting and owning a child

<!-- R-17-PROC-9, normal -->
**Start.** `Child.start(command, deadline)` validates `command`
(R-17-PROC-2, -5, -6), resolves the program (R-17-PROC-3) and starts it.
It returns `Ok(child)` once the program is running, and is acquired
under `with … when Err` (R-15-WITH-23). A program that cannot be
started is `Err` with the kind that names the cause (R-17-PROC-16); a
start that has not completed by `deadline` is `TimedOut`. When a start
fails part way, every resource acquired for it, a process already
created included, is released before `start` returns.

<!-- R-17-PROC-10, normal -->
**A child's channels.** Every child has an event channel, and a child
whose stdin is `FromChannel` has an input channel. `take_events` and
`take_input` each move one end to the caller, once; a second take, or
`take_input` on a child whose stdin is wired otherwise, is
`EndUnavailable`. The ends are ordinary channel ends (§13): single
holders, `Releasable`, able to outlive the child.

- **Input** is a `Sender(ByteChunk)` on an unbounded channel, so a send
  never waits. Each message holds up to 65,536 bytes. The runtime writes the bytes to the child's stdin in
  order as the child reads them. Releasing the `Sender` is the end of
  the child's input. When the child stops reading — it closes its stdin
  or ends — the runtime keeps receiving and drops what arrives, and
  reports `InputClosed(accepted)` with the count of bytes accepted by
  the child's stdin pipe, so a send never meets a closed channel
  (R-13-CLIFE-2). Bytes accepted by the pipe may still be unread when
  the child closes stdin or exits.
- **Events** arrive on a `Receiver(ChildEvent)` bounded at the
  command's `events` capacity, in the order the runtime observes them:
  `OutputChunk(stream, bytes)` for each chunk read from a `ToChannel`
  output, at most 65,536 bytes; `OutputEnded(stream)` once per
  `ToChannel` output; `InputTaken(total)`, the running count of input
  bytes accepted by the child's stdin pipe, coalesced so that only the
  latest total waits in the channel; `InputClosed(accepted)` at most once;
  `Ended(status)` once, when the direct child ends; `Failed(error)` when
  the runtime cannot service a stream, with a diagnostic of at most 256
  code points; and `Finished` last, once the
  child has ended and every `ToChannel` output has ended. After
  `Finished` the channel is closed for receiving.
- A full event channel stops the runtime reading the child's outputs,
  so a child that writes faster than its parent receives waits, as it
  would on a full pipe. Since input sends never wait, a single task can
  send all its input and then receive events without deadlock. Input
  buffering is the program's own: a program that passes on bytes it
  received from elsewhere bounds it by sending no further than a chosen
  margin past the latest `InputTaken` total.

<!-- R-17-PROC-11, normal -->
**Status and termination.** `status(child)` returns the child's exit
status once the direct child has ended, and `NONE` before; it returns
at once. `terminate(child)` ends the child as R-17-PROC-8 defines — the
whole tree when `Contained` — and returns the direct child's exit
status; for a child that has already ended it returns that status. A
child's end and the end of its outputs are independent events: a child
can end while a descendant still holds its output open, and can close
an output and keep running. `Ended` and `OutputEnded` report each as it
happens.

`Exited(code)` is a program's own exit; `Signalled(signal)` is an end
by a signal, on targets that have signals.

*Realisation.* Windows reports every end as `Exited`, with the 32-bit
exit code. Linux reports `Exited` with codes 0..255, or `Signalled`.

<!-- R-17-PROC-12, normal -->
**Release.** Releasing a child runs, in order: end its input, unless
the caller holds the input `Sender`; wait for the direct child to end
until `grace` has passed (`NONE`: no wait); terminate it if it is still
running (R-17-PROC-11); collect its exit status; close the streams the
runtime held for it. When release returns, no process of the child —
of its tree, when `Contained` — is running, and the runtime holds
nothing for it. A channel end the caller took stays the caller's: an
event `Receiver` then delivers what was already sent, ending with
`Finished`. Release always completes, and takes at most `grace` plus
the time termination takes.

The end of the child's input is the portable request to stop: every
program can observe it, and `grace` is the time it gets to act on it.

### 17.33.4 Linked Brava children

<!-- R-17-PROC-13, normal -->
A Brava program started with `LinkInput` and `LinkOutput` — the
`Command` that `linked(program, arguments)` returns — talks to its
parent over a remote link (§17.8.3) whose transport is its stdin and
stdout.

- The parent calls `take_link(child, deadline)` once; the child calls
  `parent_link(deadline)`. Each returns a `Concurrent.Link(Out, In)`
  after the link's handshake (R-17-LINK-3) has succeeded: the parent's
  `Out` must be the child's `In`, and the reverse. A failed handshake
  is `Err` with the `LinkError` in `link`; a second `take_link`, or
  `take_link` on a child not started linked, is `EndUnavailable`.
- `parent_link` in a program its parent did not start linked is
  `NotLinked`. A second call is `EndUnavailable`. A linked program's
  `Io` standard output goes to standard error, and its `Io` input
  sees end of input. The standard streams reserved for the link carry
  only its wire frames.
- The child's stderr is wired as the `Command` says (`InheritOutput`
  for `linked`). With `LinkOutput`, stderr wiring of
  `ToStandardOutput` is `InvalidCommand`. Its events channel reports `Ended` and `Finished` as
  for any child. The link reports the end of the child as
  `LinkLost` on every waiting operation (R-17-LINK-5).

### 17.33.5 Running to completion

<!-- R-17-PROC-14, normal -->
**`run(command, deadline)`** starts `command` with each `Feed` wired
`FromChannel` and each `Capture` wired `ToChannel`, sends the `Feed`
bytes in chunks of at most 65,536 bytes and ends the input, and receives
events until `Finished`. It
returns `Ok` with the exit status and the captured bytes, whatever the
status. An output wired other than `Capture` leaves its field of
`Completed` empty. A `LinkInput` or `LinkOutput` wiring is
`InvalidCommand`.

- When `deadline` passes first, the child is terminated (R-17-PROC-11)
  and the result is `TimedOut`, with `partial` holding the bytes
  captured so far.
- When a captured stream exceeds its `limit`, the child is terminated
  and the result is `OutputLimit`, naming the `stream`, with `partial`
  holding the first `limit` bytes of it and what the other stream
  captured.
- A failure to start is the error `start` returns.

`run` releases the child before it returns, in every outcome. A program
that only runs children to completion uses no channel.

<!-- R-17-PROC-15, normal -->
**Output is bytes.** A foreign program's output is a byte sequence with
no encoding promise, and `OutputChunk` events and `Completed` hold it as
bytes. `text(bytes)` decodes UTF-8 and returns `NONE` when `bytes` is
not valid UTF-8; `text_replacing(bytes)` decodes, with U+FFFD in place
of each maximal invalid subsequence (§17.30).

### 17.33.6 Errors

<!-- R-17-PROC-16, normal -->
Every failure is an `Err` whose `kind` decides it; `message` and
`native_code` serve diagnostics.

| Kind | Meaning |
| --- | --- |
| `InvalidCommand` | the command breaks a rule of §17.33.1 |
| `InvalidName` | a name the platform cannot hold or pass (R-17-PROC-2) |
| `NotFound` | resolution found no program (R-17-PROC-3), or `directory` does not exist |
| `NotExecutable` | the program exists and is not an executable for this target |
| `PermissionDenied` | the system refuses to run the program or to enter the directory |
| `Unrepresentable` | the target cannot deliver the argument list exactly (R-17-PROC-4) |
| `ContainmentUnavailable` | `Contained` is not enforceable for this start (R-17-PROC-8) |
| `EndUnavailable` | a take of a channel end or link not on offer (R-17-PROC-10, -13) |
| `NotLinked` | `parent_link` in a program not started linked (R-17-PROC-13) |
| `TimedOut` | a deadline passed |
| `OutputLimit` | a captured stream exceeded its limit (R-17-PROC-14) |
| `ResourceExhausted` | the system lacks the processes, handles or memory the operation needs |
| `HostFailure` | the operating system refused the operation for another reason |

### 17.33.7 The scripted provider

<!-- R-17-PROC-17, normal -->
`ProcessHostScripted` is a plain package providing `ProcessHost` for
tests. The test gives it a script: for each expected start, the
resolved program, the arguments and environment to expect, the bytes
each output delivers, the input to expect, and the exit status. A start
other than the one the script expects next is `NotFound`, with a
`message` naming the start. A run under it is deterministic, and its
waits advance the mocked clock (§17.14.6). A program that runs other
programs is tested through it without running any.

Bind `ProcessHost` to `ProcessHostScripted` and `Clock` to
`ClockMocked` in the test manifest. Call `ProcessScript.install` with
the expected starts in order before running the test. Each
`ProcessScript.ScriptedStart` includes the exit status and can specify
how long the child runs on the mocked clock. An unmatched start leaves
the next script entry available.
