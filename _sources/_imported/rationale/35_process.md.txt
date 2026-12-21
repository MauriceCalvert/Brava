# 35. Running programs

[§17.33](../spec/library/process.md) specifies `Process` and
[§17.41](../spec/library/shell.md) `Shell`. This chapter records why
they look the way they do. They replace `Dos`, whose name read as
MS-DOS and whose normative text was written in Windows terms
(CreateProcessW, job objects, handle lists, `cmd /c`).

## 1. The problem

Starting a program is the most platform-shaped operation a library
offers. Windows hands a child one command line that the child parses;
Linux hands it an argument vector. Windows ends a process with an exit
code; Linux also ends one by a signal. Windows contains a process tree
with a job object; Linux with a cgroup. A design that starts from either
platform leaks it into every caller.

The second problem is the classic one: a parent reading a child's
stdout to the end while the child blocks writing a full stderr pipe.
Every process library has to answer it.

## 2. What others did

- **Rust** (`std::process::Command`) takes an argument list and quotes
  it for Windows by the C runtime's rule. In 2024 it, like several other
  languages, was found to run `.bat` files through `cmd.exe` with that
  quoting, which `cmd.exe` does not honour ("BatBadBut"); the fix was to
  refuse arguments it cannot escape for `cmd.exe`.
- **Python** (`subprocess`) offers `communicate()`, which drains both
  pipes with threads on Windows and `poll` elsewhere; the lower-level
  API leaves the deadlock to the caller. `shell=True` makes the shell
  a flag of the ordinary call.
- **Go** (`os/exec`) copies each pipe on its own goroutine; one task per
  pipe is cheap there.
- **Java** (`ProcessBuilder`) offers `redirectErrorStream`, merging
  stderr into stdout, which removes the second pipe instead of servicing
  it.

None of them contains the process tree by default, and most search the
current directory on Windows because `CreateProcessW` does.

## 3. What Brava chose

1. **A platform-neutral model, with platforms as providers.** A run is
   a `Command`: program, argument list, directory, environment plan,
   stream wiring, containment, grace. `Process` holds all policy in
   Brava; `ProcessHost` declares a handful of mechanical slots (§12.14);
   Windows, Linux and a scripted test provider fill them. The spec states
   guarantees, and the *Realisation* notes say how each target meets
   them.
2. **The argument list is the contract, and the provider owns the
   translation.** On Windows the provider builds the command line by the
   rule of the parser that will read it: the C runtime's for programs,
   `cmd.exe`'s for the system shell. Where no rule delivers the list
   exactly — a batch file — the start fails with `Unrepresentable`
   rather than delivering something else. That is the BatBadBut lesson
   applied as a rule, not as a patch.
3. **Resolution is Brava's, not the platform's.** `Process` finds the
   program on `PATH` itself, skipping relative and empty entries, and
   passes the provider an absolute path. The current directory is never
   searched implicitly on any target, which closes binary planting on
   Windows.
4. **Inheritance and containment are rules, not options.** A child
   inherits its three standard streams and nothing else. A child is its
   process tree unless the caller writes `Uncontained`. Where a target
   cannot enforce containment — Linux without a delegated cgroup — the
   start fails: a weaker guarantee with the same name would be a lie a
   caller cannot detect. A process group was rejected as a fallback,
   since a process leaves its group with one call.
5. **Brava communicates over channels; streams are the OS's.** A
   byte stream is how an operating system moves bytes, not how Brava
   programs talk. Files and the console
   stay streams (§17.35): they are data, not peers. A child is a peer,
   so the runtime absorbs its streams and hands the program channels:
   - a foreign program's stdin is an unbounded `Sender(ByteChunk)`
     (releasing it ends the input) and everything it reports — output
     chunks, the end of each output, its exit, a final `Finished` —
     arrives on one bounded `Receiver(ChildEvent)`;
   - a Brava child talks to its parent over a typed remote link
     (§17.8.3), with the transport, framing, layout encoding and type
     handshake inside the runtime.

   This removes the classic subprocess deadlock instead of answering
   it: input sends never wait, a full event channel only slows the
   child, so a single task can send everything and then receive. The
   Go answer (a task per pipe) and the Python answer (`communicate`)
   are both unnecessary; `run` stays for programs that only want the
   result, and uses no channel the caller sees.
6. **End of stream and exit are messages.** `OutputEnded`, `Ended` and
   `Finished` are events, and the end of a link direction is `Closed`,
   so the ordinary end of a conversation is never the `ChannelClosed`
   panic of a closed channel (R-13-CLIFE-4). A link's weaker guarantees
   — a value handed is not a value received, every operation has a
   deadline, the link can be lost — are in the types of its ends
   (`RemoteSender`, `RemoteReceiver`), which are not `Sender` and
   `Receiver`, as the rules for remote links require (§17.8.3).
7. **Output is bytes.** A child promises no encoding. `Completed` holds
   bytes; `text` and `text_replacing` decode on request.
8. **Capture is always bounded.** `Capture(limit)` has no unbounded
   form, so a chatty child produces `OutputLimit`, not an exhausted
   parent.
9. **No portable polite stop.** Windows has no SIGTERM for an arbitrary
   process. The portable request is the end of the child's input, the
   grace is the time to act on it, termination is the end. A
   platform-specific stop request belongs to a platform package.
10. **The shell is a program.** `Shell.command(script)` returns an
    ordinary `Command` for the system shell, located from the system and
    never from `PATH`. Its spec says plainly that the script's language
    is the target's.

## 4. What was rejected

- **Keeping `Dos` and fixing its defects.** The surface carried two
  implementations (batch and streaming) of different strength, `String`
  names where `Args` and `Environment` use `OsName`, decoded output, and
  safety as opt-in booleans. Each fix would have changed the surface
  anyway.
- **A raw command-line field in `Command`.** It would make every caller
  responsible for Windows quoting. The one parser that needs a raw line,
  `cmd.exe`, is known to the provider and handled there.
- **Byte streams as the child interface, with a channel adapter.** The
  first version of this specification gave a child
  `PipeReader`/`PipeWriter` ends, a readiness primitive `await_any` and
  a `Concurrent.pump` adapter for programs wanting channels. It put the
  OS's model in the user surface and made every program that streams
  with a child solve the two-pipe deadlock itself. Replaced the same day
  by decision 5.
- **Containment opt-in.** The safe behaviour is the default; the unsafe
  one is spelled out.
