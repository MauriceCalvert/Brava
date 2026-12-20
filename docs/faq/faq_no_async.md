# FAQ 19 — Why no async/await?

Brava has no `async` keyword, no `await` keyword, and no distinction
between synchronous and asynchronous functions. Every function has one
calling convention. If you come from JavaScript, C#, Python, Rust, or
Kotlin, where async/await is central to I/O handling, this will seem
like a major omission. This FAQ explains the alternative and the
reasoning.


## What happens in other languages

### JavaScript

JavaScript is single-threaded. Long-running I/O (network requests, file
reads, timers) cannot block the main thread without freezing the UI. The
language evolved from callbacks to promises to `async`/`await`, each
layer improving ergonomics. Today, `async`/`await` is essential to
JavaScript — without it, the language cannot do I/O practically. This
was a well-motivated design that solved a real problem.

### C#

C# introduced `async`/`await` in 2012, and it has been widely
adopted. Asynchronous methods return `Task<T>`, and the compiler
generates state machines to handle suspension and resumption. The
model is well integrated with the language and has enabled high-
performance server applications. The trade-off is that every method in
an async call chain must be marked `async`, and mixing sync and async
code requires care to avoid deadlocks.

### Python

Python added `async`/`await` in 3.5 with the `asyncio` library.
The ecosystem is split: the standard library's I/O is synchronous,
while `asyncio`, `aiohttp`, and similar libraries are asynchronous.
This means two versions of many operations exist (synchronous `open()`
vs asynchronous `aiofiles.open()`). The community has managed this
split pragmatically, but it is a recurring source of friction.

### Rust

Rust's `async`/`await` generates zero-cost state machines. The model
is powerful and efficient, but it adds complexity: futures must be
polled, async functions return opaque types, and the interaction
between `async`, lifetimes, and the borrow checker can be challenging.
Rust's async ecosystem (Tokio, async-std) is mature and performant.

### Go

Go has no async/await. Goroutines (lightweight threads) handle
concurrency, and the runtime multiplexes them onto OS threads. Every
function call is synchronous from the programmer's perspective. When a
goroutine blocks on I/O, the runtime schedules another goroutine on
the same OS thread. This model has been in production since 2009 and
handles millions of concurrent connections in systems like Kubernetes,
Docker, and CockroachDB.


## What Brava does

Brava takes Go's approach. All function calls are synchronous from the
programmer's point of view. The runtime multiplexes lightweight tasks
onto a pool of OS threads with a preemptive work-stealing scheduler. A
blocking call (a channel receive, a file read, a gateway call) blocks
only the task that makes it; other tasks continue.

Tasks come from the `Task` package. Every task belongs to a scope,
which a `with` statement holds; when the scope ends, any task still
running is cancelled and its cleanup completes before the program
moves on:

```brava
use Task

function main() is
    with root: TaskScope = Task.scope()
        north: Task(Summary) = Task.start(root, summarise, "north.csv")
        south: Task(Summary) = Task.start(root, summarise, "south.csv")
        first: Summary = Task.join(north)     # blocks this task only
        second: Summary = Task.join(south)
        report(first, second)
    end with
end main
```

`summarise` is an ordinary function that reads and totals a file. It
has no special marking: the same function can be called directly, or
started as a task. `Task.start` passes it the remaining arguments;
`Task.join` waits for its result and re-raises its panic, if it had
one.

Concurrency is gateway-side in Brava. The core of the language and its
library is single-task: a program that starts no task has one order
of execution. The `Task`, `Channel` and `Concurrent` packages are where
the schedule enters a program, and the compiler counts their
operations as impure.

There is no `async` keyword, no `await` keyword, no `Future(T)`. A
function that reads a file and a function that adds two numbers have
the same calling convention.


## Why Brava has no async/await

### 1. The function colour problem

Bob Nystrom's "What Color is Your Function?" (2015) describes the core
issue: in languages with async/await, every function is either
synchronous or asynchronous, and calling across the boundary requires
ceremony. An async function cannot be called from a sync context without
blocking the thread (risking deadlock in C#, or requiring `block_on` in
Rust). A sync function that needs to become async requires changing
every caller up the chain.

This creates ecosystem fragmentation. Python has synchronous `requests`
and asynchronous `aiohttp`. Rust has synchronous `std::fs` and
asynchronous `tokio::fs`. Each library must decide which colour to be,
and many end up providing both versions. The total API surface of the
ecosystem roughly doubles.

Brava has one colour. Every function is synchronous from the
programmer's point of view, and the runtime handles scheduling.

### 2. The runtime handles what the programmer shouldn't

When a Brava task blocks, the runtime runs another task. The compiler
also inserts preemption points at every function call and every loop
back-edge, so no task can monopolise a core for longer than one loop
iteration or one function body. The programmer writes straight-line
blocking code; the runtime provides the concurrency.

This means the programmer does not need to reason about which functions
might suspend, which contexts support suspension, or whether a
particular library is sync or async.

### 3. Tasks and channels make the structure visible

Where async/await uses `Task.WhenAll` or `join!` to run operations
concurrently, Brava starts tasks in a scope and joins them, as above.
For a stream of values between tasks, a channel has two ends, a
`Sender(T)` and a `Receiver(T)`, each held by one owner:

```brava
use Task
use Channel

with root: TaskScope = Task.scope()
    with lines_out: Sender(String), lines_in: Receiver(String) = channel()
        Task.detach(root, read_lines_into, lines_out)   # the end moves to the task
        first_line: String = receive(lines_in)          # blocks until a line arrives
        ...
    end with
end with
```

The Brava version is more lines than `await Task.WhenAll(...)`, but
each line does one thing and the control flow is visible. There are no
hidden state machines, no implicit suspension points, and no question
about which operations run concurrently. Choosing among several
channels (`select`), non-blocking `try_send` and `try_receive`, and
timeouts are in the `Concurrent` package, because their outcome
depends on timing.


## Common concerns

### "Isn't this less efficient than async/await?"

The difference is where the suspended state lives: on a task's own
stack, managed by the runtime, rather than in a state machine struct
generated by the compiler. Go has shown that this approach scales to
very large numbers of concurrent connections with performance
competitive with async runtimes.

### "What about CPU-bound parallelism?"

`Task.start` creates lightweight tasks for both I/O-bound and CPU-bound
work. The scheduler distributes them across cores, and because tasks
share no mutable state, a run on several cores differs from a
single-core run only in interleaving. In single-worker mode the
interleaving is the same on every run of a given program with given
input, which makes concurrent code reproducible under test.

### "What about cancellation?"

Ending a scope, or calling `Task.kill`, cancels a task: the runtime
delivers a `TaskCancelled` panic at the task's next preemption point,
and the task's `with` blocks release their resources as it unwinds.
Loops need no cancellation checks. A task that should stop on its own
terms reads a `CancelToken` from the `Concurrent` package instead,
similar to C#'s `CancellationToken` but without the async plumbing:

```brava
use Concurrent

function crunch(stop: CancelToken) is
    while not is_cancelled(stop)
        do_work()
    end while
end crunch
```

The owner calls `cancel(token)` on its copy, and the task finishes its
current piece of work before it returns.

For the full reasoning, see
[Concurrency](../rationale/10_concurrency.md) and the
[concurrency chapter](../spec/13_concurrency.md) of the specification.


## Summary

| Aspect | JavaScript | C# | Python | Rust | Go | Brava |
|--------|-----------|-----|--------|------|-----|-----|
| Async model | async/await | async/await | async/await | async/await | goroutines | tasks/channels |
| Function colour | yes | yes | yes | yes | no | no |
| Ecosystem split | callbacks vs promises vs async | sync vs async | sync vs asyncio | sync vs async | no | no |
| Runtime scheduler | event loop | thread pool | event loop | runtime (Tokio) | M:N scheduler | M:N work-stealing scheduler |
| Blocking I/O | blocks event loop | blocks thread | blocks thread | blocks thread | suspends goroutine | blocks only the task |

Each async/await language arrived at its model for good reasons —
JavaScript needed non-blocking I/O on a single thread, C# wanted
scalable server concurrency, Rust wanted zero-cost abstractions. Go
showed that a runtime-managed M:N scheduler can provide the same
scalability without function colouring. Brava follows Go's approach:
one calling convention, one colour, and the runtime handles the rest.
