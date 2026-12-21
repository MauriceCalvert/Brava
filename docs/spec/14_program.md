# 14. Program structure

*Normative specification. For design rationale, see [`rationale/11_error_handling.md`](../rationale/11_error_handling.md) and [`rationale/18_platform.md`](../rationale/18_platform.md).*

## 14.1 Entry point

<!-- R-14-MAIN-1, robust, E_MAIN -->
The entry point of a brava program is a function named
`main`. It takes no parameters and either returns nothing or
returns an `ExitCode` (the `Core` range `0..255`) that becomes the
program's exit code.

```brava
use Io

function main()
    require none
    ensure  none
is
    Io.print_line("Hello, World")
end main
```

<!-- R-14-MAIN-2, normal -->
When `main` has no return type, the exit code is `0`
(success).

<!-- R-14-MAIN-3, normal -->
To communicate a non-zero exit code to the operating system,
`main` returns an `ExitCode`:

```brava
use File
use Io

function main() return ExitCode
    require none
    ensure  none
is
    config: Result(String, FileError) = read_text("config.txt")
    case config is
        when Ok
            process(config.value)
            return 0
        when Err
            Io.print_error_line(f"config.txt: {config.error.reason}")
            return 1
    end case
end main
```

Exit codes communicate programme status to the operating
system.

<!-- R-14-MAIN-4, normal -->
An unrecovered panic terminates the program with exit code
134 by default (§15.1.1).
<!-- R-14-MAIN-5, normal -->
A panic sink may set another exit code in its result
(`SinkResult.exit_code`, R-15-TERM-2).

## 14.2 Command-line arguments

<!-- R-14-ARGS-1, normal -->
Command-line arguments are accessed through the Args package:

```brava
use Args
use File
use Io

function main()
    require none
    ensure  none
is
    for position in 1..arg_count()
        argument: OsName = arg(position)
        Io.print_line(display_replacing(argument))
    end for
end main
```

Argument positions are 1-based like every other position (R-00-INDEX-1):
`arg(1)` is the first argument after the programme name (R-17-ARGS-2).

## 14.3 Build manifest

<!-- R-14-MANIFEST-1, normal -->
Every Brava programme other than a single-file script
(R-14-MANIFEST-14) is accompanied by a build manifest: the
Brava source file `manifest.brava` in the programme's source
root (R-14-MANIFEST-13) that declares a single package-level
constant

    MANIFEST: BuildManifest = BuildManifest(...)

The compiler parses and type-checks the manifest against the
`BuildManifest` package (§17.31) before any user source
file.
<!-- R-14-MANIFEST-7, robust, E_MANIFEST_IN_SOURCE -->
User source contains no manifest content: a user compilation unit
that declares the constant `MANIFEST: BuildManifest` or says
`use BuildManifest` is rejected with `E_MANIFEST_IN_SOURCE`.

<!-- R-14-MANIFEST-2, normal -->
The `target_triple` field is the single source of truth for the
target-dependent *facts*. From it derive:

- The values of every `Platform` member (§17.27).
- The default panic floor sink template, when the manifest does not
  override it.

Provider selection is **not** derived from the triple — it is named
explicitly in the `providers` map (R-14-MANIFEST-11). A platform
package's implementation is chosen by binding a named provider, not by
the compiler guessing a gateway file from the triple.

<!-- R-14-MANIFEST-3, normal -->
The manifest cannot contradict the triple in its derived facts:
`Platform.OS = Linux` follows by construction from a Linux triple, and
tooling that derives the `Platform` constants from a different source
is a defect. Whether a named provider is appropriate for the triple is
the manifest author's responsibility — the binding is explicit, so the
compiler does not second-guess it.

<!-- R-14-MANIFEST-11, normal -->
The `providers` field is an explicit consumer→provider map (§12.14,
R-12-IMPL-5): each entry names a consumer package that holds
`is separate` slots and the provider unit that fills them, one named
provider per consumer, with no convention fallback. Binding is
**linking**: the consumer and application objects compile once,
target-agnostic, with the `is separate` slots left as unresolved
symbols; only the provider objects are platform-specific; the manifest
is consumed at link, where each slot resolves to its provider's body.
A separate slot reachable in the final build with no resolved body is
`E_SEPARATE_UNBOUND` (R-12-IMPL-6).

<!-- R-14-MANIFEST-13, robust, E_MANIFEST_NOT_FOUND -->
The manifest is located from the program's **source root**, never
from the working directory of the compile invocation. The source root
is the directory holding the program's entry-point file (the file
containing `function main`, R-12-FILE-1); its package directories are
laid out beneath it (R-12-HIER-4). The manifest is the file
`manifest.brava` directly in the source root. The same source and the
same command therefore build the same program wherever the command
runs, including from a subdirectory of the source root. The CLI flag
`--manifest <path>` remains an explicit override; a named file that
does not exist is `E_MANIFEST_NOT_FOUND`.

<!-- R-14-MANIFEST-14, robust, E_MANIFEST_NOT_FOUND -->
A source root without a manifest (and no `--manifest`) does not build:
the compiler reports `E_MANIFEST_NOT_FOUND`, naming the directory it
searched. The one exception is a **single-file script**: an entry-point
file whose source root holds no other `.brava` file and no package
directory, so that the program is that file plus the standard library.
A script without a manifest builds against an in-memory default
manifest with `panic_sink = PanicSinkChoice.Console`, an empty
`providers` map, no library `roots`, the default compile-time limits, and `target_triple`
taken from the `--target` flag if given, else the host build triple.
No file is written. A script that reaches an `is separate` slot has no
bound provider and fails to link with `E_SEPARATE_UNBOUND`
(R-12-IMPL-6), so it needs a manifest like any project.

<!-- R-14-MANIFEST-15, robust, E_GROUP_MISSING_FIELD -->
A manifest states its target: `target_triple` has no default
(§17.31), so a manifest omitting it is rejected like any group
construction missing an undefaulted member (`E_GROUP_MISSING_FIELD`).
The host triple is used only for the single-file script built against
the synthesised default (R-14-MANIFEST-14).

<!-- R-14-MANIFEST-16, normal -->
Every build records the configuration it used. The SHA-256 digest of
the manifest file's bytes is written into each artefact the build
produces (executable and object files), in a section tooling can read
without running the artefact; a script built against the synthesised
default records instead that the default was used, with the target
triple. Two artefacts built from the same source with equal recorded
digests were built under identical configuration. The digest is
metadata only: it does not change the program's behaviour.

<!-- R-14-MANIFEST-8, structural -->
Migration between deployments is a manifest change, not a
source change. The same `main` and the same registered
sinks work in every deployment; only where the unrecovered
trace ultimately lands changes.

<!-- R-14-MANIFEST-12, normal -->
The `cte_step_limit` and `cte_allocation_limit` fields raise or lower
the normative compile-time-evaluation limits (R-12-CONST-7,
R-12-CONST-10; defaults 10,000,000 steps and 2^26 allocation units).
They travel with the source: no command-line flag changes them. The
manifest's own evaluation uses the defaults.

### 14.3.1 Panic-sink selection

<!-- R-14-MANIFEST-4, normal -->
The `panic_sink` field selects the runtime-installed floor
sink (§15.8.6). User-registered sinks (§15.9) compose above
it and do not appear in the manifest.

<!-- R-14-MANIFEST-9, normal -->
The field's type is the union `PanicSinkChoice` declared
in §17.31. Each variant maps to a runtime-provided
floor-sink symbol; `User(function_name)` resolves to a
user-authored top-level function of type
`function(PanicRecord) return SinkResult impure` (§15.8.1), subject to
the additional floor invariants of §15.8.6.

```brava
MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink    = PanicSinkChoice.Console)

use Panic                     # Panic.MailSinkConfig

MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.Mail(
        config = Panic.MailSinkConfig(
            server    = "localhost",
            port      = 25,
            sender    = "build@example.com",
            recipient = "ops@example.com")))

MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.Composite(
        parts = List(
            PanicSinkChoice.EventLog,
            PanicSinkChoice.CrashDump(
                dir = "/var/log/myapp"))))

MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.User(
        function_name = "my_package.my_floor_sink"))
```

<!-- R-14-MANIFEST-10, normal -->
Compile-time evaluation applies inside the manifest as in
any other Brava expression: a conditional choice such as

```brava
MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink    = if Platform.OS = Platform.Windows
                    then PanicSinkChoice.EventLog
                    else PanicSinkChoice.Console)
```

is legal because the `Platform` constants are resolved at
compile time (§17.27).

<!-- R-14-MANIFEST-5, normal -->
The default value of `panic_sink` is
`PanicSinkChoice.Console` (the default of the
`BuildManifest` group's `panic_sink` field; see §17.31).
The in-memory default manifest synthesised when no file is
present takes this same default. Project templates for
headless services typically write
`PanicSinkChoice.Composite(parts = List(
PanicSinkChoice.EventLog,
PanicSinkChoice.CrashDump(dir = ...)))`. A custom floor
sink is any top-level sink function (§15.8.1) that
satisfies the floor invariants of §15.8.6, selected via
`PanicSinkChoice.User(function_name = "...")`.

### 14.3.2 Manifest fields

<!-- R-14-MANIFEST-17, normal -->
The `BuildManifest` group (§17.31) has exactly these fields. This
table is the one consolidated list; the rules cited own each
field's meaning.

| Field | Type | Default | Meaning | Rules |
|---|---|---|---|---|
| `target_triple` | `String` | none — mandatory | The target; source of every derived target fact (`Platform`, default floor sink). | R-14-MANIFEST-2, -3, -15 |
| `panic_sink` | `PanicSinkChoice` | `Console` | The runtime floor sink. | R-14-MANIFEST-4, -5, -9; §15.8.6 |
| `providers` | `List(ProviderBinding)` | empty | The consumer→provider map; one named provider per consumer. Only the bound provider enters the reachable set. | R-14-MANIFEST-11, R-12-IMPL-5/-6, R-14-REACH-2 |
| `roots` | `Set(String)` | empty | The library roots of the build, beside the source root and the standard library. | R-14-MANIFEST-18, R-12-DISK-9/-10 |
| `cte_step_limit` | `CteSteps` | 10,000,000 | Compile-time-evaluation step limit. | R-14-MANIFEST-12, R-12-CONST-7 |
| `cte_allocation_limit` | `CteAllocationUnits` | 2^26 | Compile-time-evaluation allocation limit. | R-14-MANIFEST-12, R-12-CONST-10 |
| `memory_discipline` | `MemoryDiscipline` | `Unrestricted` | `Static(steady_state_function)` selects the certified no-allocation profile. | R-00-PERF-5, R-14-NOALLOC-1 |
| `library_axioms` | `LibraryAxioms` | `Accepted` | `Refused` selects the no-library-axiom profile. | R-17-MATH-15, R-14-NOAXIOM-1 |
| `foreign_fault_exit_code` | `FaultExitCode` (`1..255`) | 139 | The process exit code of a `ForeignFault`. | R-14-MANIFEST-19, R-15-EXIT-3 |
| `workers` | `WorkerCount` (`0..1024`) | 0 | The scheduler pool's ceiling; 0 is one worker per processor. | R-14-MANIFEST-20, R-13-SCHED-1 |
| `kill_grace_milliseconds` | `KillGraceMilliseconds` (`1..3_600_000`) | 5000 | The grace period after a kill; a task still there at its end ends the process. | R-14-MANIFEST-21, R-13-KILL-5 |
| `kill_timeout_exit_code` | `FaultExitCode` (`1..255`) | 137 | The process exit code of a `KillTimeout`. | R-14-MANIFEST-22, R-15-EXIT-4 |
| `instruction_set` | `InstructionSet` | `Level3` | The x86-64 instruction set the image targets. | R-14-MANIFEST-23 |
| `callback_values` | `CallbackValues` (`0..1_000_000`) | 0 | The most callback values the program constructs over its run: the length of the image's table of callback entry points. | R-14-MANIFEST-24, R-16-CB-18 |
| `memory_region` | `MemoryRegion` (`0..2**40`) | 0 | `Static`: the size in bytes of the one region a hosted program asks the operating system for at start-up (required). `Unrestricted`: an optional ceiling on the arenas the program takes. 0 declares none. | R-14-MANIFEST-25, R-16-REGION-1 |

Two facts about the manifest are deliberately *not* fields. Its
location is decided by the source tree (`manifest.brava` in the
source root, R-14-MANIFEST-13), and the SHA-256 digest of its bytes
is recorded in the build *output* (R-14-MANIFEST-16), so neither can
be stated, or misstated, inside the manifest. Every field is
evaluated at compile time like any constant (R-14-MANIFEST-10); the
manifest's own evaluation uses the default limits. New fields are
added only with defaults (R-17-BUILDMANIFEST-3).

<!-- R-14-MANIFEST-18, robust, E_ROOT_NOT_FOUND -->
Each member of `roots` is a path, written with `/` separators and
relative to the program's source root, naming the directory of one
library root — typically a vendored library beside the project
(`"../vendor/acme_geometry"`). The set is unordered: listing order
and duplicates carry no meaning, and the build's roots are this
set together with the source root and the standard library's root
(R-12-DISK-9) — the standard library is the compiler's own and is
never listed. A member that is absolute, or that names no
directory, is rejected with diagnostic `E_ROOT_NOT_FOUND`. Roots
are disjoint trees: a root lying inside another root's tree is
`E_PACKAGE_AMBIGUOUS`, as its packages would have two full names.

<!-- R-14-MANIFEST-19, normal -->
`foreign_fault_exit_code` is the code with which the process exits
after a `ForeignFault` (R-15-EXIT-3), default 139 (`128 + SIGSEGV`).
It is fixed at build time: no sink result changes it
at run time, since no user code runs after the fault. Its type,
`FaultExitCode is 1..255`, excludes 0, so a fault never reports
success.

<!-- R-14-MANIFEST-21, normal -->
`kill_grace_milliseconds` is the grace period a killed task has in
which to end (R-13-KILL-5), default 5 000 ms, the length of a sink's
default budget. A task still there when it is over ends the process
with a `KillTimeout` (R-15-CAT-9). The value is fixed at build time and
holds for every task of the program; a program whose last-rites work
or gateway calls need longer states so here.

<!-- R-14-MANIFEST-22, normal -->
`kill_timeout_exit_code` is the code with which the process exits
after a `KillTimeout` (R-15-EXIT-4), default 137 (`128 + SIGKILL`). It
is fixed at build time and has the type of `foreign_fault_exit_code`,
so it is never 0.

<!-- R-14-MANIFEST-23, normal -->
`instruction_set` is the x86-64 instruction set the image's code may
use, default `Level3`: microarchitecture level 3 of the x86-64 psABI
(AVX2, FMA, BMI1, BMI2, F16C, LZCNT, MOVBE, and every level-2
instruction). `AvxFma` is SSE4.1 with AVX and FMA, for processors older
than level 3. Every unit of the image, its runtime included, is
compiled for the one set, and every set includes FMA, so a fused
multiply-add is always one instruction. The set decides which
processors run the image, never a result: floating-point operations
are never fused or reordered (R-02-FLOAT-STRICT) on any set. An image
run on a processor without its set's instructions stops at the first
one with the platform's illegal-instruction fault.

<!-- R-14-MANIFEST-24, normal -->
`callback_values` is the most callback values (§16.4) the program
constructs over its whole run, default 0, which declares none. The image
carries a table of that many callback entry points (R-16-CB-18): the
entries are fixed code, so the loader maps them read-execute and the run
never makes a page executable, and an entry is never given back, so the
number counts constructions, not callback values alive at once. A program
that constructs callback values needs a positive number here (or the
compiler's `-callback-values` option for a program without a manifest);
with none the link is refused with `E_CALLBACK_VALUES_UNDECLARED`.
Each declared entry costs 48 bytes of the image (32 of code, 16 of
data), so the number is the one the program needs; a manifest that
declares none adds nothing.

<!-- R-14-MANIFEST-25, robust, E_MEMORY_REGION_UNDECLARED -->
`memory_region` is the size in bytes of the program's memory region
(R-16-REGION-1), `0` to `2**40`, default 0, which declares none. Its meaning
follows `memory_discipline` (R-14-NOALLOC-1). For `Static(...)` it is the one
region a hosted image asks the operating system for when it starts, never
grown or released: every block the program owns (values, collections, task
stacks, the runtime's own records) is carved from it by Brava code, so the
size is the program's bound on its memory, fixed at build time and visible in
the manifest, and a build that links such a program with none declared,
whether the manifest states none or states 0, is refused with
`E_MEMORY_REGION_UNDECLARED` (R-16-REGION-2): there is no default size. For
`Unrestricted`, the default, the program declares nothing and takes arenas
from the operating system as it needs them; a `memory_region` it states is a
ceiling on the bytes the arenas hold together, and a request past it is an
`AllocationFailure` (R-16-REGION-6). The compiler's `-memory-region` option
gives the number for a program without a manifest and, for one with a
manifest, wins over it. The region of a `Static` program is resident in
physical memory from start-up, all of it (R-16-REGION-9), so it declares the
memory the program needs and holds the machine's physical memory for that
amount from the first instruction of `main`; the number is part of the build,
so changing it changes the image's cache identity.

<!-- R-14-MANIFEST-20, normal -->
`workers` is the most OS threads the task scheduler runs on
(R-13-SCHED-1), which starts them on demand. Its default, 0, selects
one worker per processor, read when the program starts; a value from
1 to 1024 caps the pool at that size. `workers = 1` is single-worker mode, in which
tasks interleave deterministically; a test that needs a
reproducible interleaving sets it.

## 14.4 Only reachable code in the executable

<!-- R-14-REACH-1, normal -->
**Exactly what is reachable.** An executable contains exactly the
functions and constants reachable from its entry point, and nothing
else. A program that calls only `Math.sin` contains `sin`, its argument
reduction, its tables and the integer helpers they use. Units stay
separately compiled (R-12-MULTIFILE-8); the build runs four steps:

1. **Unit compilation.** Each function and constant in its own section,
   with the package's reference list (R-12-MULTIFILE-13).
2. **Binder.** The binder reads every unit's reference list and follows
   references from the roots (R-14-REACH-2). It writes the
   **reachability report** and rejects an unresolved reference.
3. **Link with dead-section elimination.** The linker discards every
   section the report does not list (`--gc-sections` on ELF,
   `/OPT:REF` on COFF). Brava calls this *dead-section elimination*,
   never garbage collection: nothing runs at run time.
4. **Symbol check.** The executable's symbol table must equal the
   report exactly; a missing or extra symbol fails the build.

<!-- R-14-REACH-2, normal -->
**Roots and references.** The roots are the entry point (`main`,
§14.1) and the runtime's **fixed roots** — the start-up stub, the task
scheduler, the panic machinery and the floor sink selected by the
manifest (§14.3.1) — each listed by name in the report. Everything else
is reachable only by reference. A function value is a reference: a
top-level function whose value is taken (§11.7) in reachable code is
reachable, whether or not it is ever called — sound, because a function
value can only be formed by naming a top-level function (§11.7).
An `is separate` slot reaches only the
provider the build manifest binds (R-12-IMPL-5); other providers on the
search path are not reachable. Runtime operations the compiler emits
(allocation, reference counting, panic raising) are references of the
function that uses them.

<!-- R-14-REACH-3, normal -->
**The report is certification evidence.** The reachability report
traces every symbol of the executable to the source unit that defines
it and to a chain of references from a root. It is written next to the
executable on every build. DO-178C forbids dead code in a delivered
executable; the report, checked against the symbol table, is the
evidence that there is none. The decision is made by the binder from
Brava's own reference lists; the linker carries it out and is checked,
not trusted, and link-time optimisation is not used to decide
reachability.

## 14.5 The certified no-allocation profile

A program may declare that it allocates nothing after start-up, after
Ada's `No_Standard_Allocators_After_Elaboration`, `No_Recursion` and
Ravenscar restrictions and JPL's Power of Ten rules 1 and 3. Programs
that do not declare it allocate as usual (R-00-PERF-5).

<!-- R-14-NOALLOC-1, normal -->
**Declared per program, in the manifest.** The build manifest's
`memory_discipline` field (§17.31) is `Unrestricted` (the default) or
`Static(steady_state_function = "name")`, naming a top-level function
of the program. Freedom from allocation is a property of the reachable
call graph, which only the whole program knows, so the profile is not
declared per package or per task (the C-export call-graph check,
§16.8.2, is the precedent).

<!-- R-14-NOALLOC-2, normal -->
**Two phases.** *Start-up* is `main` outside its calls of the
steady-state function, and may allocate freely; it may call the
steady-state function more than once (once per level, per mission).
The *steady state* is every function reachable (§14.4) from the
steady-state function, plus every task body and every registered panic
sink. Values built at start-up reach the steady state only as
parameters — there are no package-level variables.

<!-- R-14-NOALLOC-3, robust, E_ALLOCATION_IN_STEADY_STATE -->
**No allocation in the steady state.** A steady-state function that
contains, or reaches, an operation that may allocate is rejected with
`E_ALLOCATION_IN_STEADY_STATE`, naming the operation and the call
chain. `AllocationFailure` therefore cannot occur after start-up. The
operations that may allocate are, exactly: creating or growing a value
of an unbounded collection (`List`, `Set`, `Map`, `PriorityQueue`) or
of `String` (including `&`, f-strings and `to_string`), creating a
bounded value this compiler holds on the heap (R-17-BOUNDED-2: one whose
storage exceeds the frame limit, so the diagnostic names the capacity and the
limit; a `BoundedPriorityQueue` that is not a frame local with in-place uses
(R-17-BOUNDED-2), and `enqueue` or `dequeue` on one; a bounded
local passed `from`, or, for a `BoundedSet` or
`BoundedMap`, written through a subscript store, a compound assignment, `&`, a
destructure, a `mutable` argument or a nested-function capture), a subscript
store into an unbounded `List` or `Map` (a Map store may add a key, and
either copies a value another holder shares before updating it), creating an
`@T` reference, materialising a pipeline (`to_list`), starting a
generator whose state is not of bounded size, and calling a function
whose interface marks it allocating. Each package's `.bravai` records,
for every public function, whether it may allocate, computed through
the call graph like purity (R-00-PURITY-5); every allocating
standard-library operation is so marked, so the check is exact. In
the steady state the compiler also rejects `Task.start`,
`Task.detach`, channel creation and `Panic.register`: tasks, channels
and sinks are created at start-up. Starting a task builds its record and
its stack (R-14-NOALLOC-9), so the task's whole reservation is drawn at the
`start` or `detach` call, which is why the call is a start-up operation;
there is no other way to create one: the word `spawn` is rejected at scan
time (R-01-REMOVED-1).

<!-- R-14-NOALLOC-4, normal -->
**Channels have capacity.** Every channel used in the steady state is
created at start-up with a capacity (R-13-SEND-5), so `send` never
grows a buffer.

<!-- R-14-NOALLOC-5, normal -->
**Bounded collections replace growth.** Steady-state code uses the
bounded collection types (§17.1.5): `BoundedList`, `BoundedSet`,
`BoundedMap`, `BoundedPriorityQueue` and `BoundedString`, whose
capacity is part of the type and whose storage is part of the value,
so no heap is used, up to the frame limit of R-17-BOUNDED-2 (a bounded
value above it and the bounded locals R-17-BOUNDED-2 lists as heap-held,
among them a `BoundedPriorityQueue` that is not a frame local with in-place
uses, are rejected, R-14-NOALLOC-3). Exceeding the capacity is a proof obligation
discharged at compile time like a range check (R-00-VERIFY-4), never a
run-time `AllocationFailure`. Rebinding a dead bounded local
(`samples = append(samples, sample)`) happens in place under the one rebinding model
(R-00-MUTABLE-18).

<!-- R-14-NOALLOC-6, normal -->
**Stack is bounded.** The steady-state call graph is acyclic
(R-11-RECUR-2), and a call through a function value other than a
function-typed parameter (whose targets are resolved at each call
site, R-00-PURITY-5) is rejected in the steady state with
`E_ALLOCATION_IN_STEADY_STATE`, since its callee and frame are
unknown. The worst-case stack of each steady-state root is computed and
held to what start-up reserves (R-14-NOALLOC-9), so `StackExhausted`
cannot occur in the steady state either.

<!-- R-14-NOALLOC-7, normal -->
**Panics use reserved storage.** Each task reserves one panic record
when it starts, as in every program (R-15-SINK-20); under this profile
delivering a panic allocates nothing either. A payload's image is part
of delivery: a steady-state `panic` whose payload type declares its own
`to_string` reaches that function, which is judged as steady-state code
(R-14-NOALLOC-3), and the derived form of a group holding a collection
is rejected with `E_ALLOCATION_IN_STEADY_STATE`. A payload whose form is
derived from scalar, `String` and group fields is written with nothing
allocated. A handler's `info` read in place (its fields, the count of its
stack or suppressed list, a `for` over its stack) allocates nothing; a
handler that may keep it beyond the handler gets a heap copy, which is
rejected in the steady state.

<!-- R-14-NOALLOC-8, normal -->
**Start-up data stays usable.** Reading start-up data and changing its
reference counts allocate nothing. Dropping its last reference in the
steady state queues the release at a fixed cost per drop (R-00-PERF-4);
when release work is tied to allocation, the queue is simply not
drained in the steady state — the profile never needs the memory
back.

<!-- R-14-NOALLOC-9, robust, E_STACK_BOUND_EXCEEDED -->
**The worst-case stack is computed and fits.** The build computes the
worst-case stack of every steady-state root (R-14-NOALLOC-2): the
steady-state function on the program thread, each task body on its
task's stack, each registered panic sink. A root's bound is the longest
call path of frames from it, every frame at the size the code generator
gives it (the bounded values it holds, spills and saved registers
included), plus the room the stack check keeps free below every frame
for a raise and its sinks (R-15-CAT-8). The bound of the steady-state
function also counts the frames start-up holds where `main` reaches the
call. A bound above the stack start-up reserves for the root (the
program thread's stack; the stack `Task.start` gives each task) is
rejected with `E_STACK_BOUND_EXCEEDED`, naming the root, the bound and
the path; a registered sink's bound, counted under the panic machinery
that calls it, is held to the room kept free itself. The bound is
judged at the link, where the whole program, the runtime included,
exists; a build that stops before the link (`compile-only`) does not
judge it. The analysis is bounded, not omniscient: a call through a
function value reaches the functions whose address is taken in the
program and whose signature matches, the deepest of them; a call into the
operating system costs no frame of the program's (it runs in the room
kept free); a group of runtime functions that call one another
(the release of nested values) counts each member once, the stack check
remaining the defined outcome (`StackExhausted`) for a deeper nesting.
This compiler reserves 1 MiB for the program thread and for each task.

<!-- R-14-NOALLOC-10, normal -->
**The region is frozen while the steady state runs.** The proof of
R-14-NOALLOC-3 says the steady state takes no memory from the program's one
region (R-16-REGION-1); the freeze is the run-time check under that proof.
While a thread runs steady-state code, a request that would take memory from
the region (a slab for the Store's pool, a block too large for the pool, a
request to the region's allocator) ends the program at once, with the exit
code of an unhandled `AllocationFailure` (134, R-15-EXIT-1) and a message on
standard error that names the freeze; no `try`, handler or sink sees it. A
thread runs steady-state code in two places: the program's own task between
the start and the return of each call `main` makes of the steady-state
function (the compiler inserts the entering and the leaving call around it),
and a task from the first instruction of its body (R-14-NOALLOC-2). Start-up,
and everything `main` does outside those calls, is not frozen. The flag is
per thread: a worker resumes a task with the task's own state. The region is
resident in physical memory from start-up (R-16-REGION-9), so a steady state
that takes no memory from it also waits for no page of it.

The freeze looks where the Store goes to the region, which is rare, and
nowhere else: a block served from a slab the Store already holds, or from a
thread's own free list, does not reach the region and is not seen. It is
defence in depth for what the proof cannot see (a call into foreign code, a
defect of the implementation), not a second proof of the same fact; the
guarantee is R-14-NOALLOC-3. The leaving call follows the return of the steady-state function, so a
panic that ends the call and is caught in `main` leaves the program's task
frozen from there on; and a program of the elastic mode (`Unrestricted`) has
no freeze.

## 14.6 The no-library-axiom profile

The proof layer trusts the accuracy of Math's transcendental functions as
named axioms (R-17-MATH-15). A program whose argument must rest on the
language's semantics alone may refuse them; programs that do not refuse
them accept them.

<!-- R-14-NOAXIOM-1, normal -->
**Declared per program, in the manifest.** The build manifest's
`library_axioms` field (§17.31) is `Accepted` (the default) or `Refused`.
Whether a proof rests on a library axiom is a property of the call graph
the program reaches, which only the whole program knows, so the profile
is declared per program, as the certified no-allocation profile is
(R-14-NOALLOC-1).

<!-- R-14-NOAXIOM-2, robust, E_LIBRARY_AXIOM -->
**No proof rests on a library axiom.** Under `Refused`, a function of the
program that contains, or reaches through any chain of calls (into any
package, the standard library included, and through generic instances),
an operation whose proof rests on a library axiom is rejected with
`E_LIBRARY_AXIOM`, naming the operation and the call chain. The
operations are, exactly: a power `x ** y` whose base and exponent are of
`digits` types, or of placeholders an instance may bind to one (contract
`Approximate` or `Numeric`), the exponent other than the literal `0.0` (its bound is
proven only from the margin of R-17-MATH-11, which rests on the axioms of
`ln` and `**`). `Math.power` with a real exponent is such a power, so a
call of it is rejected; `Math.ln` and the other functions of R-17-MATH-15
are not: a proof that uses only their `require`s and `ensure`s does not
rest on their accuracy. A package publishes whether each function reaches
such an operation, so a consumer reads it without the body
(R-12-MULTIFILE-9).
