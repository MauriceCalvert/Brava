# 16. Gateways

*Normative specification. For design rationale, see [`rationale/12_gateways.md`](../rationale/12_gateways.md).*

<!-- R-16-DEF-1, normal -->
A gateway is the only place where the outside world enters
the language. It can declare external functions and write
brava code that uses low-level I/O.

<!-- R-16-TRUST-1, structural -->
**The trust premise.** Brava's guarantees — purity, value semantics,
the range and ownership rules, and the formal core's theorems
(rationale 27, Featherweight Brava) — hold
relative to one premise about gateways, stated once here. Gateway code
and the host interfaces it calls must

1. return values that satisfy their declared types (ranges, string
   validity, union tags);
2. never read or write Brava memory except through their parameters
   and results;
3. hand out each resource as exactly one handle.

The language helps gateway authors meet the premise — `Hardware` types
and raw memory cannot leave a gateway, and the C-export discipline
(§16.8) is checked — but it cannot prove it. A gateway is where proof
stops and review begins. Raw memory access (`Hardware.Pointer`
arithmetic, raw loads) exists only inside gateways, under this
premise.
A fault during a direct call means the premise has failed and is fatal
(`ForeignFault`, §16.7, R-15-CAT-7). A foreign application's messages
arrive as hostile input. Its process is outside this trust premise
(R-16-TRAP-7).

## 16.1 External functions

<!-- R-16-EXT-1, robust, E_V21_GATEWAY -->
`is external` is only permitted inside a gateway, in every unit: the
standard library's packages have no exemption (R-00-TIER-3). A Core-tier
unit reaches the runtime only through compiler-provided operations
(R-00-TIER-4).

```brava
gateway Port is
    # Byte is the Core range 0..255 (section 2.6) — reused here.
    type ByteSequence is List(Byte)
    type PortId is 0..65535
    type ReadLength is 0..65535

    function port_read(port: PortId, length: ReadLength) return ByteSequence
        require none
        ensure  none
    is external
    function port_write(port: PortId, data: ByteSequence)
        require none
        ensure  none
    is external
end Port
```

<!-- R-16-HWTYPE-1, normal -->
**`Hardware` types stay in gateways.** `Hardware.Int8`…`Int64`,
`Uint8`…`Uint64`, `Float32`, `Float64`, `Pointer` and `Raw` (§16.11) may appear only
inside gateways (`use Hardware` is gateway-only, R-12-PRELUDE-5).
`Hardware` is not in the implicit prelude. Their arithmetic is
modular (R-17-HW-3), and confining them keeps wrapping arithmetic out
of ordinary code. A circle that the program declares wraps in ordinary
code by R-02-MOD-3, because the scale states that the wrap is the meaning;
accidental overflow does not.

<!-- R-16-DEF-2, normal -->
**A gateway is one zone.** A gateway body lists its members — `use`
clauses, types, constants, functions, `callback` and `layout`
declarations — with no zone keyword, and every member is visible to
the units that `use` the gateway. The visibility zones of §12.2 are a
package's; a gateway confines its `Hardware` code by the call-site
rule below.

<!-- R-16-HWTYPE-2, robust, E_HARDWARE_IN_SIGNATURE -->
**Brava-facing signatures use Brava types.** Code outside a gateway
calls only the gateway functions whose parameters and results are
`Byte`, named ranges and other Brava types. A call from outside the
gateway to a function whose parameter or result is or contains a
`Hardware` type is rejected with `E_HARDWARE_IN_SIGNATURE`. Inside the
gateway, `Hardware` types may appear in any signature: the gateway's
helper functions (called by its own bodies), its `is external` /
`is intrinsic` bindings and `callback` declarations, and its
`is exported` functions (called from C, §16.8).

<!-- R-16-HWTYPE-3, normal -->
**Total boundary conversion.** `Hardware.Uint8` ↔ `Byte` conversion
is total (the same value set) and compiles to nothing. Other
`Hardware` ↔ range conversions follow the exact-conversion rules of
§2.10 (`T(x)` where proven to fit, `T'try(x)` otherwise, `round` for
any loss of precision).

<!-- R-16-EXT-2, normal -->
**An external's `ensure` is an assumption.** The `ensure` clauses of an
`is external` function are checked on return from the foreign code;
a violation is a `ForeignFault` (R-11-ENSURE-6), since the foreign
code broke its documented promise and the trust premise has failed.

<!-- R-16-EXT-3, robust, E_EXTERNAL_NOT_TOTAL -->
**External types are total.** Every parameter and return type of an
`is external` binding to foreign code (§16.3) is a type in which every
bit pattern of its representation is a legal value: a `Hardware`
integer or float type, `Hardware.Pointer`, `Byte` (= `Hardware.Uint8`,
R-16-HWTYPE-3), or a group whose members are all such types. The
boundary itself then needs no check and can never fail. A narrower
range type, an enumeration, a `Boolean` or a union in such a signature
is rejected with `E_EXTERNAL_NOT_TOTAL`: a C truth value is an integer
(a Win32 `BOOL` is `Hardware.Int32`, any nonzero value true), which the
gateway compares with 0. Foreign data reaches Brava types through
the gateway's own code: `T(x)` where the compiler proves `x` fits, and
otherwise the total narrowing `T'try(x)` (R-02-ATTR-12), whose `NONE`
the gateway handles — out-of-range foreign data is an ordinary absent
value, never a panic. In particular a foreign float arrives as raw
bits: a `Hardware.Float32` / `Float64` may be NaN or ±∞, and narrows
to a `digits` type only through `T'try(x)`, which yields `NONE` for
NaN, ±∞ and values outside `T`. The short-form, runtime-provided
externals (§16.3.3) are implemented by the Brava runtime and keep
their declared Brava types (R-16-TRUST-1).

<!-- R-16-EXT-4, robust, E_FOREIGN_MEMORY_API -->
**A foreign binding names no memory API.** In Brava code the program's
arenas (R-16-REGION-1) are the only way memory comes from the platform, so that the memory budget (`BRAVA_MEMORY_BUDGET`) and the
reclaim rules cover every byte the program owns. An `is external` binding whose symbol is a platform memory API is
rejected with `E_FOREIGN_MEMORY_API`: the heap, virtual-memory and
file-mapping calls of Windows (`HeapAlloc`, `VirtualAlloc`,
`MapViewOfFile`, the Nt and Rtl forms, `CoTaskMemAlloc`, `GlobalAlloc`,
`LocalAlloc`, address-windowing and enclave calls), the C library's
allocators and mappers (`malloc`, `mmap`, `brk`, `shmat`, `memfd_create`,
`userfaultfd` and the rest of the list in `check/foreign_memory.go`), and
the calls that find a symbol by name at run time (`GetProcAddress`,
`LoadLibrary`, `dlopen`, `dlsym`, `syscall`), which could fetch any of them.
The comparison is on the symbol, not on the library or on the name the
binding gets in Brava, and it ignores case, a leading underscore, a stdcall
`@N` suffix and an `A` or `W` suffix. Memory that foreign code allocates
for itself is foreign memory (§16.3): it is not counted by the budget and
Brava code receives only addresses into it. A permitted host interface
that returns such an address is subject to R-16-TRUST-1.

A foreign function that allocates only as a by-product (`fopen`'s stream,
`CreateWindow`'s window, a socket) is no source of memory: Brava receives an
opaque handle, not a block it can use as storage, and the rule has nothing
to refuse. What the rule targets is a binding whose purpose is to hand the
caller memory.

The guarantee is therefore this: no Brava program, library or runtime
change takes platform memory outside the arenas by accident. The build
refuses every direct way (R-16-EXT-4, and the checks of the runtime's memory
door). Taking memory outside the Store
requires a permitted host binding that hands out foreign memory. Such
memory is outside the Store budget.

<!-- R-16-EXT-5, robust, E_IMAGE_IMPORT -->
**A Windows image calls only the operating-system operations its Brava code
declares.** The import table of the finished image lists concrete
operating-system operations (open a file, make a thread, read a clock) and
nothing else: each import is an `is external` binding that a linked module
declares, on the closed host-interface list of R-16-CIF-1, or the
platform's unwinding entry `__C_specific_handler`. The memory imports
are `VirtualAlloc` and `VirtualFree`, which the runtime's allocator calls to
take an arena and give it back (R-16-REGION-1), and `VirtualLock` and
`SetProcessWorkingSetSize`, which the runtime's region code calls to make the
fixed mode's region resident (R-16-REGION-9); every other memory API is
refused. The build reads the
table of every image it links, and refuses with `E_IMAGE_IMPORT` an image
that holds any other name: a C library or C-runtime routine (`memcpy`,
`memset`, `strlen`, `malloc`, `__chkstk`, and the operating system's own
copies of them such as `RtlMoveMemory`), or a name no linked module
declares. The linker searches no default library. The code an image
delivers is therefore the code the compiler produced from Brava source:
the compiler emits the routines its code generator needs (the stack probe
`brava_stack_probe`, which every function names in place of `__chkstk`),
and the runtime's byte copy is Brava code. A Linux image is static, calls
the kernel through system calls (R-16-INTR-16) and imports nothing.

## 16.2 Higher-level gateways

<!-- R-16-WRAP-1, normal -->
Gateways build typed interfaces from raw bytes:

```brava
gateway Io is
    use Port

    STDOUT: PortId = 1
    STDIN: PortId = 0

    function print(s: String)
        require none
        ensure  none
    is
        data: ByteSequence = Utf8.encode(s)
        port_write(STDOUT, data)
    end print

    function read_line() return String
        require none
        ensure  none
    is
        ...
    end read_line
end Io
```

## 16.3 C interop and foreign function binding

<!-- R-16-CIF-1, normal -->
Direct foreign calls from a gateway are permitted only for host
operating system interfaces specified for the target by the Brava
implementation. The implementation identifies permitted entry points
and, for a shared-library binding, their operating system providers.
It must reject other foreign bindings and ensure that an application
cannot substitute a provider for a permitted entry point. A manifest
may select a Brava gateway implementation, but it cannot add foreign
entry points or providers.

Host services include file, process, time, network, and IPC operations.
Target implementations may use system calls or specified operating
system libraries. A C ABI is also used for calls between Brava code and
its own runtime. The ABI by itself grants no permission to bind foreign
code. Application-supplied native libraries, plugins, and shims must
run in separate processes under R-00-NOC-1.

### 16.3.1 Binding syntax

<!-- R-16-CIF-2, normal -->
The full form of `is external` names a permitted operating system
library and entry point:

```brava
function get_tick_count() return Hardware.Uint32
    require none
    ensure  none
    is external "kernel32.dll" "GetTickCount"
```

The first string is the shared library (resolved by the OS
loader). The second string is the C function symbol.
<!-- R-16-CIF-9, structural -->
The compiler generates a call to that symbol with the platform's
default calling convention (stdcall on Win32, cdecl on Win64
and Linux).

<!-- R-16-CIF-3, normal -->
The short form, `is external` with no arguments, binds to
the brava runtime library. The compiler resolves these to
mangled runtime symbols.

<!-- R-16-CIF-10, robust, E_EXTERNAL_UNPROVIDED -->
Outside the standard library, a short-form `is external`
function names a function of the Brava runtime: it binds the
runtime symbol `brava_rt_<name>` (a name already spelled
`brava_rt_…` is that symbol). A short form whose symbol the
runtime does not define is a compile error at its declaration.
An operation the runtime does not provide may use a permitted full-form
binding (R-16-CIF-1). A package can also expose an `is separate` slot
with a Brava provider selected in the build manifest (§12.14). This
lets a program select an IPC gateway in production and a mock provider
in tests.

### 16.3.2 Type marshalling

<!-- R-16-CIF-4, normal -->
Brava groups with fixed-width fields (from the Hardware
package) map directly to C structs. The fields must match
the C layout exactly — same types, same order, same widths.
The compiler lays out the group in memory to match the C ABI
(including alignment and padding).
Only a group whose fields are all `Hardware` types has a layout fixed
by the C ABI. The layout of every other group, class, union and
optional is the compiler's (R-00-PERF-1, R-00-REPR-2), and no program
can observe it.

```brava
gateway SystemClock is

    use Hardware

    group SystemTime is
        year: Uint16
        month: Uint16
        day_of_week: Uint16
        day: Uint16
        hour: Uint16
        minute: Uint16
        second: Uint16
        millisecond: Uint16
    end SystemTime

    function get_system_time(output: Hardware.Pointer)
        require none
        ensure  none
        is external "kernel32.dll" "GetSystemTime"

end SystemClock
```

<!-- R-16-STR-1, normal -->
**Strings enter by decoding.** A gateway makes a `String` from foreign
bytes only by decoding them. A source that promises UTF-8 yields a
`String` or a `Utf8.DecodeError` (`Utf8.decode`, §17.30); strict
decoding is the default, and lossy decoding is explicit and named,
`Utf8.decode_replacing`. No invalid-string value exists anywhere,
gateways included (R-03-STRING-2). This is clause 1 of the trust
premise (R-16-TRUST-1) made checkable for strings.

<!-- R-16-OSNAME-1, normal -->
**Operating-system names are not text.** A source that promises
something other than UTF-8 gets its own domain type. A name as the
operating system holds it — a file-name component, an
environment-variable name — is an `OsName` (§17.11.1): equality only;
`to_string(n)` returns `@String`, `NONE` when `n` does not decode;
`from_string(s)` returns `@OsName`, `NONE` when the platform cannot
hold `s` (`"a/b"` as a Unix file-name component); display is lossy and
named, `display_replacing(n)`. A name that does not decode passes
through the core unchanged.

### 16.3.3 Short form and full form coexistence

<!-- R-16-CIF-5, normal -->
Both the short form (runtime-provided) and full form
(platform-specific) may coexist within a single gateway.

### 16.3.4 Supported C types

<!-- R-16-CIF-6, normal -->
Gateway groups may use the following Hardware types for C
interop:

| brava type | C type | Width |
|----------|--------|-------|
| Int8 | int8_t / char | 1 byte |
| Int16 | int16_t / short | 2 bytes |
| Int32 | int32_t / int | 4 bytes |
| Int64 | int64_t / long long | 8 bytes |
| Uint8 | uint8_t / unsigned char | 1 byte |
| Uint16 | uint16_t / WORD | 2 bytes |
| Uint32 | uint32_t / DWORD | 4 bytes |
| Uint64 | uint64_t | 8 bytes |
| Float32 | float | 4 bytes |
| Float64 | double | 8 bytes |
| Pointer | void* / uintptr_t | platform |

<!-- R-16-CIF-7, robust, E_TYPE -->
Brava String, List, Set, and Map cannot appear in C-interop
signatures — they are runtime-managed types with no C
equivalent. Use `Pointer` and a Hardware integer type for raw
buffers, and convert to brava types in the wrapping package.

<!-- R-16-CIF-8, robust, E_TYPE -->
`Integral` may not appear in gateway `is external` or `callback`
signatures: it has no fixed representation that C code could
interpret. Use Hardware integer types (`Uint64`, `Int64`) at the
gateway boundary, and bind them to named range types (or pass them
to `Integral` parameters) in the wrapping package.

## 16.4 Callbacks

<!-- R-16-CB-1, normal -->
The `callback` declaration in a gateway declares a function
signature that a permitted host interface can invoke. The compiler
generates the bridging mechanism. On the brava side, the
callback appears as a typed channel.

### 16.4.1 Push callbacks (C delivers data to brava)

<!-- R-16-CB-2, normal -->
A callback with no return type delivers data from C to
brava. The C library calls the trampoline with data; the
brava side receives it from a channel.

```brava
gateway Audio is
    use Hardware

    callback on_input(data: List(Byte),
                      frame_count: Uint32)

    function open_input(device: Uint32,
                        sample_rate: Uint32,
                        buffer_size: Uint32,
                        cb: on_input) return Handle
        require none
        ensure  none
        is external
end Audio
```

On the brava side, a callback value is created and passed to
the external function. The callback behaves as the receive end
of a channel, a `Receiver`, from which brava receives. A receive delivers every parameter
of the call: a callback with several parameters is received
by destructuring, one target per parameter in declaration
order (a single binding, `try_receive`, a select branch or a
different number of targets is `E_TYPE`):

```brava
function pump_input(input: on_input) require none ensure none is
    while TRUE
        data: List(Byte), frame_count: Uint32 = receive(input)
        process(data, frame_count)
    end while
end pump_input

input: on_input = on_input(capacity = 4)
handle: Handle = open_input(device, rate, size, input)
Task.detach(scope, pump_input, input)
```

### 16.4.2 Pull callbacks (brava supplies data to C)

<!-- R-16-CB-3, normal -->
A callback with a return type and no parameters supplies data
from brava to C. Brava writes data ahead of time; the C library
reads it when the callback fires. A pull callback's declaration
has an empty parameter list, `callback name() return T`: each
firing takes the next value brava sent, so the C side asks for
nothing beyond "the next value" (a request that carries
arguments is a request-response callback, §16.4.3).

<!-- R-16-CB-17, normal -->
`send` and `try_send` apply to pull callbacks, the one kind
brava supplies data to: their value has the callback's declared
return type. `send` or `try_send` on a push callback (§16.4.1)
or a request-response callback (§16.4.3) is `E_TYPE`; brava
receives from those, and answers a request-response callback
with `respond`.

```brava
gateway Audio is
    use Hardware

    callback on_output() return List(Byte)

    function open_output(device: Uint32,
                         sample_rate: Uint32,
                         buffer_size: Uint32,
                         cb: on_output) return Handle
        require none
        ensure  none
        is external
end Audio
```

```brava
function pump_output(output: on_output, size: Uint32)
    require none ensure none
is
    while TRUE
        buffer: List(Byte) = generate_audio(size)
        send(output, buffer)
    end while
end pump_output

output: on_output = on_output(capacity = 2)
handle: Handle = open_output(device, rate, size, output)
Task.detach(scope, pump_output, output, size)
```

<!-- R-16-CB-4, normal -->
The capacity parameter controls how far ahead brava works.
If the brava task cannot keep up, the bridge delivers
silence (zeros) to the C library.

### 16.4.3 Request-response callbacks

<!-- R-16-CB-5, normal -->
A callback with both input parameters and a return type
supports synchronous request-response. The
compiler-generated bridge blocks the C thread until the
brava task responds:

```brava
gateway Physics is
    callback on_collision(body_a: Uint32,
                          body_b: Uint32,
                          velocity: Float64) return Boolean

    function start_simulation(cb: on_collision) return Handle
        require none
        ensure  none
        is external
end Physics
```

```brava
function handle_collisions(collisions: on_collision)
    require none ensure none
is
    while TRUE
        body_a: Uint32, body_b: Uint32, velocity: Float64 = receive(collisions)
        should_resolve: Boolean = compute_response(body_a, body_b, velocity)
        respond(collisions, should_resolve)
    end while
end handle_collisions

collisions: on_collision = on_collision()
handle: Handle = start_simulation(collisions)
Task.detach(scope, handle_collisions, collisions)
```

Request-response callbacks block the C thread until the
brava task responds.

#### 16.4.3.1 The `respond` built-in

<!-- R-16-CB-6, normal -->
`respond` is the reply half of the request-response
protocol. Its signature is:

```
respond(cb: T, value: return_type(T))
```

where `T` is any request-response callback type (one that
has both input parameters and a declared return type). The
compiler infers the value type from the callback's declared
return type. `respond` on any other callback, or with a value
of another type, is `E_TYPE`.

<!-- R-16-CB-7, normal -->
**Semantics.** After a `receive(cb)` retrieves a request
from a request-response callback, the C thread that issued
the request is blocked, waiting for a reply.
`respond(cb, value)` delivers `value` back to that blocked C
thread and unblocks it. The C library receives `value` as
the return value of its callback invocation.

<!-- R-16-CB-8, normal -->
**Pairing rule.** Every `receive` on a request-response
callback must be followed by exactly one `respond` before
the next `receive`. Calling `respond` more than once per
request, or calling `receive` again before `respond`, is a
logic error. The compiler does not check it: it is a
programming discipline requirement, and a check or a defined
run-time outcome is finding #3124.

<!-- R-16-CB-9, normal -->
**Purity.** `respond` is impure — it crosses the gateway
boundary. The purity checker classifies any function
containing `respond` as impure, regardless of its other
operations.

### 16.4.4 Callback safety

<!-- R-16-CB-10, normal -->
Callbacks are impure by definition — they cross the gateway
boundary. The compiler tracks this through the call graph
like any other gateway function.

<!-- R-16-CB-11, robust, E_TYPE -->
A callback value cannot be shared between tasks. It is
created, passed to one external function, and used by one
brava task. The compiler enforces single-ownership.

<!-- R-16-CB-12, normal -->
The capacity parameter on callback construction determines
the buffer depth. A capacity of 0, the default, means
unbuffered (the bridge blocks until the other side is
ready). Positive values allow the two sides to run
asynchronously within the buffer window. Each construction
is its own buffer and its own C function pointer, so any
number of values of one callback type are live at once.

### 16.4.5 Compiler responsibility

<!-- R-16-CB-13, normal -->
The `callback` declaration provides the signature. The
compiler generates everything needed to bridge between the C
calling convention and brava's channel model. This includes:

- A C-callable trampoline function matching the declared signature.
- A lock-free ring buffer or equivalent mechanism for data transfer.
- Marshalling between C types and brava types at the boundary.
- Silence/default values for pull callbacks when the buffer is empty.

The programmer never writes C code for callbacks. The
trampoline is a compiler artifact, not a source file.

<!-- R-16-CB-16, normal -->
The C library may call the trampoline from any thread: the
bridge's buffer is safe for concurrent use, and a Brava task
waiting on the callback wakes when a foreign thread delivers.
A foreign thread that must wait (a full buffer under `block`,
an unbuffered hand-off, a request awaiting `respond`) blocks
that thread only. When the library calls back on the
program's own thread, from inside an `is external` call, the
bridge waits by running other Brava tasks, so the task that
receives or responds can run; a kill aimed at the waiting
task takes effect once the external call returns (no panic
crosses foreign frames, R-16-TRAP-6). If no task can ever
take the value or respond, the wait ends: the value is
dropped, the request answered with the result type's zero.

### 16.4.6 Callback overflow policy

<!-- R-16-CB-14, normal -->
The `overflow` clause on a callback declaration specifies
the policy when the buffer is full:

```brava
callback on_audio(buffer: ByteSequence) overflow drop
callback on_midi(event: MidiEvent) overflow overwrite
callback on_sensor(reading: Voltage)                # default: block
```

- **`block`** (default) — the trampoline blocks until space is
  available. Safe for non-real-time callbacks.
- **`drop`** — the newest frame is discarded. The trampoline returns
  immediately. No data reaches the Brava consumer. Suitable for
  audio output where dropped frames are preferable to glitches.
- **`overwrite`** — the oldest unread frame is overwritten. The
  trampoline returns immediately. Suitable for sensor readings
  where only the latest value matters.

The policy applies to each kind of callback: for a pull
callback it governs Brava's `send` when the buffer is full,
and a request that `drop` or `overwrite` discards is answered
at once with the result type's zero.

<!-- R-16-CB-15, normal -->
The overflow policy is a compile-time property of the
callback. The generated trampoline implements the chosen
policy in the ring buffer logic. No runtime dispatch.

### 16.4.7 The callback entry points

<!-- R-16-CB-18, robust, E_CALLBACK_VALUES_UNDECLARED -->
**A callback value is an entry of a table of code the image carries, and
the build declares how long the table is.** The C function pointer a
library receives for a callback value is the address of one fixed-size
entry of that table. The entry's code never changes: it loads the value's
record and the declaration's trampoline from two arrays in writable data,
one slot per entry, and jumps to the trampoline (which takes the record as
its context); constructing a callback value takes the next unused entry and
fills in its two slots. Every page of code is therefore mapped by the
loader, read and execute only, when the program starts, and the program
asks the operating system for no executable memory (R-16-EXT-5). Entries
are not given back, so the table holds the most callback values the
program constructs over its whole run: the build states that number in the
manifest's `callback_values` (R-14-MANIFEST-24), or with the compiler's
`-callback-values` option for a program without a manifest, which wins over
the manifest. A program that constructs a callback value and whose build
declares none is refused at the link with
`E_CALLBACK_VALUES_UNDECLARED`. A table costs 48 bytes of the image for
each declared entry (32 of code, 16 of data), so a build declares the
number its program needs; a build that declares none carries no table.
A construction past the declared number panics with the resource panic `AllocationFailure`
(R-15-CAT-6) at the construction, never silently; the memory budget
(R-00-VERIFY-8) is not charged for the table, which is part of the image.

### 16.4.8 The program's memory

<!-- R-16-REGION-1, normal -->
**A hosted program's memory mode follows its `memory_discipline`.** The
manifest's `memory_discipline` (R-14-NOALLOC-1) selects how the program
holds memory:

| `memory_discipline` | Mode | Declaration | Memory behaviour |
|---|---|---|---|
| `Unrestricted` (the default) | elastic | none required | The runtime's allocator takes arenas from the operating system when no arena has room and gives idle ones back. A refusal is `AllocationFailure` (R-15-CAT-6). |
| `Static(...)` | fixed | `memory_region` (R-16-REGION-2) | One region, requested at start-up, resident in physical memory from then on (R-16-REGION-9), never grown or released. |

The allocator is Brava code in the runtime's region package; it carves every
block the program holds from the arenas: values and collections (the Store),
the records and stacks of tasks and threads, timer and event records, the
alternate stack of the fault handler. The only memory calls the image makes
are an arena's take and give-back: `VirtualAlloc` with commit and reserve and
`VirtualFree` with release on Windows, an anonymous private `mmap` and
`munmap` on Linux, and, for the fixed region alone, the calls that make it
resident (R-16-REGION-9; R-16-EXT-5; every other memory API stays refused,
and user code may bind none, R-16-EXT-4). The arenas' pages are zero when the
program receives them, the allocator hands out blocks aligned to 16 bytes,
and it is safe to call from every thread the program runs: its state sits
under one lock. The program never learns where its memory comes from: a
program is the same program in either mode, as long as the memory it asks
for exists.

An elastic program sizes its arenas by one policy. The first arena is 1 MiB.
A new arena is the larger of the request (rounded to a page, plus the arena's
header) and the smaller of the memory held and 256 MiB. A request of 1 MiB or
more gets an arena of its own, which goes back to the operating system the
moment the block is freed. An idle arena goes back when the free slack, the
memory held less the memory in use, is more than twice the larger of 16 MiB
and an eighth of the memory held; the newest arena never does, so a bursty
load does not take and give back memory in turn. Arenas are committed as
taken (on Windows the commit charge of an arena is its whole size), so the
program holds nothing that was not asked for within the growth policy.

<!-- R-16-REGION-2, robust, E_MEMORY_REGION_UNDECLARED -->
**A `Static` program declares its region.** A build that links a hosted
program whose manifest says `memory_discipline = Static(...)` and declares
no region (the manifest states no `memory_region` or 0, and the compiler's
`-memory-region` option is absent) is refused with
`E_MEMORY_REGION_UNDECLARED`. The fixed region is the program's bound on its
memory, a decision of its author that the manifest shows, and a program that
promises to allocate nothing after start-up has a size to promise it in, so
neither the compiler nor the runtime picks one. An `Unrestricted` program
declares nothing: its `memory_region`, when it states one, is a ceiling
(R-16-REGION-6). A program not linked, a build that only checks, and a
program that is not hosted need no region.

<!-- R-16-REGION-3, runtime, AllocationFailure -->
**Memory the operating system refuses at start-up ends the program.** When
the operating system cannot give the fixed region, or the first arena of an
elastic program, the program writes one line to standard error that names
the size and ends with exit code 134, the code of an unhandled
`AllocationFailure` (R-15-EXIT-1), before `main` runs. No program code has
run that could handle the failure, so there is no panic to raise. A Linux
program maps its memory without reserving swap (`MAP_NORESERVE`) and the
kernel's overcommit policy decides, so an elastic request that Windows
refuses may succeed there and fail at the first touch of a page the machine
cannot back, as it does for any Linux program; the fixed region is backed
before `main` runs, because making it resident (R-16-REGION-9) touches every
page of it, and a machine that cannot back it ends the program there.

<!-- R-16-REGION-4, runtime, AllocationFailure -->
**A request the program's memory cannot satisfy is an `AllocationFailure`.**
A program that asks for memory when the operating system refuses another
arena, the ceiling (R-16-REGION-6) leaves no room for one, or, in the fixed
mode, the region has no free block that fits, whatever the fragmentation,
gets the resource panic `AllocationFailure` (R-15-CAT-6) at the acquisition,
which a `try` handles like any other. A capacity is an input with a defined
result (R-00-VERIFY-8). The failed request changes nothing: the arenas are
intact and the program's later requests are served from what remains and from
arenas the operating system gives later.

<!-- R-16-REGION-5, normal -->
**A block given back is free for the next request, and idle memory goes
back.** Free blocks that are neighbours join into one block, and a free block
that ends at the end of the used part of its arena returns to the unused
part, so a program that frees what it allocates runs in memory as large as
its greatest live set plus the fragmentation of its allocation pattern, not
as large as the sum of everything it ever allocated. A request is served from
a free block that fits; a block the program asked to be zeroed reads as zero
whether it is fresh or reused. An elastic program returns the arenas
R-16-REGION-1 names to the operating system, so a program that allocates a
large block and frees it holds none of it afterwards; the fixed region is
never returned. An elastic program with no memory budget may keep a bounded
number of recently freed blocks aside for its next requests, in a cache per
thread for blocks of 1 KiB to 256 KiB and in one list of sixteen task stacks;
a thread that goes idle gives its blocks back, and the last worker to go
idle gives the stacks back, so an idle program holds none of them.

<!-- R-16-REGION-6, normal -->
**The ceiling and the memory budget bound the arenas, and the smaller
applies.** An elastic program's `memory_region` (R-14-MANIFEST-25), when it
states one, is a ceiling: the arenas never hold more bytes together, and a
request past it is an `AllocationFailure`. `BRAVA_MEMORY_BUDGET`
(R-00-VERIFY-8) bounds the memory a run may use. A budget larger than the
ceiling is the ceiling: the environment of a run lowers the bound the build
declared and never exceeds it. For a `Static` program the ceiling is the
region's size.

<!-- R-16-REGION-7, normal -->
**The memory serves every thread.** The scheduler's worker threads, a
foreign thread that enters a callback, and the main thread request and
return blocks concurrently from the same arenas; a block returned by one
thread is available to a request of another, and an arena is taken and given
back under the allocator's lock.

<!-- R-16-REGION-8, normal -->
**An elastic Linux program has a default ceiling, the control group's
limit.** A Linux program whose build declares no ceiling reads, at start-up,
`/sys/fs/cgroup/memory.max` (cgroup v2) or, when that file is absent,
`/sys/fs/cgroup/memory/memory.limit_in_bytes` (cgroup v1), and uses the
number in it, when it is below 2**50, as its ceiling, so the program raises
`AllocationFailure` before the kernel's out-of-memory killer ends it. A file
that is absent, holds `max` or holds a larger number gives no ceiling. A
Windows program has no default ceiling: the commit charge the operating
system allows is its limit.

<!-- R-16-REGION-9, runtime, AllocationFailure -->
**A fixed region is resident in physical memory from start-up, and a system
that cannot make it so ends the program at start-up.** A program of the
fixed mode (R-16-REGION-1) pays for every page of its region before `main`
runs, in three steps in this order: the region is committed by the request
(R-16-REGION-3); the pages are locked into physical memory, which makes each
resident (`VirtualLock` on Windows, after `SetProcessWorkingSetSize` has
raised the working-set quota to the region's size plus 16 MiB of room for
the image and the threads; `mlock` on Linux, after `prlimit64` has raised
the soft `RLIMIT_MEMLOCK` to the region's size when the hard limit allows
it); and the program's start-up code writes a zero word on every 4096-byte
page, which changes no value of the fresh zero pages. The steady state of
a fixed program therefore takes no page fault on the region, and no memory
pressure of the machine takes a page from it or fails to give one. If the
system refuses the quota, the lock or the backing of any page (a hard
limit lower than the region and no privilege to exceed it, a machine or
control group with less memory than the region, a policy that forbids
locking), the program writes one line to standard error that names the size
and this rule, and ends with exit code 134 (R-15-EXIT-1), before `main`
runs: no degraded mode exists, no manifest key selects one, and a build
cannot make the check optional. The remedy is the operator's, outside the
program: a larger lock limit (`ulimit -l`, `LimitMEMLOCK=`, the
`CAP_IPC_LOCK` capability, the Windows privilege "Increase a process working
set") or a smaller `memory_region`. The cost is start-up time proportional
to the region's size, for the kernel to back, zero and lock each page; a
program declares the size it needs (R-14-MANIFEST-25). An elastic program
(`Unrestricted`) locks and touches nothing: its arenas are committed as
taken (R-16-REGION-1) and the system may page them out like any other
memory.

The four residency calls (`VirtualLock`, `SetProcessWorkingSetSize`, `mlock`
and the `prlimit64` that raises its limit) are the runtime's alone and
belong to the one function that makes the region resident, `region_os_resident`
in the runtime's region package. They are memory-residency calls: they decide
which of the program's own pages the system keeps in physical memory and
what quota bounds that, which is the same concern as taking the arena itself,
and they take no memory from the system. For that reason the closed list of
platform memory APIs (R-16-EXT-4) includes the lock and working-set calls, a
program's foreign binding to one is refused with `E_FOREIGN_MEMORY_API`, and
the import check (R-16-EXT-5) admits `VirtualLock` and
`SetProcessWorkingSetSize` into an image next to `VirtualAlloc` and
`VirtualFree` and no other memory API. `mlock` is a system call a Linux
image makes from the region's own platform file alone, like `mmap`.

## 16.5 Purity tracking

<!-- R-16-PURITY-1, normal -->
Purity is computed from the call graph (§0.2). A gateway function is an
impure leaf, whether it brings information in or only sends it out, and
so is an `is separate` function (§11.1.3, R-00-PURITY-3); R-00-PURITY-1
lists every leaf. Every caller that transitively reaches one is impure.

## 16.6 Gateway discipline

<!-- R-16-DISC-1, robust, E_V21_GATEWAY -->
Gateways are the only construct where `is external` and
`callback` are permitted, in the standard library as in a program
(R-00-TIER-3). All contact with the outside world
passes through gateways. Application code should use
standard library packages built on gateways, not gateways
directly; such a package is gateway tier (R-00-TIER-1).

### 16.6.1 Aliasing through opaque handles

<!-- R-16-DISC-2, normal -->
When a C library returns an opaque handle (a pointer cast to
an integer or wrapped in a group), Brava's type system sees
a value type and permits copying it into multiple spawned
tasks. At the C level, both tasks may then concurrently
mutate the same foreign memory through gateway calls,
creating a data race invisible to the Brava compiler.

Brava cannot prevent this — the gateway boundary hides
foreign memory from the language's safety model. The
programmer is responsible for ensuring that opaque handles
from C libraries are not shared between concurrent tasks
unless the C library documents thread-safety.

If exclusive access is needed, wrap the handle in a class
with a channel-based access pattern (single owner, requests
via channel) or use a mutable local that cannot escape.

## 16.7 Gateway error trapping

<!-- R-16-TRAP-1, normal -->
The compiler generates a trampoline for every `is external`
call that detects platform and foreign-language exceptions
raised during the call and turns them into a `ForeignFault`
(R-15-CAT-7): fatal, uncatchable, the floor sink runs, the
process exits with the foreign-fault exit code, default 139
(R-15-EXIT-3). Nothing is resumed and
nothing unwinds: after a fault in foreign code, corruption of
memory — Brava's heap included — is the only valid
assumption, because the trust premise (R-16-TRUST-1) has
failed.

<!-- R-16-TRAP-2, normal -->
On Windows, the trampoline detects Structured Exception
Handling events (access violations, foreign stack overflow,
illegal instruction, divide by zero) with
`__try/__except`. On Linux/macOS it detects C++ exceptions
through the Itanium unwinder and SIGSEGV, SIGBUS and SIGILL
through a signal handler. In every case the handler runs
only the `ForeignFault` path: it never returns into Brava
code.

<!-- R-16-TRAP-6, normal -->
No foreign exception or signal unwinds through Brava frames,
and no Brava panic unwinds through foreign frames. A
callback (§16.4) is bridged by a compiler-generated
trampoline that runs no user Brava code on the foreign
thread's frames and is `panics none`; Brava code receiving
the callback's data runs in a Brava task, where a panic
unwinds only Brava frames.

<!-- R-16-TRAP-5, normal -->
For `errno` / `GetLastError()` style side-channel errors,
the trampoline captures these immediately after the C call
returns. They are ordinary values, not failures: gateway
wrapper functions expose them via a `last_error()` function
or fold them into a `Result` return.

<!-- R-16-TRAP-7, normal -->
**Foreign components use IPC.** A gateway exchanges messages with an
application-supplied foreign component in a separate process. A
component started by the Brava program must begin executing in its own
program image. If the OS launch sequence first creates a copy of the
Brava process, that copy must replace its image before any foreign
component code runs. IPC must use operating system message or byte
transport, such as pipes or sockets. The processes must not share
writable memory, and Brava pointers and callback addresses cannot
cross the interface. The gateway validates messages as hostile input
(§0.10) and handles malformed replies, timeouts, and disconnects as
ordinary failures.
A disconnect can leave the outcome of a request unknown. A gateway
must preserve that distinction when the operation may have taken
effect before the connection failed. The component's operating system
permissions govern its access to files and other host resources.

Service adapters and their transport boundary are specified in §16.12.

## 16.8 C-export gateway functions

<!-- R-16-CEXP-1, normal -->
**Export is explicit.** Only a gateway function marked
`is exported "symbol"` becomes a C symbol. Exporting a symbol does not
permit an in-process caller forbidden by R-00-NOC-1. Its parameters and return
type are Hardware types (Hardware.Int8..Int64, Uint8..Uint64, Float32,
Float64, Pointer), or it returns nothing. `exported` is a contextual
word after `is`, not a reserved word.

```brava
function brava_personality(version: Hardware.Int32, ...) return Hardware.Int32
    require none
    ensure  none
is exported "brava_personality"
    ...
end brava_personality
```

Every other gateway function with a Brava body — whatever its
signature — is compiled as a Brava function within the gateway's
namespace, with Brava name mangling and internal linkage. A **Brava
wrapper** (§16.2 pattern) uses Brava types, has the Brava prologue,
and is eligible for purity tracking and panic inference; it is called
from Brava, not from C. Same-named helpers in two gateways therefore
never clash at link.

<!-- R-16-CEXP-2, normal -->
An exported function is compiled with:

- **The given symbol.** The string after `is exported` is the LLVM
  symbol exactly, with external linkage; it is visible to the C linker
  under that name.
- **C calling convention.** `ccc` on all platforms; the platform ABI
  (win64, sysv, etc.) is selected automatically by LLVM from the target
  triple.
- **No Brava prologue.** No yield check, no reference-counting overhead.
  Hardware integer arithmetic is modular and needs no checks
  (R-17-HW-3). With no prologue there is no stack probe: the function
  runs on its foreign caller's stack, and an overflow there is a
  `ForeignFault`, not a `StackExhausted` (R-15-CAT-8).
- **`panics none` enforced.** The compiler verifies that the function and
  its entire reachable call graph are panic-free (the empty case of the
  `panics` clause, R-11-SEPARATE-3; inferred, so it need not be
  written). Any path that could
  panic is a compile error — in particular a division whose divisor is
  not provably non-zero.

<!-- R-16-CEXP-6, normal -->
**Discipline by reachability.** The C-export discipline applies to
everything reachable from an exported function, not to a signature
shape: each function reachable from it satisfies `panics none` and
calls no ordinary Brava function (R-16-CEXP-4/5). Reachable helpers
are compiled without the Brava prologue but keep internal linkage and
mangled names; only the `is exported` function itself is a C symbol.

<!-- R-16-CEXP-7, robust, E_TYPE -->
**The address of an exported function.** A C interface that takes a
callback (a window procedure, a comparison function) takes its code
address. A gateway obtains the address of one of its own exported
functions with the intrinsic `brava.export_address`, bound
`is intrinsic "brava.export_address" "sym"` on a function with no
parameters returning `Hardware.Pointer`: its value is the address of
the function the same gateway declares `is exported "sym"`, the same
at every call. A binding whose operand is missing, names no exported
function of the same gateway, or whose signature differs is rejected
with `E_TYPE`, so the intrinsic never yields any other code address.

### 16.8.1 Example: the panic personality function

The LLVM exception-handling personality function is the
motivating use case. It is called by the OS unwind machinery
during stack unwinding with a fixed ABI — four raw pointers,
returning a 32-bit integer — and must not itself cause any
exception or call any function that could panic. Only
`brava_personality` is exported; `read_type_id` and `match_type` are
internal helpers reachable from it, compiled under the discipline
with mangled names.

```brava
gateway Unwind is

    use Hardware

    # Internal helper: read the Brava type_id from the exception record.
    # Platform-specific struct access via pointer arithmetic.
    function read_type_id(record: Hardware.Pointer) return Hardware.Int32
        require none
        ensure  none
    is
        # Internal helper (not exported): mangled, internal linkage.
        offset: Hardware.Pointer = Hardware.Pointer(8)
        id_ptr: Hardware.Pointer = record + offset
        return Hardware.Int32(load_i32(id_ptr))
    end read_type_id

    # Read a 32-bit value from a pointer (raw memory access).
    function load_i32(ptr: Hardware.Pointer) return Hardware.Int32
        require none
        ensure  none
    is external

    # Compare the exception type_id against a catch descriptor table.
    function match_type(type_id: Hardware.Int32,
                        table:   Hardware.Pointer,
                        count:   Hardware.Int32) return Hardware.Int32
        require none
        ensure  none
    is
        # Internal helper (not exported).
        # Returns 0 if no match, 1..N for the matching catch clause index.
        counter: Hardware.Int32 = Hardware.Int32(0)
        while TRUE
            exit when counter >= count
            entry: Hardware.Pointer = table + Hardware.Pointer(counter * 4)
            candidate: Hardware.Int32 = load_i32(entry)
            if candidate == type_id
                return counter + Hardware.Int32(1)
            end if
            counter = counter + Hardware.Int32(1)
        end while
        return Hardware.Int32(0)
    end match_type

    # The personality function. Called by the OS unwind machinery.
    # The gateway's only C symbol: brava_personality.
    function brava_personality(
        version:  Hardware.Int32,
        actions:  Hardware.Int64,
        class:    Hardware.Uint64,
        record:   Hardware.Pointer,
        context:  Hardware.Pointer
    ) return Hardware.Int32
        require none
        ensure  none
    is exported "brava_personality"
        type_id:   Hardware.Int32 = Hardware.Int32(0)
        match:     Hardware.Int32 = Hardware.Int32(0)
        table:     Hardware.Pointer = Hardware.Pointer(0)
        count:     Hardware.Int32 = Hardware.Int32(0)
        UA_SEARCH: Hardware.Int32 = Hardware.Int32(1)
        UA_HANDLER:Hardware.Int32 = Hardware.Int32(4)
        INSTALL:   Hardware.Int32 = Hardware.Int32(7)
        NO_ACTION: Hardware.Int32 = Hardware.Int32(8)
        type_id = read_type_id(record)
        # Read catch descriptor table from the LSDA (language-specific data area).
        # Exact offsets are platform-specific and encoded here as constants.
        ...
        match = match_type(type_id, table, count)
        if match == Hardware.Int32(0)
            return NO_ACTION
        end if
        return INSTALL
    end brava_personality

end Unwind
```

The body is Brava. The ABI is C. No C code is required.
Phase 3 self-hosting is possible: the personality function,
like every other part of the Brava runtime, can be
recompiled by the Brava compiler once it is self-hosting.

### 16.8.2 Reachable call graph constraint

<!-- R-16-CEXP-4, normal -->
Code reachable from an exported function may call:

- Other functions within the same gateway, which are then compiled
  under the discipline (R-16-CEXP-6) as internal helpers.
- Other `is external` functions from any gateway.

<!-- R-16-CEXP-5, robust, E_TYPE -->
Code reachable from an exported function may NOT call ordinary Brava
functions — functions outside the gateway that are not `is external`
(they have Brava prologues, yield checks, and may panic). The compiler
enforces this at the call site: such a call is a compile error.

### 16.8.3 Summary of gateway function forms

| Signature types | Body | Result |
|---|---|---|
| Hardware only | `is external "lib" "sym"` | Import a permitted host operating system entry point |
| Hardware only | `is external` (no args) | Import from Brava runtime |
| Hardware only | `is exported "sym"` + Brava body | **C-export** (§16.8) |
| Any | Brava body | Gateway function: mangled, internal (§16.2, §16.8) |
| Any | `callback` | C→Brava bridge (§16.4) |

The C-export mechanism is the foundation for writing the
entire Brava runtime and its backends in Brava. The full
taxonomy of OS callback patterns, constraint levels, the
`brava_rt_thread_init()` sentinel for Level-4 callbacks, and
the `vtable` declaration for COM/vtable interfaces are
not specified in this document.


## 16.9 LLVM intrinsics (`is intrinsic`)

### 16.9.1 Purpose

<!-- R-16-INTR-1, normal -->
`is external` binds to callable symbols in C libraries and
OS APIs. It cannot reach CPU instructions that have no
corresponding callable symbol — control register access,
interrupt control, cache management, SIMD vector operations,
cryptographic acceleration, virtualisation instructions.

<!-- R-16-INTR-2, normal -->
LLVM represents these as **intrinsics**: pseudo-functions
recognised by the LLVM backend and compiled directly to
specific machine instructions. The `is intrinsic` form binds
a Brava gateway function to an LLVM intrinsic.

```brava
gateway X86Cpu is
    use Hardware

    function read_cr3() return Hardware.Uint64
        require none
        ensure  none
        is intrinsic "llvm.read_register.i64"

    function write_cr3(value: Hardware.Uint64)
        require none
        ensure  none
        is intrinsic "llvm.write_register.i64"

    function disable_interrupts()
        require none
        ensure  none
        is intrinsic "llvm.x86.cli"

    function enable_interrupts()
        require none
        ensure  none
        is intrinsic "llvm.x86.sti"

    function flush_cache()
        require none
        ensure  none
        is intrinsic "llvm.x86.wbinvd"

    function cpuid(leaf: Hardware.Uint32)
        return Hardware.Uint32, Hardware.Uint32, Hardware.Uint32, Hardware.Uint32
        require none
        ensure  none
        is intrinsic "llvm.x86.cpuid"

    function rdmsr(index: Hardware.Uint32)
        return Hardware.Uint64
        require none
        ensure  none
        is intrinsic "llvm.x86.rdmsr"

    function wrmsr(index: Hardware.Uint32, value: Hardware.Uint64)
        require none
        ensure  none
        is intrinsic "llvm.x86.wrmsr"

    function memory_fence()
        require none
        ensure  none
        is intrinsic "llvm.fence"

end X86Cpu
```

### 16.9.2 Type rules

<!-- R-16-INTR-3, robust, E_TYPE -->
The Brava parameter and return types must correspond to the
LLVM types the intrinsic expects, using the Hardware type
mapping from §16.3.4:

| Brava Hardware type | LLVM type |
|---|---|
| `Hardware.Int8..Int64` | `i8..i64` |
| `Hardware.Uint8..Uint64` | `i8..i64` (same representation) |
| `Hardware.Float32` | `float` |
| `Hardware.Float64` | `double` |
| `Hardware.Pointer` | `ptr` |

<!-- R-16-INTR-4, normal -->
For intrinsics returning multiple values, the Brava function
declares multiple return types (§11.2.2). The LLVM struct
return is destructured automatically.

<!-- R-16-INTR-5, normal -->
For intrinsics that take metadata arguments (e.g.
`llvm.write_register` takes the register name as an LLVM
metadata string), those metadata arguments are supplied as
string literals in the `is intrinsic` binding rather than as
Brava parameters:

```brava
function read_cr3() return Hardware.Uint64
    require none
    ensure  none
    is intrinsic "llvm.read_register.i64" "cr3"

function write_cr3(value: Hardware.Uint64)
    require none
    ensure  none
    is intrinsic "llvm.write_register.i64" "cr3"
```

<!-- R-16-INTR-13, normal -->
Additional string literals after the intrinsic name are
passed as LLVM metadata arguments. Their interpretation is
intrinsic-specific; the compiler does not validate them
beyond passing them through.

### 16.9.3 SIMD vector types

<!-- R-16-INTR-6, normal -->
Several important intrinsics — AVX, SSE, NEON, SVE — operate
on packed vector types (`<8 x float>`, `<4 x i64>`, etc.)
that have no direct Brava Hardware equivalent. These are
handled through a `Hardware.Vec` family of types:

```brava
# Fixed-width packed vector types (in Hardware package)
type Vec2F32  # <2 x float>  — 64-bit SSE lane
type Vec4F32  # <4 x float>  — 128-bit SSE/NEON
type Vec8F32  # <8 x float>  — 256-bit AVX
type Vec16F32 # <16 x float> — 512-bit AVX-512
type Vec2F64  # <2 x double> — 128-bit SSE2
type Vec4F64  # <4 x double> — 256-bit AVX
type Vec8F64  # <8 x double> — 512-bit AVX-512

type Vec4I32  # <4 x i32>   — 128-bit SSE2
type Vec8I32  # <8 x i32>   — 256-bit AVX2
type Vec16I32 # <16 x i32>  -- 512-bit AVX-512

# Load and store (bridge between Brava memory and vector registers)
function vec_load_8_f32(ptr: Hardware.Pointer) return Vec8F32
    require none
    ensure  none
    is intrinsic "llvm.masked.load" # or direct unaligned load intrinsic

function vec_store_8_f32(v: Vec8F32, ptr: Hardware.Pointer)
    require none
    ensure  none
    is intrinsic "llvm.masked.store"

# Arithmetic (one example; full set is platform-specific)
function vec_add_8_f32(a: Vec8F32, b: Vec8F32) return Vec8F32
    require none
    ensure  none
    is intrinsic "llvm.x86.avx.add.ps.256"

function vec_fma_8_f32(a: Vec8F32, b: Vec8F32, c: Vec8F32) return Vec8F32
    require none
    ensure  none
    is intrinsic "llvm.fma.v8f32"
```

<!-- R-16-INTR-7, normal -->
SIMD types are value types — passed in vector registers, not
on the heap, no reference counting. They satisfy no
contracts (not Equatable, not Formattable) and cannot be
stored in collections directly. They exist only as ephemeral
values in computation.

### 16.9.4 Cryptographic intrinsics

<!-- R-16-INTR-8, normal -->
AES-NI and PCLMULQDQ enable constant-time cryptographic
operations that the compiler cannot accidentally optimise
away. The hardware instruction takes a fixed number of
cycles regardless of the data values; this property is
preserved through LLVM to the emitted machine code.

```brava
gateway X86Crypto is
    use Hardware

    # AES-NI: one round of AES encryption
    function aesenc(state: Vec2I64, round_key: Vec2I64) return Vec2I64
        require none
        ensure  none
        is intrinsic "llvm.x86.aesni.aesenc"

    # AES-NI: one round of AES decryption
    function aesdec(state: Vec2I64, round_key: Vec2I64) return Vec2I64
        require none
        ensure  none
        is intrinsic "llvm.x86.aesni.aesdec"

    # AES key schedule assist
    function aeskeygenassist(data: Vec2I64, rcon: Hardware.Uint8) return Vec2I64
        require none
        ensure  none
        is intrinsic "llvm.x86.aesni.aeskeygenassist"

    # Carryless multiplication (for GCM authentication)
    function pclmulqdq(a: Vec2I64, b: Vec2I64, imm: Hardware.Uint8) return Vec2I64
        require none
        ensure  none
        is intrinsic "llvm.x86.pclmulqdq"

end X86Crypto
```

### 16.9.5 Virtualisation intrinsics

<!-- R-16-INTR-9, normal -->
Writing a type-1 hypervisor in Brava requires VMXON,
VMLAUNCH, VMREAD, and VMWRITE. These have no C callable
equivalents — they are privileged CPU instructions
accessible only via intrinsics.

```brava
gateway X86Vmx is
    use Hardware

    function vmxon(vmxon_region: Hardware.Uint64) return Hardware.Uint8
        require none
        ensure  none
        is intrinsic "llvm.x86.vmxon"

    function vmxoff()
        require none
        ensure  none
        is intrinsic "llvm.x86.vmxoff"

    function vmlaunch()
        require none
        ensure  none
        is intrinsic "llvm.x86.vmlaunch"

    function vmresume()
        require none
        ensure  none
        is intrinsic "llvm.x86.vmresume"

    function vmread(field: Hardware.Uint64) return Hardware.Uint64
        require none
        ensure  none
        is intrinsic "llvm.x86.vmread"

    function vmwrite(field: Hardware.Uint64, value: Hardware.Uint64)
        require none
        ensure  none
        is intrinsic "llvm.x86.vmwrite"

    function vmptrld(vmcs_ptr: Hardware.Uint64) return Hardware.Uint8
        require none
        ensure  none
        is intrinsic "llvm.x86.vmptrld"

end X86Vmx
```

### 16.9.6 Constraint: intrinsics are always impure

<!-- R-16-INTR-10, normal -->
Every `is intrinsic` function is impure. CPU state reads and
writes, cache operations, and vector arithmetic with side
effects cannot be pure in Brava's model. The compiler marks
all intrinsic-bound functions as impure regardless of their
observable Brava-level effects.

The exception is the Brava allowlist of §16.9.9
(R-16-INTR-PURE-1): an allowlisted intrinsic, and only such an
intrinsic, may be bound `is intrinsic` inside a *package* and
is then pure. Inside a *gateway* every `is intrinsic` function
is impure, as stated above, because a gateway is the impurity
surface regardless of the bound intrinsic's own
classification.

### 16.9.7 Platform portability

<!-- R-16-INTR-11, normal -->
LLVM intrinsic names are platform-specific. A gateway using
`llvm.x86.avx.*` intrinsics does not compile for ARM64.
This is by design: hardware-level code is inherently
platform-specific. The gateway system makes the platform
dependency explicit and visible — the gateway name, the
`is intrinsic` declarations, and the `use Hardware` clause
all signal that this is hardware-specific code.

Platform-portable gateway wrappers can be written at a
higher level:

```brava
# Portable gateway: selects the right intrinsic at compile time
gateway SimdF32 is
    use Hardware

    # Compiler selects the target-appropriate implementation.
    # On x86-64 with AVX: uses llvm.x86.avx.add.ps.256
    # On ARM64 with NEON: uses llvm.aarch64.neon.fadd.v8f32
    # On targets without SIMD: scalar fallback
    function add_8(a: Vec8F32, b: Vec8F32) return Vec8F32
        require none
        ensure  none
        is intrinsic "brava.simd.fadd.v8f32"  # Brava-defined portable intrinsic

end SimdF32
```

<!-- R-16-INTR-14, robust, E_INTRINSIC_IMPURE_IN_PACKAGE -->
**Target-specific intrinsics are gateway-only.** An intrinsic whose
name is target-specific (`llvm.x86.*`, `llvm.aarch64.*`,
`llvm.arm.*`, `llvm.riscv.*`, ...) may be bound only in a gateway, where
it is impure (R-16-INTR-10). Its platform dependence is then visible
in the unit that carries it; no package fails to compile on another
target for a reason its header does not show.

<!-- R-16-INTR-12, normal -->
Brava-defined portable intrinsics (names beginning
`brava.simd.*`) are translated by the compiler to the
target-appropriate LLVM intrinsic or scalar equivalent. This
is an optional abstraction layer; the platform-specific
intrinsics are always accessible directly.

<!-- R-16-INTR-15, normal -->
**Raw-memory intrinsics in gateways.** A gateway reads and writes
foreign memory — a buffer a C library hands it, a block it allocated
through `is external` — with the following Brava-defined intrinsics,
bound `is intrinsic` over Hardware types. Each lowers to the single
memory instruction it names, except `brava.mem.copy` and
`brava.mem.fill`, which lower to a loop over the bytes (copying
forward or backward by the regions' order, so overlap is exact),
because a Brava program links no C library to supply `memmove` and
`memset`; pointers are `Hardware.Pointer`, byte
counts and offsets `Hardware.Size`.

| Name | Operands → result | Effect |
|---|---|---|
| `brava.load_byte` | `p` → `Uint8` | the byte at `p`, read unsigned |
| `brava.store_byte` | `p, v: Uint8` | writes the byte `v` at `p` |
| `brava.load_i64` | `p` → `Uint64` / `Int64` | the 64-bit word at `p` |
| `brava.store_i64` | `p, v` | writes the 64-bit word `v` at `p` |
| `brava.load_ptr` | `p` → `Pointer` | the pointer stored at `p` |
| `brava.store_ptr` | `p, v: Pointer` | writes the pointer `v` at `p` |
| `brava.ptr_add` | `p, n: Size` → `Pointer` | the address `n` bytes past `p` |
| `brava.ptr_to_int` | `p` → `Uint64` | the address as an integer |
| `brava.int_to_ptr` | `n: Uint64` → `Pointer` | the integer as an address |
| `brava.mem.copy` | `dst, src, n: Size` | copies `n` bytes; the regions may overlap |
| `brava.mem.fill` | `dst, v: Uint8, n: Size` | sets `n` bytes to `v` |

Words are in target byte order (little-endian on x86-64). The
addresses are the gateway's responsibility, like every foreign
pointer it handles.

<!-- R-16-ADDR-1, normal -->
**A Brava value whose address a gateway takes lives to the end of its
block.** An `is external` binding that takes a Brava value (a `List`,
a `Set`, a `Map`, a `String`) and returns a `Hardware.Pointer` yields
the address of that value's storage: the standard library's packed byte
buffers give their bytes' address this way (`buffer_data`), and the
gateway hands it to native code, which reads or writes it after the
call that yielded it. So that every such read and write meets live
storage, the argument is a name — a local binding or a parameter — and
the value that name holds stays alive until the block that declares
the binding ends: by reaching its end, or by a `return`, `exit` or
`next` leaving it, or by a panic passing through it. A parameter the
caller lends is alive for the whole call; one the function owns stays
alive until the function returns. Any other argument expression would
be a value freed at once under its own address, and the compiler
rejects the call. The address is valid while the storage stays as it
is: assigning a new value to the binding, or growing the value, ends
the old storage, and a gateway that keeps an address past the block,
stores it where native code reads it later, or reads it after such a
change, handles a foreign pointer under R-16-INTR-15.

<!-- R-16-INTR-16, robust, E_INTRINSIC_RUNTIME_ONLY -->
**Runtime-only intrinsics.** The language runtime — the Brava source
the implementation compiles beneath every program (the Store, the
scheduler, the panic machinery), which no program names or imports —
has twenty-eight further Brava-defined intrinsics. They give it what a
program never has: storage that outlives every call, words that several
threads update, the running thread's preemption budget and Store
words, the panic machinery's contact with the status ABI (the end of a
raise, a call whose status the runtime reads itself), and the
machine-level contact the scheduler and the panic machinery need with the
platform (a function's code address the platform calls back, a word the
program's build defines, the bounds of the function table), and the
operating system's own entry on a target that has no system library to
call (a system call), the threads and stacks that library would have
created (a new thread, a switch between stacks, a call of a code address, a walk of the call chain), and the
read and write of one List slot at the width its element type gives it
(R-17-LIST-14), and the call of a key order held as a function value (the
ordered Map kernels, R-07-BACKING-3).

| Name | Operands → result | Effect |
|---|---|---|
| `brava.static_block` | → `p` | the address of the runtime's static block: storage reserved in the image, zero at start, of a size the implementation fixes; it holds raw words, never a value |
| `brava.record_at` | `p` → `@R` | the runtime record `R` (the binding's result type) that the raw address `p` holds, as its typed address `@R` (R-16-INTR-17): the one way from a foreign `@Byte` to a record |
| `brava.atomic_add` | `p, v` → old | adds `v` to the 64-bit word at `p` in one indivisible step; the word before |
| `brava.atomic_load` | `p` → word | the 64-bit word at `p`, read in one indivisible step (also from read-only storage) |
| `brava.atomic_store` | `p, v` | writes `v` as the 64-bit word at `p` in one indivisible step |
| `brava.cmpxchg` | `p, expected, new` → old | writes `new` at `p` if the word there equals `expected`, in one indivisible step; the word before (the write happened exactly when it equals `expected`) |
| `brava.fence` | — | orders every memory access before it against every one after |
| `brava.raise` | — | ends the calling function's raise: the function returns at once with the status that a panic travels back (propagation by return, §15); the payload is the running task's panic state. Only the last act of the runtime's raise entries |
| `brava.preempt_budget` | → `p` | the address of the running thread's preemption budget (§13.10.1): a 64-bit word of that thread's own storage, which every loop back-edge of a program that starts tasks counts down |
| `brava.store_thread` | → `p` | the address of the running thread's Store words: twenty 64-bit words of that thread's own storage, zero at start, in which the Store keeps the thread's release queue (R-00-PERF-4) and the free blocks it keeps per size class (taken and given back by that thread alone, without a lock) |
| `brava.code_address` `"f"` | → `p` | the machine address of the runtime's function `f`, which the platform calls with its own calling convention (a fiber's or a thread's start routine, an exception filter, a timer callback); `f` is named by the binding's metadata string |
| `brava.link_word` `"s"` | → word | the 64-bit word the program's build defines under the symbol `s` (a manifest setting: the pool size, the kill grace period, an exit code) |
| `brava.debug_task_stacks` | → Boolean | true in a Windows DWARF runtime build, which records task stacks at suspension for the debugger |
| `brava.debug_task_registers` | `p` | writes the current integer register snapshot into the task record slots at `p` in a Windows x86-64 DWARF runtime build |
| `brava.call_status` `"r"` | `f, [out,] a…` → Boolean | calls the code at `f` (a function value: a task's entry, a payload's formatter, a sink's deliver) with the arguments `a…` and returns its raise status (TRUE: a panic came back, its payload in the running task's panic state), never propagating it; `r` names the callee's result: `void`, or `i64` / `ptr`, stored at `out` |
| `brava.function_table` `"begin"` / `"end"` | → `p` | the bounds of the function table every unit contributes (R-15-INFO-1): the address of its first marker entry, or of its end marker |
| `brava.cpu_pause` | — | a spin-wait hint to the processor |
| `brava.cycle_counter` | → word | the processor's cycle counter |
| `brava.slot_load` | `p, i, t` → word | element `i` of the List data block at `p`, whose slots have the width tag `t` (0 the 8-byte word; 1, 2, 3 the 4, 2, 1-byte slots read as unsigned; 5, 6, 7 the same widths read as signed), as a 64-bit word |
| `brava.slot_store` | `p, i, t, v` | writes the low bits of the word `v` as element `i` of the List data block at `p`, at the width the tag `t` gives |
| `brava.call_less` | `f, a, b` → Boolean | calls the function value at `f` (a key type's `<`) with the two key words `a` and `b`; its result |
| `brava.syscall` | `n, a₁ … aₖ` (k = 0 … 6) → word | the operating system call number `n` with the arguments `a₁ … aₖ`, each a 64-bit word or a pointer; the raw word the system returns (on Linux a negative value in `-4095 … -1` is `-errno`) |
| `brava.stack_switch` | `save, to, arg` | stores the calling stack's resume point at `save`, continues on the stack whose resume point is `to` (one an earlier `brava.stack_switch` stored at its `save`, or a prepared one), passing `arg` in the first argument register; on Windows it saves and restores the stack bounds of the thread environment block with the stack |
| `brava.fiber_entry` | → `p` | the address of the compiler's entry of a task's fiber (Windows): it calls the start routine and argument the fiber's record names, inside the scope of the runtime's fault filter |
| `brava.clone_thread` | `flags, stack, tls, entry, arg` → word | starts a thread sharing the process (`flags` are the system's clone flags) on the stack whose top is `stack` and with thread pointer `tls`, which calls the code address `entry` with `arg` and then ends the thread; the new thread's id, or `-errno` |
| `brava.stack_capture` | `out, max` → count | writes the return addresses of the calling function's callers, found by walking the saved frame pointers (every function of a Linux build keeps one), into the words at `out`, at most `max`; the number written |
| `brava.call_code` | `f, a, b` | calls the code at the address `f` by the platform's C convention with the two arguments `a` and `b`; `f` raises nothing |
| `brava.call_code_word` | `f, a, b` → word | as `brava.call_code`, and the word the code returns (a callback's answer to a foreign caller) |

`brava.syscall` is the platform layer's entry on a target whose
operating system is reached by system calls rather than a library
(Linux): the runtime's platform file for that target (below) is
its only user, so the runtime needs no C library. On `x86_64` Linux it
lowers to the `syscall` instruction in the System V kernel convention:
the number in `rax`, the arguments in `rdi`, `rsi`, `rdx`, `r10`, `r8`,
`r9` in that order, the result in `rax`; the instruction destroys `rcx`
and `r11` and may read or write any memory. The binding gives one
operand for the number and one for each argument, so each arity from
zero to six arguments is a binding of its own. A build for a target
that has no such call convention does not lower a binding of it.

`brava.stack_switch`, `brava.clone_thread`, `brava.call_code`, `brava.call_code_word` and `brava.stack_capture` give the
Linux platform file what the Windows system library supplies as threads and
callbacks, and `brava.stack_switch` and `brava.fiber_entry` give both platform
files the fibers of the tasks (R-13-FIBER-1: `brava.clone_thread`,
`brava.stack_capture`, `brava.call_code` and `brava.call_code_word` lower on
`x86_64` Linux only; `brava.stack_switch` on `x86_64` Linux and Windows,
`brava.fiber_entry` on Windows). A resume point is the stack pointer after the
callee-saved state is pushed, one word each: on Linux the registers `rbx`,
`rbp`, `r12` to `r15`; on Windows the registers `rbx`, `rbp`, `rdi`, `rsi`,
`r12` to `r15`, then the three words of the thread environment block that bound
the running stack (`StackBase`, `StackLimit`, `DeallocationStack`: the system's
exception dispatch, `RtlCaptureStackBackTrace` and the stack check read them),
then `xmm6` to `xmm15`. A prepared stack holds that state zeroed (on Windows
with the three words of the stack it prepares) and above it the code address
the first switch enters, which then runs with `arg` as its argument and the
stack as after a call (a stack pointer one word below a 16-byte boundary; on
Windows the 32 bytes of shadow space above the word that stands for the return
address). A function entered this way never returns. `brava.fiber_entry`
is the address of the compiler's own entry for a Windows fiber: it calls the
start routine the fiber's record names inside the scope of the runtime's fault
filter, which a system fiber has by the system's own start frame (R-15-CAT-7).
`brava.clone_thread` creates no stack and no thread
pointer: the caller maps the stack and builds the thread's block of
thread-local words, the same way the runtime's start code builds the first
thread's.

One ordering rule covers them: every atomic read is an *acquire*,
every atomic write a *release*, and `brava.atomic_add` and
`brava.cmpxchg` are both (a failed `brava.cmpxchg` is an acquire
read); so whatever a thread wrote before a release is visible to a
thread whose acquire reads that write. `brava.fence` is sequentially
consistent: the fences of all threads fall in one total order that
agrees with each thread's program order, for the places (two flags,
each set by one thread and read by the other) that need more than
acquire and release. `brava.preempt_budget` is the per-thread cell:
each thread reads and writes its own word with plain accesses. Each
lowers to the single instruction it names. Binding one of them `is intrinsic` anywhere but
in the runtime — in a package or in a gateway — is
`E_INTRINSIC_RUNTIME_ONLY`: a program has no package-level state
(R-12-PUBCONT-2), shares mutable state only through channels (§13),
and may not recreate a process-global cell (R-16-LAUNDER-1), so it
has nothing for them to act on.
Which unit is the runtime is fixed by the implementation's build of
it, never by a name: a program package that calls itself `Runtime` is
an ordinary package, and binding one of these intrinsics in it is
`E_INTRINSIC_RUNTIME_ONLY` like anywhere else.

**One platform file per operating system.** The runtime's platform
layer, the functions through which it reaches the operating system, is
one source file for each operating system the implementation targets:
the file for the build's target triple (§14, `target_triple`) is part of the
runtime and no other is. On Windows it binds the system library's
functions `is external`; on Linux it implements the same function
names in Brava over `brava.syscall`. The rest of the runtime names the
platform only through these functions, so the choice of file is the
whole of the runtime's dependence on the operating system.

<!-- R-16-INTR-17, robust, E_INTRINSIC_RUNTIME_ONLY -->
**Runtime records.** The runtime's records — the scheduler's words, a
worker's block, a run queue, a task, a channel, a callback, a panic
block, a gateway's handle record, and the static block itself — are
`group` types declared in the runtime. The implementation lays each one
out; no runtime source names a field's offset or a record's size, and
none is computed as a number. In a compiler-private unit, `@R` for such a
group `R` is the raw address of one `R`, its null `NONE`, as `@Byte` is
there (§16.9.7): it is not counted and never copied as a value, and a
field reached through it is a place, read and written in place
(`t.state`, `t.state = TASK_READY`), unguarded as a read through a raw
`@Byte` is (the runtime knows the address is a record's; `p?` still
tests it for null). A record is obtained typed: the
Store's `brava.acquire_record(R)` gives a zeroed `R` (`NONE` when the
Store refuses), and `brava.static_block` gives `@StaticBlock`, the group
whose fields are the runtime's static records, the image reserving
exactly its size. The atomic intrinsics take a field place of a record
(`brava.atomic_load(w.claimed)`), and a platform call that needs a
field's address is given the place; the address exists only inside that
call. A foreign `@Byte` known to hold an `R` (a fiber's argument, a
callback's context) becomes `@R` only through `brava.record_at(R, p)`.
Outside the runtime, `@R` of a group is the ordinary optional (§8.1) and
the two record intrinsics are `E_INTRINSIC_RUNTIME_ONLY` like the rest
of R-16-INTR-16's.

### 16.9.8 Gateway function table

<!-- R-16-FORM-1, structural -->
| Signature types | Body / binding | Result |
|---|---|---|
| Hardware only | `is external "lib" "sym"` | Import a permitted host operating system entry point |
| Hardware only | `is external` (no args) | Import from Brava runtime |
| Hardware only | `is intrinsic "llvm.name"` | **CPU instruction** |
| Hardware only | `is exported "sym"` + Brava body | C-export (§16.8) |
| Any | Brava body | Gateway function: mangled, internal (§16.2, §16.8) |
| Any | `callback` | C→Brava bridge (§16.4) |

With `is intrinsic`, Brava spans the complete software
stack: from application code, through OS APIs
(`is external`), through OS callbacks (C-export), to bare
CPU instructions (`is intrinsic`). No C or assembly file is
required at any level. Every software artifact that would otherwise
require C or assembly is expressible in Brava source.

### 16.9.9 Pure intrinsics in packages

`is intrinsic` reaches the machine, so by default it is
gateway-only alongside `is external` (R-16-DISC-1, §16.6). But
not every machine instruction touches the outside world: a
population count, a byte swap, a count-leading-zeros, a
fused-multiply-add, a SIMD lane-wise add, or a
checked-overflow add is a pure function of its operands — it
reads no process-global or device state, has no side effect,
always returns, and never traps. Gating such an instruction
behind a gateway would be ceremony with nothing to gate.

<!-- R-16-INTR-PURE-1, normal -->
**The allowlist.** The intrinsics bindable `is intrinsic` inside a
package are exactly those of the following normative list, each
specified by Brava — not by LLVM's attribute table — as a pure
mathematical function of its operands. A bound allowlist entry is
pure (it keeps its callers pure under §0.2).

| Entry (LLVM / Brava name) | Brava semantics |
|---|---|
| `llvm.ctpop.*` | number of set bits |
| `llvm.bswap.*` | byte order reversed |
| `llvm.ctlz.*`, `llvm.cttz.*` | leading / trailing zero count; always emitted with zero-is-poison = false, so the count of `0` is the bit width |
| `llvm.fshl.*`, `llvm.fshr.*` (equal operands) | rotate left / right, count taken modulo the bit width |
| `llvm.{s,u}{add,sub,mul}.with.overflow.*` | exact result and overflow flag |
| `llvm.sqrt.*` | IEEE 754 square root, correctly rounded |
| `llvm.fabs.*` | absolute value |
| `llvm.fma.*` | fused multiply-add, one rounding (R-16-INTR-PURE-3) |
| `brava.simd.*` | lane-wise operations of §16.9.3, each lane as the scalar operation |

The four exact wide-word primitives of `Bits` (`multiply_wide`,
`add_with_carry`, `subtract_with_borrow`, `leading_zeros`,
R-17-BITS-3) are not on this list: they are compiler built-ins
specified by their `ensure` identities, pure and legal in any package,
not `is intrinsic` bindings (`multiply_wide` lowers to plain i128 IR,
not to an LLVM intrinsic).

<!-- R-16-INTR-PURE-4, normal -->
**Total, deterministic, non-trapping.** Every entry is defined on
every input, bit-identical on every target, and never traps; an
intrinsic that cannot meet this is not on the list. Purity in the
LLVM sense (`memory(none)`) is not the criterion: it means "touches
no memory", not "defined and deterministic", and it changes between
LLVM versions. A float entry is subject to the same rules as the
corresponding Brava operation at its result: a lane or scalar result
that could be NaN or ±∞ must be proven absent like the scalar
operation (R-02-FLOAT-NAN, R-02-FLOAT-CEILING), and `-0.0` is normalised at binding
(R-02-FLOAT-ZERO-1). `llvm.sqrt` agrees with the Brava `Math.sqrt`
(R-02-FLOAT-REPRO-2) because IEEE square root is correctly rounded.

<!-- R-16-INTR-PURE-3, normal -->
**Explicit `fma` is legal.** R-02-FLOAT-STRICT forbids the compiler
from fusing `a * b + c`; it does not forbid a program from asking for
a fused multiply-add by name. On a target without hardware FMA the
runtime supplies a correctly rounded software implementation, so the
result is bit-identical everywhere.

<!-- R-16-INTR-PURE-2, robust, E_INTRINSIC_IMPURE_IN_PACKAGE -->
`is intrinsic` on an intrinsic that is **not** on the allowlist
(R-16-INTR-PURE-1), inside a package, is
`E_INTRINSIC_IMPURE_IN_PACKAGE`, whatever LLVM's attributes say.
(Compiler-private runtime entry points named `brava.runtime.*` and
`brava.panic.*` are not user intrinsics: they are bound only by the
language runtime and by the standard library's gateways, which the
compiler builds, never by a Core-tier unit (R-00-TIER-1), and they are
impure.) The
impure families — control-register access, interrupt control,
cache management, memory barriers, and atomics (R-16-INTR-1,
R-16-LAUNDER-2) — remain gateway-only; they reach process-global
or device state that only a gateway may surface. The allowlist
keeps the gateway discipline rather than weakening it: a pure
popcount has no outside-world contact for a gateway to mediate,
while everything that does retains its gateway.


## 16.10 No laundering of globals through external bindings

<!-- R-16-LAUNDER-1, normal -->
A gateway may not declare an `is external` binding whose C
implementation maintains shared mutable state without a
Brava-visible owner. This includes paired getter/setter
externals over a C `static` variable, externals that hand
out and accept opaque handles to module-level mutable
structures with no documented thread-safety contract, and
any pattern whose purpose is to recreate a process-global
mutable cell readable and writable from arbitrary Brava
code.

Gateways exist to expose foreign capability (read this OS
handle, invoke this CPU instruction, send through this
socket); they do not exist as a side door for re-introducing
the global mutable state that §C-7 rules out. A gateway that
imports a normal stateless C function (`GetSystemTime`,
`WriteFile`, `aesenc`) is fine. A gateway that imports a
pair of C functions implemented as
`static int counter; void set(int v){counter=v;} int get(){return counter;}`
is forbidden.

The compiler cannot in general inspect the C side of an
`is external` binding, so this rule is normative on the
gateway author, not statically enforced. A code review or
audit that finds such a pattern shall reject the gateway.
Programmes that genuinely need task-current state of a kind
not covered by the §13.2.3 closed family use the
resource-actor pattern (§13.2.2).

<!-- R-16-LAUNDER-2, normal -->
The same rule applies to `is intrinsic` bindings: an
intrinsic that the LLVM backend lowers to a sequence of
instructions accessing process-global memory not modelled in
the Brava type system is forbidden.

## 16.11 Layouts

A **layout** maps a pure domain type to bits and back, exactly and
reversibly. Raw bits (`Hardware.Raw`) exist only inside gateways; the
same layouts decode and encode a `List(Byte)` in ordinary code
(R-16-LAYOUT-11). Anything a layout cannot express — checksums, stream state, back-references, random
access — is gateway code by design. (The principles, checks, guarantees, default layouts and
gateway boundary below are normative; the surface syntax of a layout
body is provisional pending a syntax review.)

### 16.11.1 Principles

<!-- R-16-LAYOUT-1, structural -->
**Types say what values mean; layouts say how they are stored.** A
layout is a separate declaration, introduced by the reserved word
`layout` and paired with a type of the same name declared in the same
package or gateway; a type has at most one layout. The type never
carries sizes, codes or byte order. Domain types stay pure: a `List`
has no length field, a union no tag field, an optional value is `@T`.
Wire bookkeeping — counts, sizes, tags, presence flags — exists only
in the layout. Conditions are structure, not expressions: optional data
is `@T`, alternatives are unions, and a layout contains no expression
language. Bits are the unit: widths need not be multiples of 8.

<!-- R-16-LAYOUT-2, normal -->
**Every layout is a bijection** between the type's values and the bit
strings it accepts: for every value `v`, `decode(T, encode(v))` yields
`v`, and every bit string `decode` accepts re-encodes to itself
(R-16-LAYOUT-6). A layout describes one self-contained message, read
front to back, with one encoding per value.

<!-- R-16-LAYOUT-12, structural -->
**Typed values at the interface; bytes for byte work.** A Brava-facing
API passes domain values, decoded and encoded through layouts, rather
than byte lists for the caller to dissect. `List(Byte)` (§2.6) is for
content that is opaque to the program — a file's or a message's
payload passed on unread — and for algorithms defined on bytes:
hashing, compression, cryptography, UTF-8. Parsing bytes already in
hand is ordinary, pure, verified Brava: `Layout.decode` (R-16-LAYOUT-11),
`Utf8.decode` (§17.30).

### 16.11.2 The three kinds of layout line

<!-- R-16-LAYOUT-3, normal -->
Every line of a layout body is exactly one of:

1. **a domain field** — places a field of the type (`speed: 5 bits`),
   1 to 128 bits wide (the widest integer storage, R-02-INT_RANGE-3);
   a bare field name means "use that field's type's own layout";
2. **a derived wire field** — a function of a domain field, written on
   the wire but never stored in the program: the element count of a
   `List` field, the encoded size of a field, the presence of an `@T`
   field, the tag of a union field (within a union's own layout, the
   tag and size of the union itself, and a line placing the selected
   variant's body);
3. **a wire constant** — fixed bits (magic numbers), reserved bits,
   alignment padding.

Derived fields are computed on encoding (a count is written from the
list's length) and, on decoding, read, used and discarded. The program
cannot let them drift out of step with the data, because they are not
in the program's data.

A wire constant and a peek are placed in their line's byte order, like
a field of the same width: under `little_endian`, `16 bits = 2` is the
bytes 2, 0, and decoding compares the bytes in that order.

Provisional surface (non-normative until the syntax review):

```brava
layout SensorFrame is big_endian
    direction:       3 bits
    speed:           5 bits
    count(readings): 8 bits
    readings:        16 bits each
end SensorFrame
```

| Construct | Provisional spelling | Meaning |
|---|---|---|
| Width | `speed: 5 bits` | Unsigned, stored directly (ranges, enumerations, `Boolean` = 1 bit) |
| Signed | `32 bits signed` | Two's complement (ranges admitting negatives) |
| Offset | `8 bits from -40` | Stored value = domain value − offset |
| Scale | `32 bits signed in 0.000_000_1` | Domain value = stored integer × unit, exact (`delta` types) |
| Enumeration / tag codes | `(North = 0, East = 2, …)` | Codes by declaration order unless listed |
| Element count, size, presence | `count(xs)`, `size(p): 16 bits in bytes`, `present(v): 1 bit` | Derived wire fields |
| Sentinel | `present(v): unless 0xFF` | A reserved stored value means absent |
| Peek | `peek 16 bits = 0x8100` | Inspect bits without consuming them |
| Repetition | `16 bits each`, `…, 10 times`, `…, to end`, `…, until 0xFFFF` | Element width and list extent |
| Variable-length integer | `varint 7 bits per byte` | Minimal encoding only |
| Constant, reserved, alignment | `8 bits = 0xB5`, `reserved 4 bits`, `align 8` | Wire constants |
| Byte and bit order | `is little_endian, lsb_first`; per-line `big_endian` | Layout default, line override |
| IEEE float | `x: 32 bits ieee` | The IEEE 754 bit pattern of a `digits` type; decoding rejects NaN, infinities, `-0.0` and values outside the type's range |
| Variant body | `variant` | Encodes the selected variant with its own layout |

Every word in the table except `layout` is contextual (R-01-CONTEXTUAL-1);
`from` and `in` are already reserved words and keep their reservation.

<!-- R-16-LAYOUT-13, normal -->
**List extents and sizes.** A `List` field's elements are placed one
after another; its extent decides where they stop:

- `count(xs): N bits` (or `varint`) — the count is written first, then
  that many elements;
- `N times` — exactly `N` elements; encoding a list of another length
  fails with `SizeMismatch`;
- `to end` — elements up to the end of the enclosing extent: the
  field's `size(...)` when it has one, else the end of the message (the
  Raw's bit length, or the last byte of a `List(Byte)`). Decoding reads
  elements while bits remain; an element cut off by the end is
  `Truncated`. In the byte form (`Layout.decode` over `List(Byte)`,
  `Layout.encode`) the message ends on a byte boundary, so a top-level
  `to end` list there has `W bits each` elements with `W` a multiple of
  8, and reads them through the final byte. A list of narrower or
  odd-width elements takes a `size(...)` or a count, or is decoded
  through `Hardware.Raw`, whose length is exact; a byte-form
  `Layout.decode` / `Layout.encode` of a layout with such an unsized
  `to end` list is `E_LAYOUT`;
- `until K` — elements up to a terminator: the stored bits `K` of one
  element width (`W bits each`), written after the last element on
  encoding and consumed, not kept, on decoding. `K` lies outside the
  elements' encoded domain (R-16-LAYOUT-4), so no element is mistaken
  for it; a message that ends before `K` is `Truncated`.

`size(p): N bits` gives the number of bits field `p` occupies, and
`size(p): N bits in bytes` the number of bytes. Encoding writes the size
of `p`'s encoding (a size that is not whole bytes under `in bytes` is
`SizeMismatch`; one that does not fit `N` bits is `CountTooLarge`).
Decoding bounds `p` to exactly that many bits: a `to end` list inside
`p` ends there, a `p` that decodes shorter or longer is `SizeMismatch`,
and a size reaching past the message end is `Truncated`.

### 16.11.3 Static checks

<!-- R-16-LAYOUT-4, robust, E_LAYOUT -->
The compiler rejects a layout (`E_LAYOUT`, naming the line and the
check) unless:

- every domain field is placed exactly once, and every derived field
  refers to a field of the type;
- every derived field precedes its subject, so decoding is single-pass;
- every width fits its domain after offset and scale (a `0..31` range
  needs 5 bits; an enumeration's codes, and a union's tags, are
  distinct and fit their width);
- every scale is exact: the unit is an exact multiple of the target
  `delta`, itself a power of ten (R-02-DELTA-1). A binary unit 2⁻ⁿ is an
  exact decimal of n places (2⁻³ = 0.125), so it qualifies for any
  `delta` of n or more places and is rejected for one of fewer;
- the bits are covered on every path through tags and presence, with
  no gaps or overlaps: an `@T` field placed with a width has a
  `present(v)` line, a `List` field placed with an element width has
  exactly one extent (a count, a repetition, `to end` or `until`), and
  each derived field is given once;
- every sentinel lies outside the encoded domain of the field whose
  bits it shares;
- every `ieee` field is 32 bits for a `digits` type of 1..6 digits and
  64 bits for 7..15.

<!-- R-16-LAYOUT-5, structural -->
The proof obligation is per construct, not per layout: each construct
has a stated inverse, and composition preserves it, so an accepted
layout satisfies R-16-LAYOUT-6 without a per-layout proof.

### 16.11.4 Guarantees

<!-- R-16-LAYOUT-6, normal -->
For every accepted layout of a type `T`:

1. `encode(v)` succeeds for every `v` whose list lengths and sizes fit
   their derived-field widths and satisfy every explicit extent. When every
   `List` in `T` is one of the bounded collection types (§17.1.5,
   R-17-BOUNDED-1) whose capacity fits its count or size field, **and** every
   inhabitant of the declared type satisfies the explicit extents (an `N times`
   list always has `N` elements; a `size(p) ... in bytes` value fills a whole
   number of bytes), `encode` is total and returns `Raw`; an `N times` extent over a
   bounded list that can hold another count, or a size that can leave a
   partial byte, makes `encode` return `Result(Raw, LayoutEncodeError)` with
   `SizeMismatch`; otherwise it returns `Result(Raw,
   LayoutEncodeError)`. Ordinary collections carry no capacity, so a
   layout never infers one from them.
2. `decode(T, encode(v)) = Ok(v)`.
3. If `decode(T, r) = Ok(v)` then `encode(v) = r`: encoding is
   canonical — reserved bits zero, minimal variable-length integers,
   no alternative representation.

### 16.11.5 Default layouts

<!-- R-16-LAYOUT-7, normal -->
A type without an explicit layout has one derived from its
declaration, in the manner of ASN.1's Packed Encoding Rules:

- bits are written most significant first, fields in declaration order
  (big-endian, the order of every network protocol), so one default layout
  means the same bytes on every platform;
- a range takes the minimal width holding its span, offset from
  `'first`; `Boolean` takes 1 bit;
- an exact decimal (`delta D a..b`) takes the minimal width holding its
  span `(b - a) / D` and stores `(v - a) / D`: offset from `'first` and
  scaled by its unit, exact (the Offset and Scale constructs). A stored
  code above the span is `OutOfRange` on decoding, as for a range;
- an IEEE-float type (`digits N a..b`) is its IEEE 754 bit pattern: 32 bits
  (binary32) for `N` in 1..6 and 64 bits (binary64) for 7..15
  (R-02-FLOAT-1). Stored values are finite, within `a..b`, and never
  `-0.0` (R-02-FLOAT-RANGE, R-02-FLOAT-ZERO-1), so `decode` rejects with
  `OutOfRange` every pattern that is a NaN, an infinity, `-0.0` or outside
  `a..b`; each accepted pattern is the encoding of exactly one value, and
  subnormals are values like any other (R-02-FLOAT-DENORMALS);
- an enumeration that is not a `code` enumeration takes the minimal width for
  its literal count, codes by declaration order (`Base`, four glyphs, packs
  into 2 bits); a `code` enumeration takes the minimal width holding its
  largest code and writes the member's number (`code (0x41, 0x100)` has two
  members and takes 9 bits), so `CodePoint`'s
  surrogate gap needs no listing (R-02-CODE-1); a subset of `CodePoint`
  (R-02-SUBSET-4) takes the width of its largest member's code the same
  way, so `AsciiChar` takes 7 bits (R-17-ASCII-7);
- a group encodes its fields in declaration order;
- a union encodes a minimal-width tag, codes by declaration order, then
  the variant;
- a `List` encodes its element count, then its elements; `@T` encodes a
  presence bit, then the value when present;
- `String` (a `List(CodePoint)`) encodes as UTF-8, its byte count
  then its bytes — the one default not derived element-wise. A
  `List` of a subset of `CodePoint` (an `Ascii`, `List(AsciiChar)`) is
  not a `String`: it is derived element-wise like every other `List`
  (R-17-ASCII-7). A general construct for a variable-width code is an open
  question.

A count in a default layout is a minimal variable-length integer (7
data bits per byte), so the default is a bijection for every length;
a bounded collection type of the certified profile uses instead the
minimal width for its capacity. A `BoundedString(N)` counts code points
but is written as bytes, so its count is the byte count, in the minimal width
for `4 * N` (a code point takes at most four UTF-8 bytes); `decode` rejects
bytes that are not valid UTF-8 or that hold more than `N` code points.
A type of a kind not listed here
(`Set`, `Map`, a class, a function value, a `Releasable`
type) has no default layout: `decode` or `encode` of it, or of a type
containing it, without an explicit layout is `E_LAYOUT`.
Brava-to-Brava data (files and messages between Brava programs) needs
no explicit layout; explicit layouts are for foreign formats.

### 16.11.6 The gateway boundary

<!-- R-16-LAYOUT-8, robust, E_USE_HARDWARE_OUTSIDE_GATEWAY -->
`Raw` and the `decode` / `encode` functions over it are members of
`Hardware` (§17.21), so they are usable only inside a gateway
(R-12-PRELUDE-5), and `Raw` cannot appear in a Brava-facing gateway
signature (R-16-HWTYPE-2, `E_HARDWARE_IN_SIGNATURE`). Data that
arrives as bits enters a program in this order:

1. the foreign source (device, socket, file) delivers bits to a gateway
   as `Hardware` values or `Raw`;
2. gateway code handles everything outside the layout model — framing,
   checksums and CRCs, stream state, seeking, pointer resolution;
3. `decode(T, raw)` turns one message's bits into a domain value, or a
   `LayoutDecodeError`;
4. the gateway returns the domain value; ordinary code never sees `Raw`.

```brava
function decode(of: type T, raw: Raw) return Result(T, LayoutDecodeError)
    require none
    ensure  none
function encode(value: T) return Raw     # or Result(Raw, LayoutEncodeError), R-16-LAYOUT-6
    require none
    ensure  none
```

<!-- R-16-LAYOUT-11, normal -->
**Layouts over bytes in ordinary code.** The `Layout` package (§17.32),
usable anywhere, decodes and encodes the same layouts over a
`List(Byte)`: `Layout.decode(T, bytes)` and
`Layout.encode(value)`. The message's bit string is padded with zero
bits to a whole number of bytes; `decode` rejects non-zero padding
(`ReservedNotZero`) and bytes beyond the message (`SizeMismatch`), so
the byte form is a bijection too (R-16-LAYOUT-6, with `List(Byte)` for
`Raw`). A gateway that receives a byte buffer may return it, and the
program decodes it where it needs the value — framing, checksums and
the other exclusions of R-16-LAYOUT-10 being ordinary code over bytes
when they are pure.

```brava
use Layout

function read_fix(payload: List(Byte)) return Result(Fix, LayoutDecodeError)
    require none
    ensure  none
is
    return Layout.decode(Fix, payload)
end read_fix
```

<!-- R-16-LAYOUT-9, normal -->
A decoding failure is a value, not a panic: `LayoutDecodeError`
reports the bit offset, the field path and the reason — constant
mismatch, non-zero reserved bits, out-of-range value, unknown code,
unknown tag, size mismatch, truncated input, non-minimal
variable-length integer. No §15.6 catalogue entry is added.

<!-- R-16-LAYOUT-10, structural -->
Deliberately outside layouts, each where determinism or sequential
reading stops: checksums, CRCs and MACs (computed code); compression
and encryption (computed code — the layout applies to the result);
cross-message state such as MIDI running status (a layout describes one
message); back-references such as DNS name compression (meaning lies
elsewhere; encoding not unique); random access such as a ZIP central
directory (seeking); non-unique encodings such as MIDI Note On with
velocity 0 (breaks reversibility — normalise in ordinary code). These
are gateway code.

## 16.12 Out-of-process service adapters

An out-of-process service adapter is Brava code that exposes a typed
service API and holds a *session* with a peer in another process. The
peer is either a *worker* the session launches or an existing service
the session connects to, locally or remotely. R-16-TRAP-7 governs every
session: a separate program image, operating-system transport, no
shared writable memory, hostile-input validation, and malformed
replies, timeouts and disconnects as ordinary failures, with an unknown
outcome kept distinct. The rules below add the invariants of a session.
Each one is stated so that a scripted peer can demonstrate a breach.

The public names, the registration surface, the wire encoding and the
multiplexing policy are settled by the qualification plan in the
[service gateway design](../rationale/34_service_gateways.md), which
also records the use cases. The library contract that carries these
invariants in types follows that qualification.

<!-- R-16-SVC-1, normal -->
**Provider selection and admission.** A package with separate slots
selects its adapter through the provider binding of §12.14, at build
time. The adapter takes launch or endpoint settings as Brava values at
run time; settings read from outside the program are hostile input
(§0.10). Before the first service operation of a session, the adapter
completes, in order, the peer identity and authentication the settings
require and the version check the protocol defines. A failure at either
step is an ordinary error, and the session sends no service request.
These rules bind a provider whose session crosses a process boundary.
A provider that serves the slot within the Brava process, such as a
scripted test provider, is an ordinary §12.14 provider.

<!-- R-16-SVC-2, normal -->
**Ownership and release.** A session implements `Releasable` (§15.4).
A launched session owns the worker process and its transport handles;
a connected session owns its transport handles. When acquisition fails
part way, each handle acquired so far is released exactly once.
Releasing a launched session closes the worker's input, waits for exit
until the shutdown deadline, then terminates the worker, and returns
only once the worker has been reaped. The session's ownership extends to
processes the worker itself starts when the launch requests containment
of the process tree (R-16-SVC-9).

<!-- R-16-SVC-3, normal -->
**Deadlines and bounds.** Every wait on the peer carries a finite
deadline: startup, each operation, each receive on a stream or
subscription, and shutdown. Expiry is an ordinary failure. Every queue
and buffer that holds peer-supplied data has a finite capacity, and so
does the count of outstanding requests. At capacity the session applies
backpressure or returns an ordinary failure. A policy that discards data
reports the resulting gap to the caller.

<!-- R-16-SVC-4, normal -->
**Outcomes.** The result of a service operation that sends a request
distinguishes three outcomes: the peer completed the request, the peer
rejected it without effect, or its outcome is unknown. A transport
observation alone (stream end, process exit, deadline expiry, partial
write) establishes rejection only when it precedes the first byte of the
request, and establishes completion never. The session re-sends a
request of unknown outcome only when the service protocol defines the
replay as safe, by an idempotency key, a status query or an equivalent
contract.

<!-- R-16-SVC-5, normal -->
**Session-scoped identifiers.** An identifier for a resource the peer
owns is opaque and carries the identity of its session. Each session
receives an identity distinct from every earlier session of the same
adapter in the same run, whatever numeric values the peer reuses. An
identifier presented to a session other than its own, or after its
session has ended, yields an ordinary error and sends nothing to the
peer. A later session restores state only through recovery operations
the service protocol defines.

<!-- R-16-SVC-6, normal -->
**Granted handles and environment.** A launched worker receives exactly
the handles the launch grants: its standard streams and each capability
the settings name. Every other handle of the Brava process is closed to
the worker at launch. The worker's environment is the one the settings
state; inheriting the Brava process's environment is itself a named
setting.

<!-- R-16-SVC-7, normal -->
**Full-duplex servicing.** While a launched session sends to the
worker, the worker's every output, diagnostics included, continues to
be read. A worker that fills any of its outputs therefore leaves the
session's own sends able to proceed; `Process` meets this by
construction (R-17-PROC-10). Diagnostic output beyond its bound is
either truncated, with the truncation reported, or fails the
operation; the adapter states which.

<!-- R-16-SVC-8, normal -->
**Decoding.** A decoder checks every peer-supplied length and count
against its bound before allocation or conversion. It produces the same
result for every partition of the same byte stream, down to one byte at
a time. A stream that ends part way through a message yields an
ordinary error and delivers no partial value.

<!-- R-16-SVC-9, normal -->
**Launch restrictions.** A launch restriction the settings request,
containment of the process tree among them, is in force before the
worker executes its first instruction. When the platform cannot enforce
a requested restriction, the launch fails with an ordinary error and
the worker is not started.

<!-- R-16-SVC-10, normal -->
**Cancellation.** A task cancelled while it holds a session unwinds
through its `with` block (§13.5), so the session's release
(R-16-SVC-2) runs. A request in flight at cancellation has an unknown
outcome (R-16-SVC-4). A wait in progress delivers the cancellation no
later than its deadline (R-16-SVC-3).

## 16.13 Kernel translation

A kernel (§11.13, §17.48) is translated to one WGSL compute module. The
translation is part of the trusted base, like code generation for the
CPU (R-17-KERNEL-11).

<!-- R-16-KERNEL-10, normal -->
**The module.** `Kernel.wgsl(s)` is one WGSL module with:

- `@group(0) @binding(0) var<storage, read> input: array<u32>`: the
  words of R-17-KERNEL-9 (the input, then the constant tables);
- `@group(0) @binding(1) var output: texture_storage_2d<rgba8uint,
  write>`: the frame;
- `@group(0) @binding(2 + i) var tex_<i>: texture_2d<u32>`: texture
  `i` (the `i`-th `Raster` member of the input, from 0, in declaration
  order) holding `rgba8uint` texels, read only with `textureLoad` (never
  sampled: sampling converts to floating point);
- a compute entry point `brava_main` with `@workgroup_size(8, 8)` that
  maps the invocation `(x, y)` to `PixelPoint(column = x + 1, row = y +
  1)`, returns for points outside `textureDimensions(output)`, and
  stores the kernel's pixel as `vec4<u32>(red, green, blue, alpha)`;
- one WGSL function per Brava function reached (`k_<name>`), a struct
  per group (`S_<Name>`) and union (`U_<Name>`, its variant ordinal in
  `tag`), and helpers (`brava_quotient`, `brava_remainder`, the
  texel readers).

Integer, enumeration and `delta` values are `i32` bits, read unsigned
where R-11-KERNEL-5 placed them in `0 .. 2^32 - 1`; a `Boolean` is
`bool`; a `BoundedList` is the index of its count word in `input`.
Range checks, index checks and divisor checks are not emitted: each
was proven when the unit was accepted, so on the GPU, as on the CPU,
they cannot fail. Euclidean `quotient` and `remainder` are emitted as
WGSL functions correcting truncating division, unless both operands are
proven non-negative and the divisor positive.

A host dispatches the module with `ceil(width / 8) x ceil(height / 8)`
workgroups for an output texture of the frame's extent, the words of
`Kernel.words(b)` in a storage buffer and the rasters of
`Kernel.textures(b)` as `rgba8uint` textures, then reads the output
texture's bytes row by row as the raster's RGBA bytes (`Image.from_rgba`).
