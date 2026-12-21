# Debugging Brava

Install the private VSIX from **Extensions: Install from VSIX** in
VS Code or VSCodium.

Build the Brava checkout with `build.bat` on Windows or `bash build.sh`
on Linux. Set `brava.toolchainRoot` to the checkout directory. The
extension runs the Brava debug build wrapper with `-g -O0` and launches
LLVM's `lldb-dap`.

Set `brava.debugger.adapter` if LLVM is installed outside
`C:\Program Files\LLVM\bin` on Windows or if `lldb-dap` is outside
`PATH` on Linux. The adapter and its Python runtime must match.
Use the tested LLVM 23.1.7 adapter on Windows. The tested Linux adapter
is LLVM 22.1.3, whose binaries use Python 3.11. Set
`brava.debugger.pythonHome` to that installation if LLVM needs help
finding it. The extension passes this setting to the adapter process.
It also recognises the per-user `brava-debug` Python install used by the
toolchain checks.
When the tested LLVM 23.1.7 bundle is installed under
`%LOCALAPPDATA%\brava-debug\llvm-23.1.7-msi\LLVM\bin`, Brava selects
it automatically. These settings affect only the debugger process.
On Windows, Brava checks the selected LLVM adapter's Python DLL imports
before starting it when `llvm-readobj` is available. A missing DLL is
reported in the editor. An adapter launched by another application needs
the same Python runtime in that application's launch environment.

To use CodeLLDB, install the `vadimcn.vscode-lldb` extension and set
`brava.debugger.backend` to `codelldb`. For a standalone CodeLLDB bundle,
set `brava.debugger.adapter` to its `adapter/codelldb` executable
(`codelldb.exe` on Windows). CodeLLDB uses its bundled Python runtime.

An example `.vscode/launch.json` follows.

```json
{
  "version": "0.2.0",
  "configurations": [{
    "name": "Debug Brava",
    "type": "brava",
    "request": "launch",
    "source": "${file}",
    "cwd": "${workspaceFolder}",
    "args": [],
    "env": {}
  }]
}
```

Set `source` to a Brava program file or package directory. To launch an
existing executable, use `program` in place of `source`. To attach to a
running executable, use `"request": "attach"` with its numeric `pid`
and, where needed, the executable path in `program`.

Set source breakpoints in the editor. At a stop, inspect the Variables
and Call Stack panes. Enter a Brava expression in Watch or the Debug
Console. The compiler checks the expression in the frame's source
scope. The debugger reads the resulting plan using LLDB. The current
evaluator handles local reads, supported record fields, integer
arithmetic, Boolean operations, comparisons, integer range membership
such as `value in 1..10`, and supported one-based sequence subscripts.
It can also read `count` and `is_empty` for Lists, Sets, Maps, and Strings.
Use `values.first()` and `values.last()` on a supported List, including a
scalar BoundedList. Reading either endpoint of an empty List reports the
nonempty precondition.
A `PriorityQueue` or `BoundedPriorityQueue` of scalar elements supports
`count`, `is_empty` and `peek` watches. Peeking at an empty queue reports
the `peek` precondition. These watches only read the queue.
Stored integer ranges support membership, `'first` and `'last`. Map
subscripts support string and word-sized discrete keys.

Any other expression that only reads the program is computed by the
compiler's constant evaluator, the one that folds package constants,
over the values the debugger reads for the locals it names. This covers
calls of pure functions, Core queries such as `contains`, `get`, `abs`,
`min` and `max`, `T'try(x)`, conversions, record and collection
constructors, and `digits` and `delta` arithmetic. The result prints as
Brava's formatter prints it, and an operation that would panic in the
program reports the same panic, such as `RangeOverflow` for
`Byte(300)`. A call with a `mutable` argument, or of an impure function,
is rejected with `E_DEBUG_EXPRESSION`: watches never change the program.
Each such watch runs the compiler, so it takes a moment, and it reads at
most 65536 elements from the frame. A union local is read through its
variant's fields inside the active `when` arm.

Package constants appear in Variables under the program's globals with
their declared type and value: scalars, `digits` and `delta` values,
128-bit ranges, range values, Options, Strings, Lists, Sets, Maps and
records, whether or not the program reads them.

Use `value?` to watch Option presence. In a `when` arm, a watch can read
the active variant's fields when the subject has no assignments or
mutable loans in the function.
A typed panic arm also exposes its payload fields and the captured
`PanicInfo` fields, such as `info.source` and `info.line`, when those
bindings are available in the frame.

A generator produces its elements one at a time as the loop asks for
them. With breakpoints in the generator body and in the loop that reads
it, the stops alternate: the producer's frame with the consumer below it
in Call Stack, then the consumer. Generators that the compiler cannot
lower this way, which section 11.8.5 of the specification lists, run to
completion before the loop starts.

Expand a List, Set or Map in Variables to inspect its elements. Lists
start at index 1 and Maps label their children by key. In LLDB, use
`frame variable --ptr-depth 1` to expand these values.

Add a source breakpoint condition using a Brava Boolean expression.
For a logpoint, enter a message such as `value = {value}` or a Brava
format string. The compiler checks the condition or log message when
the breakpoint is set.

Enable **Brava panics** in the Breakpoints pane. Use `brava panic` in
the Debug Console to show the last observed raise. The editor selects
the raising Brava frame. In LLDB directly,
import the installed `brava_lldb` directory with `command script import`,
then use `brava panic-stop on`, `brava panic` or `brava print <expr>`.

Run `brava tasks` at a stop to list tasks and their scheduler states.
`brava tasks stacks` shows saved Linux x86-64 frames and the most recent
fiber suspension captured by the Windows DWARF runtime. Expand a
suspended Brava task in **Call Stack** to navigate to those source frames.
Select the stopped OS thread for watches and execution controls.

In standalone LLDB on Linux and Windows x86-64, run
`brava task-threads` after loading the plugin and before launching or
attaching. With a current DWARF runtime, `thread list` and
`thread backtrace all` include suspended Brava tasks alongside OS
threads. Select an OS thread for stepping and live edits.

`bravac --debug-check-assignment="value = 7" --debug-line 8 --debug-column 1 probe.brava`
checks an assignment against the source scope and emits a dry-run plan.
The plan describes the target and value without changing a process.

Set `"debugMode": true` in a Brava launch configuration to request a
check-preserving build. In a supported program, edit a scalar local in
Variables, use Set Expression, or enter `brava set value = value + 1`
in the Debug Console. In LLDB, build with `bravac --debug-mode` and use
the same `brava set` command.

Live edits cover `Boolean`, `Byte`, enumeration and integer-subrange
locals in compiler-qualified standalone programs. Enter an enumeration
member by name, such as `brava set current = Colour.Blue`. The debugger
needs the same source used to build the executable. It checks the new
value against the binding's declared type and bounds.

Scalar locals of every other kind take a whole-value edit with the same
checks. `CodePoint` and glyph-subset locals take a glyph such as
`brava set letter = "z"`; a value in an excluded glyph or a surrogate is
reported as outside the type. Ranges stored as the unsigned 64-bit word
or the 128-bit word take an integer within their declared bounds. A
`digits` local takes a decimal literal or a live local of its type: the
debugger rounds the literal once to the type's binary format, as a
source binding does, and checks the rounded value against the declared
range. A `delta` local takes a literal that is an exact multiple of its
delta, and a value off the grid reports `E_CONVERSION_INEXACT`.

For a qualified String List, Set or Map, use an existing String local
as the edit value or lookup key. Enter `brava set names[2] = replacement`,
`brava set tags = add(tags, replacement)` or
`brava set entries[key] = replacement`. A Map with scalar keys and
String values also supports removal by its scalar key. Existing aliases
keep their original entries.

Qualified scalar `BoundedSet` and `BoundedMap` locals accept
membership changes and keyed assignments within their declared
capacity. At capacity, edits can replace an existing entry or remove
one before adding another.

A `BoundedList`, `BoundedSet` or `BoundedMap` of Strings, records or
nested collections takes the same edits as its ordinary counterpart.
An edit that would grow it past its declared capacity reports
`The BoundedList is at its capacity of N elements.` (or `entries` for
a Set or Map) and changes nothing; adding an existing Set element or
replacing the value of an existing key always fits.

A qualified `PriorityQueue` of scalar elements accepts
`brava set queue = enqueue(queue, 4)` and replacement by another live
queue of the same type. Existing aliases keep their original queue.
An edit that empties a queue does not bypass `peek`: the next `peek`
reports its precondition. A qualified `BoundedPriorityQueue` of scalar
elements accepts the same `enqueue` edit within its capacity, whether the
queue lives in its frame block or on the heap. `brava set taken =
dequeue(mutable queue)` removes the front element of a `mutable` queue
local of either kind and stores it in a local of the element type. An
empty queue reports the `dequeue` precondition and nothing changes.

Programs can also call helpers with scalar parameters and results.
Their `require` and `ensure` clauses stay active after the prover
discharges them, so an edit that breaks a clause raises at the call or
the return.

At the top frame of a qualified helper, edit a mutable scalar parameter
or a field of a loaned concrete record. The caller observes an accepted
edit. Qualified helpers also keep their preconditions and postconditions
active, including `'old` snapshots of scalar parameters and of fields
of loaned records, reached through nested qualified records. A snapshot
field can be a scalar, a String, an ordinary List, Set or Map, an
inline scalar Option, a boxed union or an optional record. The debug
build copies Strings and collections at entry, so an edit through the
loan leaves the snapshot intact. Loan clauses can test Option presence,
compare Strings and call `count` and `is_empty`.
Enable **Brava panics** to stop when a
later contract check fails.

Qualified pointer-backed Options, including Options of ordinary
collections, accept `NONE` or a live local of the payload type. A
qualified loop invariant runs again after a presence edit, including
an invariant that reads a record field or a List position.
Guarded heap builds include unoptimized runtime debug information so
the debugger can display the panic message and the Brava source frame.

Edit a qualified inline scalar Option with `brava set current = 9` or
`brava set current = NONE`. If execution later tries to read a payload
through an earlier guard, an absent value raises a Brava panic at the read.
For a qualified Option holding a heap-owned group or union, clear it with
`brava set current = NONE` or fill it from a live local of the same
payload type with `brava set current = saved`. Edit while the Option's
owner is live. Clearing a union after a presence guard also invalidates
an upcoming case dispatch that relies on that guard.

For a qualified List of supported scalars, use `brava set values[2] = 9`
or `brava set values = append(values, 9)`. Remove an element with
`brava set values = remove(values, 2)`. The index is one-based.
The runtime creates the edited List and updates the local after success.
In a compiler-qualified direct generator loop, editing the List before
the loop changes what the generator receives. The generator's precondition
checks the edited List when the loop begins.
Other holders keep their original List. The local must still own its
storage at the stop.
Whole-value replacement from a live same-type local works for every
counted value whose type the debug build knows in full: Strings,
ordinary Lists, Sets and Maps of any qualified element type, including
nested collections such as `List(List(Byte))` or
`Map(String, Set(Byte))`, PriorityQueues, records and unions. The edit
takes a reference to the source and releases the value it replaces, so
the heap stays balanced and other holders keep their values.

Use the same List operations when the element is a qualified record or
boxed union. Supply a live local of the declared element type, for
example `brava set readings[2] = saved` or
`brava set readings = append(readings, saved)`. An ordinary Map with a
qualified record or boxed union value accepts `brava set readings[key] = saved`.
The collection retains its new entries and other holders keep their
existing snapshots.

A qualified Set of comparable records accepts `brava set items = add(items, saved)`
or `brava set items = remove(items, saved)`. Brava uses the record's
declared equality and order, so a separate equal record can remove an entry.
A qualified Map with comparable record keys accepts `brava set entries[key] = 9`
and `brava set entries = remove(entries, key)`. Use a live key of the
declared type. The debugger can also watch `entries[key]` for keys with
supported comparison fields.

For a qualified scalar BoundedList in a frame or above the frame storage
limit, indexed assignment, `append`, and `remove` enforce the declared
capacity and preserve other holders' snapshots. For a
qualified scalar Set, use `brava set items = add(items, 9)` or
`brava set items = remove(items, 9)`. On a Map with scalar keys and
values, `brava set scores[3] = 9` inserts or replaces that key, and
`brava set scores = remove(scores, 3)` removes it. These operations
preserve other holders' snapshots.

Edit a field of a qualified group directly with
`brava set reading.levels = saved_levels`. A counted field takes a live
local of its declared type. Supported fields include scalar Lists and
qualified groups and unions. Edit a nested record path with
`brava set current.value.levels = saved_levels`. Copy with changes also
works, for example `brava set point = Point(from point, x = 9)`. Other
holders keep the original record.
For a group with an invariant, the debug build checks the invariant
inside the field writer and the whole-value writer, by calling the
group's compiled invariant on the edited record. Every invariant form
applies: quantifiers, Option presence, `case` selections and helper
functions. An edit that would break the invariant reports
`The edit would violate the group invariant.` and the program keeps the
original value. An invariant predicate, and every helper it calls,
reads the value under test, so its frame is read-only:
`E_DEBUG_PREDICATE` names the frame that holds the value to edit.

Replace an entire qualified group or union from a live same-type local
with `brava set current = saved`. This includes nested and concrete
generic groups, recursive tagged unions, member-type unions, and
`Result` instances holding counted values. For a qualified flat union,
assign a nullary variant or construct one with a scalar payload, such
as `brava set message = Data(9)`. Inside a matching `when` arm, edit
an eligible payload field of a concrete tagged union with
`brava set current.reading = saved` or a nested record field with
`brava set current.reading.levels = saved_levels`. The edit checks that
the expected variant is still active before rebuilding it.
A payload read guarded by an earlier
case arm raises a Brava panic if the debugger changed the active variant,
including a member in an enclosing union.
Changes to presence or variant tags require a program qualified for
refinement checks.

Edits change values. A value that carries a runtime identity keeps the
identity its program gave it, so the debugger reports
`E_DEBUG_RUNTIME_IDENTITY` for an edit that would replace one: a
`Releasable` resource (one owner releases it), a `Task` or `TaskScope`
handle (the scheduler owns the task), a `Channel` endpoint (the runtime
links the tasks), an `Iterable` (a producer suspended at a position)
and a function reference (it selects compiled code). The rule covers
these identities inside records, unions and collections too.

A debug build qualifies a program for live edits when every construct
it compiles keeps its checks after an edit. When a construct falls
outside that set, the executable runs and debugs normally and each
edit reports `This executable takes no live edits. Its debug build
cannot keep every check after an edit at line N: ...`, naming the first
such construct.
