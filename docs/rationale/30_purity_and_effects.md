# 30. Purity and effects

*Design note. Its first version proposed three classes of function (pure,
deterministic, impure); a revision placed tasks and channels outside Core
and withdrew the middle class. This text states the final answer; section
5 keeps what the middle class offered, and section 9 summarises the
history. The normative text is §0.2 of [spec chapter 00](../spec/00_general.md)
and §13.0 of [spec chapter 13](../spec/13_concurrency.md). The compiler
already computes the two classes this note decides.*


## 1. The question and the answer in brief

The specification defined purity one way and computed it another.
R-00-PURITY-2 said "purity means determinism: a pure function always
produces the same output for the same inputs". R-00-PURITY-1 computes
something stricter: a function is impure as soon as it reaches a gateway
function or an `is separate` slot, whether that leaf brings information in
or only sends it out. A program that writes "Hello, world" to the console
met the definition and failed the analysis.

The analysis is the one every rule of the language relies on, so the
definition is corrected to match it. Brava has two classes of function:

| Class | Definition | Who relies on it |
|---|---|---|
| **pure** | The outcome is determined by the arguments, and a call leaves behind its outcome alone | The compiler and the prover: parallel chains, compile-time evaluation, contracts, call facts, keys |
| **impure** | The function reaches beyond its arguments: it takes information from outside the program, or a call leaves something behind besides its outcome, or both | The reviewer: these are the calls through which the program touches the world |

Hello world is impure, and the word says that it reaches the outside
world. One observation about it stays true and is stated once,
in prose: a single-task program that only writes behaves the same on every
run, because what a program does follows from its entry arguments and from
the values its impure leaves return to it (rationale 27, T3).

Two further decisions complete the picture. Tasks and
channels are gateways, so Core is single-task and every Core function is
pure (section 6). The pure set stays exactly as it is, so every rule that
says "must be pure" keeps its meaning and its diagnostics, and the
compiler, the library and the formal core stand as they are.


## 2. Facts checked first

Five facts were checked before anything was decided.

**The parallel gate (R-09-QUERY-8, -14 to -17, R-00-PERF-2).** A chain may
run in parallel only if every operation in it is pure, functions passed as
arguments included. The rules need all of purity: results indistinguishable
from the sequential meaning (-8), work past `take` / `first` / `any` / `all`
thrown away with its panics (-15), the earliest panic in order delivered
(-16), and `AllocationFailure` / `StackExhausted` as the one permitted
difference (-17). R-09-QUERY-14 already speaks of effects: a chain that
reaches an impure function "runs sequentially, so its effects occur in
sequential order". The gate is specified ahead of the back end: the lowerer
has one sequential path for chains (`lower/query.go`) and leaves purity to
the checker.

**Function types (R-11-FNTYPE-1 to -5, R-06-ITER-EFFECT-1).** A function
type states `[impure] [panics …]` after its return type; omitted, it is pure
and `panics none`. The effects are checked where the value is created (pure
fits `impure`, a smaller panic set a larger); a call through a parameter
takes the effects of the function passed, any other call the declared ones.
`Iterable(T)` and `Iterator(T)` carry effects the same way.

**`say`.** The debugging builtin stands outside the classification, by
design: `check/universe.go` keeps it out of `impureNames` and of every rule,
the compile-time evaluator treats it as the identity and the Featherweight
translation erases it. It is a compiler aid, and section 10 proposes that it
stays one.

**Panics and failure at gateways.** A foreign failure is the fatal
`ForeignFault` (R-16-TRAP-6), and `errno`-style failures are ordinary
values (R-16-TRAP-5). A slot states its panic set in a mandatory clause
(R-11-SEPARATE-3). The four `Io` output functions return nothing and state
no panic; `standard_source/Io/io.brava` says "Output functions never
fail", and the runtime agrees: `text_write` (`Runtime/strings.brava`)
calls `Kernel32.write_file` as a statement and goes on. `File`'s writes
return `Result(ByteCount, FileError)`.

**Where the compiler uses purity.** In the checker: `computePurity`
(`check/purity.go`, leaves in `check/effects.go`), then
`checkKeyImpure`, `checkDiscardedPureCalls`, `checkRequirePurity` and
`checkConstInitPurity`, the compile-time evaluator's gate
(`cte_interpreter.go`), the compile-time parser rule
(`rule_parse_build.go`), and the function-type and iterable-type fits. In
the proof layer: the pure set (`prove/pure.go`, Lean `PureSet`,
`PureCall.pure_det`), which makes a call of a pure function on variables an
atom of the linear facts, and the quantifier translation
(`core/proof_quant.go`). In the interface: `Pure` per function
(`pkg/pkg.go`) and `proof_pure`. Two details of the checker's leaf set
matter below: `send`, `receive`, `Task` and `Channel` are impure leaves
there, and so are all seven `Io` functions.

One further fact came out of the reading. The formal core models a
program's standard output as "the log of its output gateway calls"
(rationale 27), and the reference run answers every `Io.print_line` step
with the same value, so the oracle has a choice only at the other gateway
steps. T3 reads "given the values gateway calls return, a program's outcome
is fixed"; for a program whose only gateway steps are writes, that premise
is empty. The reproducibility of hello world is therefore a theorem about
the program, already in hand.


## 3. What purity is used for

The first question asks for every use and the half of purity each needs.
"Input-free" means the outcome depends on the arguments alone; "effect-free"
means a call may be repeated, moved or dropped unseen.

| # | Use | Rule | Needs |
|---|---|---|---|
| 1 | Parallel execution of a query chain | R-09-QUERY-14, R-00-PERF-2 | Both. An input read at another moment yields another value; an effect made in another order is another program; speculation (-15) needs calls that can be dropped |
| 2 | Compile-time evaluation: package constants, compile-time parsers, constructors of constants | R-12-CONST-2, §12.9, §17.22, T6 | Both. The compile-time world is another world, and an effect made by the compiler is made in the wrong place and the wrong number of times |
| 3 | Contract conditions: `require`, `ensure`, loop `invariant`, group `invariant` | R-11-REQUIRE-4, R-11-ENSURE-1, R-10-INVARIANT-2, R-04-INV-1 | Both. The caller proves the fact and the callee assumes it, so it must be one fact at both places; a proven check may be omitted where the omission is unobservable (R-00-VERIFY-10) |
| 4 | Call atoms of the proof layer: `f(x)` at two places is one value | R-00-VERIFY-7, Lean `PureCall.pure_det` | Both, as proven: a pure call takes no oracle step and leaves the gateway log as it was |
| 5 | Quantifier bodies read as one Boolean fact | R-09-QUANT-1, -4 | Both |
| 6 | Key projections (`equality_key`, `order_key`) | R-06-HASH-8 | Both, and `panics none`: `==` and `<` are called as often as a container wishes |
| 7 | `to_string` of a `Formattable` | §6 | Both: the formatter is called by f-strings and by panic delivery |
| 8 | Re-evaluated pipelines are idempotent | R-09-QUERY-5 | Both |
| 9 | Reordering, memoising, offloading | rationale 01 §1 | Both |
| 10 | A discarded result is a mistake | R-11-DISCARD-2 | Effect-free. A discarded clock reading is as idle as a discarded sum |
| 11 | Function and iterable types; the interface record | R-11-FNTYPE-1, R-06-ITER-EFFECT-1, R-12-MULTIFILE-9 | Carriers: they transport the property the consumer needs |
| 12 | Reproducible runs: T3, "testability without mocking" (§0.2.1), the `#@expect-stdout` fixtures | — | Input-free. A statement about a whole program |

Uses 1 to 11 are the compiler's and the prover's, and each needs purity as
the analysis computes it today. Use 12 is the only one stated about
programs, and it needs input-freedom alone. R-00-PURITY-2's old sentence
belonged to use 12; R-00-PURITY-1's analysis belongs to uses 1 to 11.


## 4. The decision: two classes

### 4.1 Three shapes

The second question offers the shapes. Tested against section 3:

- *One property, redefined as determinism.* A function that prints would
  be pure. It would then be admitted to a parallel chain, a constant's
  initialiser, a `require` and a key projection, where its line would
  appear in any order, at compile time, zero times or forty. Uses 1 to 9
  each need the stricter property.
- *Two properties on a ladder.* Purity keeps uses 1 to 11; a second,
  computed class carries use 12. This was the note's first recommendation,
  and section 5 records why it was withdrawn.
- *One property, with the definition corrected to match the analysis.*
  The smallest edit. Uses 1 to 11 are served by the rule they already
  cite, and use 12 is served by T3, which holds of every program.

The third shape is the decision. Its strength is that the class of a
function is read off the call graph with nothing taken on trust: a function
is impure exactly when it reaches a leaf, and the leaves are a closed list.

### 4.2 Rule text

The rule text, as it stands in [spec chapter 00](../spec/00_general.md) §0.2:

**R-00-PURITY-2. What purity is.** The *outcome* of a call is the value it
returns or the panic it raises, together with the new values of its
`mutable` arguments, which belong to the caller's frame. A function is
**pure** when its outcome is determined by the values of its arguments and
a call leaves behind its outcome alone. Every other function is **impure**:
it reaches beyond its arguments. It takes information from outside the
program (the operating system, a device, a clock, entropy, the environment,
another process, the schedule), or a call leaves something behind besides
its outcome (a write to the outside world, a message on a channel, a task
started, a change of task-current state), or both.

**R-00-PURITY-1. The analysis.** The compiler computes purity over the
call graph. The impure leaves:

| Impure leaf | Stated at |
|---|---|
| A gateway function (§16) | R-16-PURITY-1 |
| An `is separate` function (§11.1.3) | R-00-PURITY-3 |
| The task and channel operations of §13 | R-13-DET-2 |
| Registering and releasing a panic sink, and every other operation on task-current state (§13.2.5) | R-15-REG-13 |
| `respond`, and `send` and `receive` on a callback (§16.4) | R-16-CB-9, R-16-CB-10 |
| Reading `utc_microseconds` or `stack` of a `PanicInfo` | R-15-INFO-3 |

A call through a function value, and the advance of an `Iterable`, have the
purity their type declares. Any function that transitively reaches an
impure leaf is impure, and every other function is pure.

**R-00-PURITY-4. The leaves are complete.** Packages declare constants
only, so the only state a function could depend on besides its arguments
is the state the runtime keeps for its task, and that state is reached only
through the operations in the table.

**R-00-PURITY-7. Capacity stands outside purity.** `StackExhausted`
and `AllocationFailure` belong to every call, and a function keeps its
purity whatever storage it uses. The statement that a pure function's
outcome is determined by its arguments holds for a given capacity, which is
why a parallel chain may differ from the sequential one in these two panics
alone (R-09-QUERY-17).

**§0.2.1, closing paragraph. Impure programs and reproducible runs.** For a
given capacity, the outcome and the writes of a single-task program follow
from its entry arguments and from the values its impure leaves return to
it. A program that only writes therefore behaves the same on every run, and
a test may compare its output with what was expected.

### 4.3 Three programs

| Program | Class of `main` | What holds of it |
|---|---|---|
| Computes a sum and returns | pure | Same outcome wherever and whenever it is called |
| Prints "Hello, world" | impure | Same writes on every run (T3 with an empty premise) |
| Prints the time | impure | Same writes for the same clock readings (T3) |

The second and third rows share a class and differ in the premise of T3.
The reader sees which row a program is in from the gateway functions it
reaches: the reachability report traces every symbol of the executable to
its source unit (R-14-REACH-3), so they are listed there by name.


## 5. The middle class, proposed and withdrawn

The first version of this note gave use 12 a class of its own:
*deterministic*, for a function that has effects and takes no input. A
gateway function or a slot would state `deterministic` where its author
vouched that it only sends, function types would carry the word, and the
analysis would compute the greatest class among the leaves a function
reaches. It was adopted for a day and then withdrawn.

**What it offered.**

1. A rule behind tests that compare output: R-00-DET-1, "a program whose
   `main` is deterministic produces the same result, the same panics and
   the same writes".
2. A smaller oracle: T3 stated without a premise for a whole class.
3. A statement for the reviewer of generated code: "this function takes no
   input".
4. A function type for a callback that may write and reads nothing.
5. Core's invariant, at a time when Core held tasks and channels: "Core is
   deterministic, and pure except the task and channel operations".

**Why two classes serve better.**

- *Every rule asks for purity.* Section 3 has eleven uses that gate
  something, and each needs the pure set. The middle class would be a
  guarantee and a label, with the fit of its own word as its only check.
- *The leaf rule stays a fact of the call graph.* Each `deterministic` on
  a gateway function would be a claim by the gateway's author, reviewed
  and taken as given (a fourth item in the trust premise, R-16-TRUST-1).
  With two classes the premise keeps its three items, and "reaches a
  gateway" is all the analysis needs to know.
- *Its structural use left with the tasks.* Once tasks and channels are
  gateways (section 6), Core is pure, and the invariant of item 5 is the
  plain one.
- *The reviewer has the precise answer already.* The reachability report
  shows every gateway function in the executable; "writes to the console
  and reads nothing" is visible there function by function.
- *The pure style covers the same ground.* A function computes its lines
  as a value and `main` writes them: the computation is pure and proven,
  and the writing is one call.
- *Its members were few.* Console writes, the entry arguments, sink
  registration, callback replies and one `Clock` slot.

**What the withdrawal leaves in place.** The property itself: a
single-task program that only writes is reproducible, by T3. The
`#@expect-stdout` fixtures rest on that theorem. The
ladder remains available to a later version, since it divides the impure
set and leaves the pure set as it is.

Withdrawn with the class: the word `deterministic` and its diagnostic, the
third word in function types, the rules R-00-DET-1 to -3, R-16-EFFECT-1,
R-17-IO-6 and R-17-ARGS-6, and the grammar production `fn_type_class`.
None of them reached the published specification.


## 6. Tasks and channels stand outside Core

**The decision.** `Task` and `Channel` join `Concurrent` on the
gateway side of the library. Every task and channel operation is an impure
leaf, which is how the checker has them. Core is single-task.

**The reasoning.** The test for Core is that everything in it
is determined by the program itself. A program with tasks receives the
schedule, and the schedule reaches it through panics at three places:

1. *Cancellation is a panic at a point the schedule picks.* A scope's
   release ends every child still running, on normal exit as on a panic
   (R-13-SCOPE-3), by injecting `TaskCancelled` at the child's next safe
   point (R-13-KILL-1). The child may catch it and do last-rites work
   (R-13-KILL-4), and its `with` releases and its sink walk run. Whether a
   child was cancelled, and where, is the schedule's choice.
2. *A child's own panic runs the sinks in the child.* The child holds a
   snapshot of its parent's sinks (R-13-TCS-3) and its panic walks them
   before any `join` (R-15-TERM-1). Whether that walk comes before a
   cancellation is the schedule's choice.
3. *Capacity.* In one task, for a given capacity, `AllocationFailure`
   strikes at the same point on every run. With two tasks, the one that
   meets it depends on the interleaving, and a program that catches the
   panic goes on differently.

Four arguments for keeping tasks in Core were weighed:

- *The values are the same on every schedule.* This is Kahn's result for
  networks of single-holder channels, and it holds of runs with enough
  memory in which every task runs to its end. Core's promise covers the
  panics as well.
- *The first two places can be closed by rule* (a scope that waits for its
  children, a child's panic delivered at `join` alone). R-13-SCOPE-5 and
  R-13-SCOPE-6 are earlier rules of this kind, each written after a
  defect was found. A single-task Core holds the property by
  construction, since one task has one order of execution.
- *Fork and join over pure functions is invisible.* It is parallel
  evaluation of pure code, which Core offers through query chains
  (R-09-QUERY-8) with `Task` left out of the picture.
- *The language could define the schedule.* Tasks would then be coroutines
  on one thread, and the use of several cores would go with them.

**What follows.**

- `Task`, `Channel` and `Concurrent` are packages in `standard_source`
  that bind the runtime with `is external`. A gateway is the unit where
  `is external` is legal (R-16-EXT-1), so as gateways they stand under the
  general rule, and the "compiler-provided" status the tier text gave the
  task and channel operations (R-00-TIER-4) is theirs to give up.
- "Every Core function is pure" holds, subject to the check listed in
  section 10, item 4.
- The compiler keeps the checks that make tasks safe: sendability,
  single-owner channel ends, scope lifetimes (§13.1.1, R-13-DET-3,
  R-13-SCOPE-6). They are safety rules, and they stand whatever the tier
  of the package.
- A multi-task program that computes the same on every schedule is classed
  impure with the rest. The class is sound, and the program's author may
  say more in a contract.

**Where the specification says it.**

| Where | What it states |
|---|---|
| §13.0, R-13-DET-1 | All three packages are gateway tier; the section, "Concurrency and Core", states that Core is single-task |
| R-13-DET-2, -3, -4, -7 | The ways the schedule reaches a program; the isolation of tasks, the ownership of ends and the defined outcomes (`ChannelClosed`, `Deadlock`) |
| R-13-DET-5, -6 | The three package names and the two families of ends; "single-holder" names the ends of `Channel`; the spellings are provisional (section 10) |
| R-00-TIER-2, -4 | A program of Core-tier units runs as one task; the task and channel operations are not compiler-provided operations. "Every Core function is pure" waits for the placement of task-current state (section 10) |
| Chapters 15 and 17 | The wording for the ends; the tier of `Task` and `Channel` |


## 7. The eight questions

1. **What the compiler uses purity for.** Section 3.
2. **Two properties or one.** One, with its definition corrected
   (section 4).
3. **Telling a read from a write.** Every gateway function and every slot
   is an impure leaf, whichever way information flows, so the language
   draws one line: inside the program or beyond it. The slot of a consumer
   that only writes is impure like `Clock`'s.
4. **A write the world refuses.** With one class for all gateway
   functions the question leaves the purity rules. The console writes
   return once the write is issued, as the library has them; `File`'s
   writes return a `Result`. A console write that reports, and the
   console's shape, are decisions for a later redesign of `Io`.
5. **Concurrent writes.** A program with tasks is impure and its
   guarantees are those of §13. A single-task program makes its writes in
   program order, one sequence.
6. **Is the guarantee worth having.** It is true and it is stated
   (§0.2.1): a program that only writes is reproducible. It rests on T3
   and needs no class of its own (section 5).
7. **Function types, interface records, the prover, the report.** As they
   are. The migration cost is the wording of section 8.
8. **Core.** Every Core function is pure. Allocation is pure, capacity
   standing outside purity (R-00-PURITY-7). The task and channel
   operations are gateway functions.


## 8. Where it stands

**The specification.**

| Chapter | Rules |
|---|---|
| [00](../spec/00_general.md) | R-00-PURITY-2 (definition by outcome, at the head of §0.2), R-00-PURITY-1 (one table of the impure leaves), R-00-PURITY-4 (task-current state named), R-00-PURITY-7 (capacity), §0.2.1 (contracts and keys in the list of uses; the paragraph on reproducible runs), R-00-MUTABLE-8 item 9 |
| [11](../spec/11_functions.md), [16](../spec/16_gateways.md) | R-11-PURITY-2 and R-16-PURITY-1 point to the table |
| [13](../spec/13_concurrency.md) | §13.0 (R-13-DET-1 to -7): the three packages are gateway tier, Core is single-task, the schedule is input, and the task and channel operations are impure leaves |
| [00](../spec/00_general.md) (tiers) | R-00-TIER-2 and R-00-TIER-4, and the status note of §0.2.2 |
| [15](../spec/15_panic.md), [17](../spec/17_library.md) | R-15-WITH-3 and -4 (wording for the ends); §17.8 (the tier of `Task` and `Channel`) |

**The compiler, the library and the formal core** stand as they are: the
checker computes two classes, the interface records `Pure` per function,
and the Lean `PureSet` is the pure class. The table of R-00-PURITY-1
matches the checker's leaves (`check/effects.go`, `check/purity.go`):
`is external` functions and `is separate` slots; the `Task`, `Channel` and
`Concurrent` packages with the builtins `send`, `receive` and `respond`;
the two `PanicInfo` fields. The row for task-current state describes sink
registration (§15.9), which the library has yet to gain.

**The tier of `Task` and `Channel` is specified ahead of the
implementation.** The specification places the two packages on the gateway
side; the compiler's tier computation and the conformance fixtures of
R-13-DET-1 and R-13-DET-2 still follow the earlier text. The programs the
language accepts and rejects are the same before and after; what changes is
the tier computed for the two packages, the fixtures that assert the
earlier text, and the spellings of section 10. That work is open.


## 9. History

The note went through two positions. The first had three classes (pure,
deterministic, impure), kept `Task` and `Channel` in Core, and called Core
deterministic. The second, stated above, drops the deterministic class and
places tasks and channels on the gateway side, so that Core is
single-task and pure. Of the smaller questions settled along the way, two
became moot when every gateway function was classed impure — whether a
refused write reports anything, and whether `Args` differs in class from
`Environment` — and the shape of the console was left to a later redesign
of `Io`.


## 10. What stays open

1. **One gateway or three names.** The split between `Task` and
   `Concurrent` separated the operations that were independent of the
   schedule from those that depend on it. With all of them impure,
   `Task.start` and `Concurrent.start` are one operation, and the names
   are free to follow the concepts (tasks, channels).
2. **One family of channel ends or two.** The single-holder ends
   (`Sender`, `Receiver`) are `Releasable` with one owner; the shared ends
   are counted. Single ownership is the stricter default and the shared
   ends the stated exception, which argues for keeping both.
3. **An explicit form for parallel evaluation of pure code**, beyond the
   query chains of R-09-QUERY-8: `join(start(f, x))` with a pure `f`
   computes `f(x)`.
4. **Task-current state and the two `PanicInfo` fields.** Registering a
   sink and reading `utc_microseconds` are impure leaves that a
   single-task program can reach. The sentence "every Core
   function is pure" needs them placed: in a gateway, or named as Core's
   exceptions.
5. **`say`.** Recommended to stay a compiler aid outside the language and
   outside the classification, which is the one way it can stand in pure
   code.
6. **`PanicInfo.stack`.** Impure because the call chain depends on the
   implementation; specified independently of the implementation it would
   be pure to read.
7. **The console's shape and a reporting console write.** For a later
   redesign of `Io`.
8. **Entry arguments as a parameter of `main`.** They would be ordinary
   values, pure to pass on.
9. **The ladder.** A class between pure and impure can be added in a later
   version with the pure set left as it is (section 5).
