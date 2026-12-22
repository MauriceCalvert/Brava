# Engineering laws

Status: approved by the operator 2026-12-21. These laws are normative for
how Brava's own code is written, tested and documented: the Go compiler
and tools, Core, the runtime, the generators, and the spec. They do not
govern Brava *programs*: a user's program is accepted or rejected by the
spec alone, and none of these laws is a language rule.

Each law has a stable id that code, fixtures, findings and commits cite.
A retired id is never reused. Each law states the rule, why Brava needs
it, and how it is checked, including the input the check must reject
(BL-1 applied to itself). Where no automated check is feasible, the law
names a *review gate*: a judgement a reviewer makes and records.

Existing code is brought under the laws by a separate plan: each law's
violations at adoption form a baseline that may only shrink.

| Id    | Law                                                       |
|-------|-----------------------------------------------------------|
| BL-1  | Every check ships with a case it rejects                  |
| BL-2  | The prover's tests are judged by mutation                 |
| BL-3  | A closed vocabulary is asserted to be a partition         |
| BL-4  | The toolchain fails loudly; it never degrades silently    |
| BL-5  | A default never selects an "off" value                    |
| BL-6  | Every deferral names its escalation                       |
| BL-7  | A rule and its implementation land in one commit          |
| BL-8  | Functions are bounded in executable statements            |

## BL-1: every check ships with a case it rejects

**Rule.** Every normative rule `R-xx-…` has at least one fixture whose
expectation is a failure (`compile-fail`, `run-fail` or `link-fail`)
that the rule alone explains, or the rule is marked a *review gate* in
its spec section, with one sentence naming why no rejecting fixture can
exist (a rule that only permits, a rule about documentation, a rule about
performance). Every lint, gate and validator in `verification/` and in the project's
process tools ships a fixture it rejects.

**Why.** A check that has never rejected anything proves nothing: a
fixture suite of passing programs is equally green when the rule is
enforced and when it is not. The goal is that an expert reviewer finds
no faults; an unenforced
rule with a green suite is the first fault such a reviewer looks for.

**State at adoption.** Of the 2,633 rule directories under
`verification/tests/core/`, 750 hold a fixture expecting a failure; the
other 1,883 hold only passing programs.

**Check.** The BL-1 checker lists every rule anchor
with neither a failing-expectation fixture (in the rule's directory, or
naming it on a `#@spec:` line) nor a review-gate mark. The mark is a
field of the rule's anchor:
`<!-- R-09-ADD-2, normal, review-gate: <why no fixture can reject> -->`.
It rejects a fixture tree in which a rule holds only `run-pass`
fixtures and its anchor carries no mark.

## BL-2: the prover's tests are judged by mutation

**Rule.** The proof layer (`llvm_compiler/prove/`) is tested by mutation
as well as by coverage. A mutation that weakens a proof rule (widens an
interval, drops a fact, accepts an obligation unconditionally) turns at
least one fixture red. A surviving mutant is a finding.

**Why.** The prover is where a bug is silent by construction: an unsound
rule accepts a program that should have been `E_UNPROVEN`, and nothing
fails. That is exactly the class the minimum-necessary test rule says a
test is worth running for. Line coverage cannot
see it: the line runs, the answer is wrong, the suite stays green.

**Check.** A mutation run, operator-approved like any wide run, over a
named list of proof rules and the prover fixtures that exercise them.
Its fixture: a deliberately unsound copy of one interval rule, which the
run reports as killed.

## BL-3: a closed vocabulary is asserted to be a partition

**Rule.** Where Brava has a closed vocabulary split into classes, one
registry lists it, and the code asserts at start-up (or a test asserts)
that the classes are pairwise disjoint and that their union is the
registry. A member that is emitted but not registered, or registered but
in no class, fails at once. The vocabularies in scope:

- the diagnostic codes `E_*` and `W_*`, partitioned by the chapter that
  owns them;
- the panic payloads, partitioned into logic, resource and fatal
  (R-15-CAT-*, R-00-PURITY-7);
- the `#@expect` outcomes of the fixture harness.

**Why.** A diagnostic code is a string literal at its site, and nothing
ties it to a list: a code can be emitted for months while no document,
fixture or tool knows it exists, or listed long after the compiler
stopped emitting it.

**State at adoption.** No registry of diagnostic codes exists. The
compiler's Go sources hold 193 distinct `"E_…"` literals and the
fixtures name 178 codes; 8 of the compiler's have no fixture, and 12
that fixtures expect do not appear as literals (built by concatenation,
or emitted elsewhere). A scan cannot tell which; a registry can.

**Check.** The partition assertion itself, with a test that adds an
unregistered code and expects the assertion to fire. Until the registry
exists, the BL-3 checker compares the
codes the compiler's Go sources emit with the codes the fixtures expect,
and rejects a code found in one and not the other.

## BL-4: the toolchain fails loudly; it never degrades silently

**Rule.** When the compiler or a tool cannot do what it was asked, it
stops with a diagnostic naming what failed and why. It never emits a
placeholder, skips a step or reuses a stale result to carry on. A
documented, bounded behaviour is not a degradation: the prover knowing a
construct by its declared type only (R-00-VERIFY-7) is the defined
answer. Producing different but correct output (a slower code path) is
allowed; producing output that is wrong, stale or missing a step is not.
An opt-in diagnostic mode that degrades (`--warn-lowering`) is allowed
only when it says so on every affected construct and its output is never
a deliverable. A test whose inputs the build makes (the runtime, the
standard library, a fixture of the tree) fails when they are missing and
names the build step; LLVM is a requirement of the toolchain, so a missing
LLVM tool fails the test and names the path looked for. A test skips only
for what the host cannot do (a Lean toolchain it lacks, another operating
system, `-short`) or
what the operator has not asked for (an unset opt-in variable or flag).

**Why.** Brava promises its users no undefined behaviour. A compiler
that quietly emits a zero for a construct it could not lower breaks that
promise on the user's behalf, and the program carries the defect with no
trace of where it came from.

**State at adoption.** A construct the lowerer cannot lower is a hard
`E_LOWER` by default (findings #265, #289). Open cases: the incremental cache
reusing a result after the compiler changed (#2962), and the prover
dying of memory exhaustion instead of reporting an over-budget function
(#2960).

**Check.** The BL-4 checker, over the Go AST of
`llvm_compiler/lower/`: every return of a placeholder value (`vZero`,
`vNull`) is preceded in its block by a recorded diagnostic (`errorf`, a
`refuse…` call), a panic of the compiler (`panic`, a `…NotLowered`
function) or a panic the program emits (`emitPanicStub`). A `return placeholder, false` hands the
construct back to its caller and is not a placeholder. A return that is
a defined answer says so with `// law: BL-4 <why>` on its line or the
line above. Its fixture: a function that returns `vZero` with neither.
The prover has no placeholder to lint: what it cannot model it knows by
its declared type, which is the defined answer of R-00-VERIFY-7, so its
part of this law is #2960 and the review gate. Whether a given behaviour
is a degradation or a defined bounded answer is a review gate.

A second part of the checker reads every Go test file of the tree (the
retired `go_compiler/`, `archive/` and `parked/` excepted): a `t.Skip`,
`t.Skipf` or `t.SkipNow` is allowed under an `if` that tests a host
condition (`testing.Short`, `os.Getenv`, `os.LookupEnv`, `exec.LookPath`,
`runtime.GOOS`) or with `// law: BL-4 <what the host cannot do>` on its
line or the line above; any other skip, an unconditional one and one
guarded by a file of the tree included, is a violation. Its fixture is a
test that skips on a missing file (`test_bl4_rejects_a_skip_for_what_the_tree_lacks`
in the laws tool's own test file).

## BL-5: a default never selects an "off" value

**Rule.** A flag, manifest key, fixture directive or Core parameter whose
value can turn a guard off (a check, a limit, a diagnostic, a proof) has
no default that turns it off. Either the default is "on", or the value is
required and its absence is a diagnostic naming the fix. "Nobody said"
and "somebody wants it off" are never the same state. A guard that can be
turned off reports its effective setting where its output is read.

**Why.** An omitted value that disables a guard is indistinguishable,
from outside, from a guard that does not exist, and the search for the
cause starts in every place but the right one.

**State at adoption.** `--prove` (on unless `--prove=false`, reported in
the proof record of R-00-VERIFY-11) and `--warn-lowering` (hard
`E_LOWER` unless asked) comply. The other flags, manifest keys,
directives and Core parameters are not yet inventoried
(the inventory is a step of the plan for existing code).

**Check.** Which parameters have a disabling value is a review gate,
recorded in a registry. For each registered parameter, a test omits it
and expects either the guard on or a diagnostic; its fixture is a
registered parameter whose default is "off", which the test rejects.

## BL-6: every deferral names its escalation

**Rule.** A spec chapter, design or plan that says a thing is not done
("not yet", "planned", "known gap", "a few units do not yet …") names
where it is tracked: a finding id, a plan item or a `docs/tightness.md`
row. A deferral with no reference is a defect of the document. Analysis
that states what a chosen design leaves out, while choosing it, is not a
deferral.

**Why.** Brava's analysis is bounded by design, and each bound is
documented with its defined run-time outcome. That is sound only while
every bound is tracked; an untracked "not yet" is a promise nobody owns.

**State at adoption.** The normative chapters carry about a dozen "not
yet" sentences. Some name their tracker (00_general on input limits
points at `docs/tightness.md` row 6); others do not (00_general on units
that do not yet prove, 12_packages on reading another unit's predicate,
09_expressions on the TO tier).

**Check.** The BL-6 checker, over the spec
chapters, designs and plans: each sentence saying a thing is not done
carries a `#NNNN`, a plan reference or a tightness row. Code is not
read, and "not yet" in its ordinary sense ("a message not yet received")
is no deferral. Its fixture: a paragraph saying "not yet implemented"
with no reference.

## BL-7: a rule and its implementation land in one commit

**Rule.** A change to a normative rule lands in the same commit as the
compiler change and the fixture that enforce it, or the rule's text says
in the same commit that it is not yet implemented (BL-6). Master never
holds a spec that silently disagrees with the compiler.

**Why.** The project already settles which side wins when its summary
and the spec disagree: the spec. This closes the other gap, spec against compiler, at
the only moment it is cheap to close: the commit.

**Check.** A review gate. A commit touching a rule id in `docs/spec/`
and no file under `llvm_compiler/` or `verification/tests/` is flagged
for the reviewer.

## BL-8: functions are bounded in executable statements

**Rule.** A function in Core, the runtime or the compiler has at most
**60 executable statements**. The count is defined so that data is free:

- *counted*: assignments, declarations with an initialiser, calls used
  as statements, `return`, `panic`, and each `if`, `case`, loop and
  `try` header;
- *not counted*: blank lines, comments, `require`/`ensure` clauses,
  type and constant declarations, `end` lines, and **table arms**;
- a **table arm** is a `when` whose choices are literals and whose body
  is one assignment of a literal or one `return` of a literal. A `case`
  made only of table arms is a table and costs one statement, whatever
  its length.

For Go, the same definition is applied to the AST: a `switch` whose
cases are literal and whose bodies are one literal assignment or return
is a table, and a composite literal is data.

Generated code is under the law: the generator, not its output, is
fixed, by emitting helper functions where it unrolls. A function whose
hot loop must stay call-free for the vectoriser, or a measurement tool
built as a flat list of independent functions, may opt out with a marker
on its header naming the reason; whether the reason holds is a review
gate. Test code is exempt. There is no limit on file or module size: a
Brava package file is already split by zone and by package, and a cap
per file would move functions away from the data they share.

**Why.** Size is a forcing function for cohesion, and in Brava it also
bounds the cost of proof. Every function is proven (R-00-VERIFY-9), the
proof is per function, and its cost grows with the number of statements
and paths in one body. The function the prover cannot finish (#2960) is
a 1,408-line generated body of `if`s and carry chains; the one after it
in the same file is 5,718 lines. The 138-line `atan_table_*` and
coefficient functions of the same file are tables and cost one statement
each.

**State at adoption.** Measured by lines from header to `end` (tables
included, so an upper bound): Core and runtime functions have a median of
10 lines, p90 38, p99 138, maximum 5,718; 35 exceed 150 lines, mostly the
generated Math kernels, Parse and Svg. The Go compiler's functions have a
median of 14 lines, p90 57, p99 191, maximum 1,498; 266 exceed 100. The
cap sits above the p90 of both: it constrains the tail and leaves
ordinary code alone.

**Check.** The BL-8 checkers, one for Core and runtime
`.brava` and one over the compiler's
Go AST, report functions above the cap. The opt-out marker is a comment
line `# law: BL-8 <reason>` directly above a Brava header, or
`// law: BL-8 <reason>` in a Go function's doc comment. Its fixtures: a
61-statement function it rejects, and a 500-arm table it accepts.
