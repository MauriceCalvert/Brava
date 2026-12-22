# Brava coding standards

How to write Brava that is safe, idiomatic, concise, readable, and maintainable.
Standards for program text, not for the compiler source.

**Precedence.** The compiler already enforces identifier casing, exhaustive
`case`, no shadowing, and the type/contract rules — this document does not
restate them; it governs the judgement the compiler cannot. When a rule here
trades brevity for safety or clarity, take the trade. When in doubt, write the
form a reader unfamiliar with the code would misread least.

---

## 1. Safety

Brava's purpose is defined behaviour. Do not hand that back at the program level.

- **No bare numerics.** Integers take a named range or `Count` type sized for
  every input *and* intermediate (`type N is lo..hi`); reals take `digits` or
  `delta`. An anonymous integer or float is a defect.
- **Reals never compare with `==`** — use a tolerance through `Math.abs`. Reals
  are never printed — assert them. `NaN` production panics; do not rely on it.
- **No integer `/`.** Use `Math.quotient` / `Math.remainder`. Real `/` only on
  `digits` / `delta`, never mixing the two without an explicit conversion.
- **Absence is `@T` or `Result`, never null.** Errors travel through a
  user-defined union; narrow with `case` before touching variant fields.
- **Contracts on every function.** State `require` / `ensure`, or write
  `require none ensure none` explicitly — silence is not permitted.
- **Assert preconditions and invariants** with a message naming what is being
  guaranteed (`assert count(x) > 0, "non-empty before head"`).
- **`==` / `<>` to compare; `=` only binds.** `assert a = b` is a binding, not
  a test — it will not mean what it reads.
- **Positions are 1-based, magnitudes 0-based.** "Which / where" → 1-based
  (list and character indexing, ordinals); "how far / how many" → 0-based (range
  value-spaces, byte offsets, bit positions). Do not apply one base everywhere.
- **No catch-all reflex.** `when others` is forbidden on enum and union `case`
  and is only for `try`. Let an added variant break dispatch sites — that is the
  safety net working.
- **Never silently route around a broken feature.** If a construct is flagged by
  an open finding: when it is incidental, substitute the narrowest equivalent,
  comment it, and cite the finding id; when it is the code's actual subject, do
  not work around it — surface the failure or stop. A workaround must never hide
  the bug a test exists to catch.

## 2. Idiom and concision

Express the algorithm, then stop. Brava's collections, query operators, and type
system do enough of the work that the shortest version of a program is usually
also the clearest — reach for them before writing the long form by hand.

- **Earn every line and every name; when in doubt, omit.** A local, a helper, a
  flag, a branch, an annotation enters the program only when it does work a reader
  or the compiler relies on — it removes duplication, tames a dense expression,
  names a real step, or guards a reachable state. Every rule below is this one
  principle applied; the safety rules in §1 say what structure you must keep, this
  says you add nothing past it. Between two correct forms that read equally well,
  the one with fewer names to hold in mind is the more idiomatic. Add structure to
  carry weight, never to look thorough.
- **Shorter is better — when the length came from doing the language's work by
  hand.** Between two correct programs that read equally well, prefer the shorter.
  Brevity means deleting what a type, the stdlib, or a query chain already does for
  you — never compressing expressions or dropping names. Length that buys safety
  or clarity (a named range, an explicit `require`/`ensure`, a named intermediate)
  stays; length from re-implementing `count`/`sum`/`group_by`, hand-checking a
  bound a range type already enforces, or unrolling a loop goes.
- **Query chain before manual loop.** Where one fits, a query operator states
  intent in one line that a hand-written accumulate-in-a-loop restates at a lower
  level. The Query library (§17.2) has the operators: `where`, `select`, `any`,
  `all`, `sum`, `average`, `min_by`, `max_by`, `order_by`(`_descending`), `take`,
  `single`, `first`, `distinct`, `reduce`, `flat_map`, `zip`, `group_by`,
  `to_list`, `count()` and the rest of §17.2. Partition by key with `group_by`;
  count *all* keys with a keyed map (`Map(T, Tally)`, `Tally` a range type of
  your own). Count one value's occurrences with `xs.where(…).count()`; sum or project a collection with
  `sum` / `select` — never a `for` that tallies or rebuilds the result by hand.
  Drop to an explicit loop only when no available operator fits.
- **Let the type do the checking.** A range type narrows on assignment and panics
  on overflow — do not re-check a bound it already guards. Narrow `@T` with `?`,
  the one mechanism for absent values (§8.4): a default is the plain value
  overwritten under an `if x?`; trust a `require` instead of re-validating its
  condition in the body.
- **Standard vocabulary.** Counting → a keyed map `Map(T, Tally)` with a range
  type of your own for the tally (there is no Bag); optional →
  `@T`, fallible → `Result`; resource → `with`; variant dispatch → `case`;
  formatting → f-string; universal constant → named number. Hand-rolling a stdlib
  operation is the tell you have not grepped for it.
- **One name, one idea; delete the rest.** No intermediate that only restates the
  next line, no flag that duplicates a condition already in scope, no defensive
  branch for a state the types make unreachable. If removing a line changes nothing
  a reader or the compiler relies on, remove it.
- **A helper earns its name by reuse or by abstraction — never by extraction for
  its own sake.** Factor an expression into a named function when it has more than
  one call site (the name pays for itself by removing the duplication) or when it
  names a real step that keeps its caller at one altitude (a loop lifted out of a
  loop, a phase of an algorithm the caller then reads as a single line). Do not wrap
  a single clear expression used once: inline it. A one-line body, called once,
  whose name only echoes its expression is the *one name, one idea* restatement
  above, one level up — the indirection costs a reader a jump and returns nothing.

## 3. Readability

- **Full words.** `byte_length`, not `blen`. Names earn their length by
  removing ambiguity; abbreviate only what is universal in the domain.
- **One declaration per line; one parameter per line** in multi-parameter
  signatures.
- **Comments say *why*, not *what*.** The code already states what. Treat
  in-source narrative as potentially stale — verify against the grammar or the
  type, never trust a comment over the compiler.
- **No clever expressions — but no ceremonial ones either.** Break a *dense or
  non-obvious* expression into named intermediates whose names and range types
  carry the intent the expression hides. Do not name a single clear expression
  that is used once: return it or pass it directly. The type at the point of use
  — the return type, a parameter, a typed slot — already narrows and bounds the
  value, so a local that merely restates the expression (`held: Tally = q.count()`
  then `return held`, where `return q.count()` says the same) adds a name a reader
  must trace for nothing (§2, *one name, one idea*). The test is whether the name
  tells the reader something the expression does not.
- **Tabulate by key; don't scalarise a collection.** When values are indexed by a
  small bounded discrete type — an enum or a short range — hold them in a
  collection keyed by that type and iterate over it; do not spread them across
  parallel named scalars. The tells: numbered locals (`c1, c2, c3, …`,
  `g1c, g2c, …`), an `if k == 1 … elsif k == 2 … else` chain dispatching on the
  *values* of a bounded type, or N near-identical blocks where N tracks the type's
  cardinality — that is data, not control flow. Count with a keyed map (there is
  no Bag — `Map(T, Tally)`, `Tally` a range type of your own); index or `case` to dispatch; replace a value→value
  `if`-chain with a lookup table (`List`/`Map` keyed by the type). One loop over
  the collection then replaces the unrolled copies. (This governs branching over a
  type's *values*; `case` over union *variants* with genuinely distinct logic is
  the right tool and is unaffected.) A `for i in 1 .. N` loop whose body only uses
  `i` to index parallel collections is the same smell reversed — iterate the
  collection directly rather than walking an index range.
- **Symbolic constants over magic numbers.** Name any literal that carries domain
  meaning — a count, size, bound, or rate — even when it is small and even when it
  is specific to the problem rather than universal. A number that appears more than
  once is a constant you have not named yet. When the quantity is a discrete type's
  bound, the *type* is the single source of truth: iterate its values with
  `for t in Title'range` and read its extent with `Title'first` / `Title'last` /
  `Title'count` — never restate the literal (`for t in 1 .. 5`), and do not invent
  a named bound just to repeat it in every loop. Reserve a typeless module-scope
  named number (§2.12) for a quantity that recurs *outside* one type — a shared
  bound (`NUM_BOOKS = 5` driving both `type Title is 1 .. NUM_BOOKS` and
  `type Group_size is 1 .. NUM_BOOKS`), a rate, a capacity — and drive the types
  and any arithmetic from it. Only the bare loop/index idioms (`0`, `1`, `-1`)
  stand alone.

## 4. Maintainability

- **One package, one major type per file.** Split when cohesion breaks, not at a
  line count — the stdlib has both small and large units and that is fine.
- **Group by concern, not alphabetically.** Order a unit as: module/header
  comment, `use` clauses, types and constants, then functions arranged in
  logical sections under banner comments (e.g. Size, Membership, Modification).
- **A single-line `#` comment above every public function** stating what it
  returns or guarantees. Match the stdlib house style.
- **Traceability.** Every fixture cites a rule or claim; every deliberate
  deviation from this document carries a one-line comment saying which rule and
  why, so it is auditable and revertible.

## 5. Formatting

- **Indent: 4 spaces.** No tabs.
- **Block terminators.** Named units close with their name — `end <name>` for
  `function` / `package` / `class`. Control blocks close bare — `end if`,
  `end for`, `end case`, `end while`, `end try`. Types and named numbers are
  single-line, no terminator.
- **Line length.** Wrap comment prose near column 72. Code has no hard limit;
  let an `assert` or expression run long rather than wrapping it awkwardly, but
  break a genuinely long expression across lines aligned to its operands.
- **Blank lines.** Use them inside a body to separate logical groups of
  statements. (This is a deliberate divergence from no-blank-line house styles
  elsewhere — Brava bodies read better grouped.)
- **Align colons in the header `#@` block** and in adjacent typed declarations
  where it aids scanning; do not align across unrelated groups.
- **Trailing inline comments** explain a single line; a leading comment explains
  a block. One space after `#`.

---

## Hard don'ts

- No bare integer or float; no `/` on integers; no `==` on reals; never print a
  real.
- No `=` where you mean `==`; no `when others` on enum/union.
- No null — `@T` or a `Result` / user union.
- No magic numbers; no abbreviated names where a full word is clearer.
- No parallel numbered scalars or `if`-chains standing in for a collection keyed
  by a bounded type — tabulate and iterate.
- No silent workaround around a known-broken feature — comment and cite, or stop.
- No code doing by hand what a type, the stdlib, or a query chain already does;
  prefer the shorter idiomatic form.
- No deviation from this document without a one-line reason in the code.
