# Appendix A. Summary

*Normative specification. For design rationale, see the [`rationale/`](../rationale/README.md) chapters.*

## A.1 Concepts

brava has the following concepts:

1. **Numeric types** — integer ranges, reals with decimal precision (exact by
   default, `approximate` for IEEE float), enumerations, char, boolean, `Integral`
   (every integer, exact; written only in parameter and return types) — all
   defined by constraint.
2. **Type attributes** — compile-time queries: `'first`, `'last`, `'range`,
   `'digits`, `'name` (enumeration variant literals), `'count` (cardinality
   of discrete types).
3. **Type conversions** — explicit using type name as function.
4. **Strings** — double-quoted, no escaping, `""` for literal quotes,
   `f"..."` for format strings, `"""..."""` for multi-line, `&` for
   concatenation.
5. **Groups** — composite types, named members with optional defaults,
   public data, no operations, parameterised, compiler-generated
   Equatable, Comparable (with explicit field list), and Formattable
   from contracts listed after `is`.
6. **Initialisation** — every variable and constant must be initialised at
   declaration with an explicit type annotation. The annotation may be
   omitted when the right-hand side is a named constructor call.
7. **Union types** — one-of types using `|`, with inline variant definitions,
   exhaustive type dispatch.
8. **Parameterised types** — classes and functions with type parameters,
   optional contract constraints.
9. **Contracts** — named sets of function signatures with optional default
   implementations, composable, compile-time only.
10. **Classes** — hidden data with public operations, construction by
    `constructor` declarations, contracts listed after `is`, no inheritance.
11. **References** — `@` for indirection and optionality, `NONE` for the empty
    reference, `?` for existence check (with narrowing; no safe navigation or `value_or`)
    for defaults. `NONE` is restricted to `@T` contexts only.
12. **Functions** — recursive, nestable, first-class as arguments, default and
    named parameters, overloadable, multiple return values with mandatory
    destructuring, `require` preconditions, purity tracked by compiler, no
    lambdas.
13. **Yield** — lazy element production for Iterable sequences. `yield from`
    delegates to an inner iterable with O(1) amortised overhead per element.
14. **Query chains** — LINQ-style dot-chained operations on Iterable types,
    lazily evaluated, implicit element access by field name. SQL-style element
    aliases (`students s.where(...)`) for nested chains with overlapping field
    names. Includes flat_map, reduce, first_or, to_set, to_collection. `as` binds a
    name to the current element for disambiguation in nested chains.
15. **Concurrency** — `spawn` for lightweight tasks, channels with a
    `Sender(T)` and a `Receiver(T)` end for typed communication, `select` for multi-channel waiting with timeout,
    `task_scope` and `kill` for task lifetime and cancellation
    (asynchronous preemption via stack-map; not cooperative polling),
    `sleep` for delays.
16. **Control structures** — if, case (values and types, statements only),
    loop, for over Iterable types with optional `step` for
    stride, `exit when`, `next when`, no goto.
17. **Panic and recovery** — `panic` with typed values, `try`/`when panic`
    with compiler-inferred union types, runtime `PanicInfo`. The `assert`
    statement checks an invariant and panics with `AssertError` on failure;
    it complements `require` (preconditions in the signature).
18. **With** — deterministic resource management for Releasable types. The
    compiler enforces that every Releasable value is used in a `with` block;
    forgetting cleanup is a compile error, not a runtime leak. Groups cannot
    contain Releasable members (no operations, no release). Classes may
    contain Releasable members only if the class itself satisfies Releasable
    and releases every member explicitly. If `release` panics during an
    active unwind, the release panic is suppressed and recorded; the original
    panic continues and all remaining resources are still released.
19. **Result** — standard library type for expected failure modes, alternative
    to panic for routine errors.
20. **Gateways** — the only place where the outside world enters the language,
    the only place where `is external` and `callback` are permitted.
    `callback` declares a function signature that C code will invoke; the
    compiler generates the bridging mechanism and the brava side sees a typed
    channel. Push callbacks deliver data to brava; pull callbacks supply data
    to C; request-response callbacks provide synchronous round-trips.
21. **Packages** — hierarchical modules with public/internal/private
    separation, `use` for import, declaration-order independent, no variables
    in public or internal zones. `internal` members are visible to the package
    and its hierarchical children but not to external code.
22. **Ranges** — first-class values, usable for iteration, membership testing,
    and collection slicing.
23. **Naming convention** — lowercase variable and function, UPPERCASE
    constant, MixedCase type.
24. **Comments** — `--` to end of line, no block comments.
25. **Mutable locals** — the `mutable` qualifier on local collection variables
    guarantees in-place mutation. A mutable variable is never shared: it
    is lent to `mutable` parameters, borrowed by ordinary ones, and leaves
    the function only by a move — assigned to a plain local or returned
    (R-00-MUTABLE-6/7); it is never stored in a group, sent through a
    channel or captured. Purity is unaffected — mutable locals
    are private scratch work. Required for algorithms that update hash maps,
    priority queues, or large arrays in a loop (A*, Dijkstra, sorting).

## A.2 Design invariants

- All shared state is immutable; local variables may be reassigned. The
  `mutable` qualifier on local collections guarantees in-place mutation
  without breaking immutability of shared state — a mutable local is
  never shared, and leaves the function only by a move.
- Every operation produces a valid value or panics — no undefined behaviour.
- Real arithmetic is exact decimal by default. The `approximate` qualifier
  permits IEEE binary float for performance-critical work. `==` and `<>` are
  forbidden on approximate types.
- `=` for assignment, named arguments, and key-value pairs; `==` for equality;
  `<>` for inequality.
- `and` and `or` are short-circuit, left to right.
- Performance is the compiler's problem — including CPU parallelisation of
  pure operations on collections. GPU offload is a feasible future direction
  that the language design enables but this specification does not require.
- Purity is computed by the compiler from the call graph, not annotated.
- Immutability eliminates data races in concurrent code.
- Spawned tasks are lightweight coroutines, not OS threads.
- No async/await — blocking calls are handled by the runtime scheduler.
- The outside world enters only through gateways.
- No memory model, no representation concerns.
- Representation hiding is achieved through classes.
- `NONE` is the empty reference literal, permitted only in `@T` contexts.
  `?` is the only way to test for NONE; comparison with `==` is forbidden.
  No unguarded NONE dereference is possible.
- Union types provide "one of a known set of types."
- Parameterised types provide "any type the user chooses."
- Contracts provide compile-time polymorphism without runtime dispatch.
- Panic types are inferred by the compiler from the call graph.
- Query chains on pure immutable data are lazily evaluated and are candidates
  for automatic parallelisation.
- No class inheritance — composition for reuse, contracts for polymorphism.
- No closures — nested functions cannot escape their enclosing scope.
- No lambdas — query chains use implicit field access, other cases use named
  functions.
- Iterable and Iterator are distinct — a collection is not a cursor.
- String, collections, math, I/O, concurrency, and file operations are
  library packages written in brava.
- Platform selection is a compiler concern, not a language feature.
- Testing is a tool concern, not a language feature.

26. **Parse** (§17.22) — typed combinators for text recognition and
    parsing. Parsers are immutable values built from pure functions.
    `Parser(T)` is the single parameterised type. A rule-free parser
    denotes a regular language; a grammar, built from named rules
    (`rule(f)`), a context-free one. Every parser matches
    leftmost-longest with one fixed disambiguation, whichever engine runs.
    Constant parsers are built at compile time (§12.9). A parser built
    from run-time values is built by `build`, which returns
    `Result(BuiltParser(T), ParseBuildError)` rather than panicking.
    Matching never backtracks, and its cost is bounded: m·(n+1)² for a
    rule-free parser, m·(n+1)³ for a grammar. Captures are named.
    `except(a, b)` excludes the spans a rule-free `b` matches (W3C EBNF
    `A - B`). Lookaround and backreferences are written as post-match
    checks.
27. **Structured text parsing** — Html, Xml, and Json packages provide
    correct, error-reporting parsers for the three most commonly needed
    structured text formats. All share a two-layer architecture (Parse
    tokeniser + brava structure builder) and a common error model with
    line:column positions and recovery. Purpose-built parsers replace
    the fragile regex hacks used in other languages.
