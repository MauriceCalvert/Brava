# Claims: fixture index

These six directories belong to an earlier register of safety claims, whose
ids have the form `C-<chapter>-<n>`. They are not the claims C1 to C7 of
[`docs/claims.md`](../../../../docs/claims.md), which are checked by the
Lean theorems in [`lean/featherweight/`](../../../../lean/featherweight/README.md)
and by the rule fixtures of the chapter directories.

Each fixture is a compile-only program whose `#@spec` line names the claim.
A *construction record* states a property that holds because the language
has no syntax that could break it, so no counter-example can be written; the
fixture only shows that the program it describes is accepted. The two
*placeholders* mark claims for which no behavioural test has been written yet.

| Claim | Fixture | Kind | Property |
|---|---|---|---|
| [C-2-1](C-2-1/README.md) | `construction.brava` | construction record | The storage behind an `@T` referent is released when its reference count reaches zero, and at no other point. |
| [C-3-1](C-3-1/README.md) | `construction.brava` | construction record | There is no `free` or `delete` operator; storage is released only by a reference-count drop or at the end of a `with` scope. |
| [C-15-1](C-15-1/README.md) | `construction.brava` | construction record | The `@T` reference graph is acyclic: references are immutable, so no reference can be made to point back at an ancestor. |
| [C-20-1](C-20-1/README.md) | `construction.brava` | construction record | Operator precedence is a fixed table in the parser; no program can redefine or override it. |
| [C-13-2](C-13-2/README.md) | `pos.brava` | placeholder | Approximate (floating-point) values cannot be `Map` keys or `case` choices. The rule fixtures for R-02-FLOAT-3 test this. |
| [C-9-2](C-9-2/README.md) | `pos.brava` | placeholder | `AllocationFailure` is a recoverable panic. |
