# 12. Packages

*Normative specification. For design rationale, see [`rationale/09_packages.md`](../rationale/09_packages.md).*

<!-- R-12-DEF-1, normal -->
Packages organise code into modules with public and private
parts.

## 12.1 Structure

<!-- R-12-STRUCT-1, normal -->
A package is declared with `package Name is` ... `end Name`.

```brava
package Math is
public
    function sqrt(x: Coordinate) return Coordinate
        require none
        ensure  none
    function abs(x: Coordinate) return Coordinate
        require none
        ensure  none
private
    function sqrt(x: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end sqrt
    function abs(x: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end abs
end Math
```

## 12.2 Visibility zones

<!-- R-12-ZONE-1, normal -->
A package has three visibility zones: `public`, `internal`,
and `private`.

<!-- R-12-ZONE-3, normal -->
- **public** — visible to all code that says `use PackageName`.
- **internal** — visible to the package's directory and every
  descendant package below it: the package itself (including
  sibling files of a multi-file package) and every package whose
  name extends its name (e.g. `Db.Transaction` and
  `Db.Transaction.Log` can see `Db`'s internal zone, R-12-HIER-3).
  Not visible to any other package. Descendants come from the same
  source root as the package (R-12-DISK-10), so the extent is a
  fixed subtree on disk.
- **private** — visible only within the declaring source file. In a
  multi-file package, a `private` declaration in file A is not
  visible to sibling file B (§12.11.4).

Visibility is distance on disk: file, subtree, everyone who says
`use`. No other visibility levels exist.

<!-- R-12-ZONE-2, normal -->
The zones are optional. A package may have any combination.
If only `public` and `private` are present, there is no
internal zone and descendants have no special access.

```brava
package Db is
public
    class Connection is Releasable ...
    function query(c: Connection, sql: String,
                   params: Map(String, String))
        return List(Row)
        require none
        ensure  none
internal
    # Visible to Db.Transaction, Db.Query, etc.
    # Not visible to application code.
    function raw_handle(c: Connection) return DbConnection
        require none
        ensure  none
private
    # Visible only within Db itself.
    ...
end Db
```

```brava
package Db.Transaction is
    use Db    # sees public + internal
public
    ...
end Db.Transaction
```

```brava
package App is
    use Db    # sees public only
    ...
end App
```

## 12.3 Public zone contents

<!-- R-12-PUBCONT-1, normal -->
A package's public zone may contain types, groups, contracts,
classes, constants (UPPERCASE names), and function
declarations.

<!-- R-12-PUBCONT-2, robust, E_PACKAGE_VARIABLE -->
A package declares constants only, in every zone — `public`,
`internal` and `private` alike. A package-level declaration that
binds a value must be a constant (an UPPERCASE name, R-12-PUBCONT-1),
evaluated at compile time (§12.9); a package-level variable — a
lowercase name bound to a value, or any declaration that is not a
compile-time constant — is a compile error in any zone.

<!-- R-12-PUBCONT-3, normal -->
Long-lived mutable state lives in tasks: it is held in a task's
locals and reached through channels — the resource-actor pattern
(§13.2.2, §16.10). With no package variables, the impure leaves of
R-00-PURITY-1 are complete by construction (R-00-PURITY-4).

## 12.4 Importing

<!-- R-12-USE-1, normal -->
A package is imported with `use Name`.

```brava
use Math

root: Coordinate = sqrt(9.0)
```

<!-- R-12-USE-2, normal -->
A single `use` clause may name several packages, separated by
commas. Each named package is imported independently — the
form is a shorthand for one `use` per name, with no other
semantic effect.

```brava
use Io, Math, Random

root: Coordinate = sqrt(9.0)
```

<!-- R-12-USE-3, normal -->
The list may break across lines after a comma:

```brava
use Io, Math, Random,
    Tensor, Gpu, Gpu.Tensor
```

<!-- R-12-USE-6, robust, E_IMPORT_CYCLE -->
**Acyclic imports.** The `use` graph between packages — an edge
from `P` to `Q` when any file of `P` says `use Q`, parent and child
included — is acyclic. A cycle is a compile error with diagnostic
`E_IMPORT_CYCLE`, and the diagnostic lists the whole cycle, each
edge with the file and line of its `use`. A parent that needs
something of a child, while the child `use`s the parent, factors
the shared declarations into a third package.

## 12.5 Name collisions

<!-- R-12-COLL-1, robust, E_NAME_AMBIGUOUS -->
If two imported packages export the same name, or a package's own
declaration has the same name as a name exported by a package the
file imports, unqualified use is a compile error. Public class
functions are package names for this rule (R-07-STRUCT-8). Resolve with
qualified names; a package's own declarations are qualified with its
full name:

```brava
use Math
use Physics

straight: Coordinate = Math.distance(a, b)
travelled: Coordinate = Physics.distance(a, b)
```

<!-- R-12-COLL-2, robust, E_NAME_AMBIGUOUS -->
**Single meaning.** A bare name in a file resolves against one flat
set:

1. the locals in scope and the file's own `private` declarations;
2. the package's `public` and `internal` declarations, from every
   file of the package (R-12-MULTIFILE-6);
3. the `public` and `internal` zones of each ancestor package the
   file `use`s (R-12-HIER-3);
4. the `public` zone of each other package the file `use`s;
5. `Core` (§12.12).

There is no precedence among these sources and no shadowing between
them: a reference with exactly one hit resolves to it; no hit is
`E_UNRESOLVED_IDENTIFIER` (R-12-RESOLVE-IDENT-1); two or more hits
are `E_NAME_AMBIGUOUS`, including a package's own declaration
against an imported name. Adding a declaration anywhere therefore
never changes the meaning of existing code; at worst it stops that
code compiling. (Overload resolution among functions of one name,
§11, operates on the single hit's overload set; a local cannot reuse
a visible name at all, R-11-SHADOW-1, nor a `private` name a
package-wide one, R-12-MULTIFILE-12.)

<!-- R-12-PROVIDED-1, normal -->
**Compiler-provided members.** The compiler provides some members of
library packages itself: the collection classes `List`, `Set`,
`Map` and `PriorityQueue` of `Collections` (R-17-COLL-3) and the operations whose call
shapes it lowers directly (`count`, `append`, `get`, `contains`, `first`,
`image`, …). A package declares such a member compiler-provided in one
of two ways:

- a class of a built-in type's name declares that built-in class;
- a function of a collection class whose name is an operation's name
  declares that operation, implemented for the class by its body;
- a function of an operation's name with no body that is none of the
  three bodiless forms (R-11-SYN-1) is the written signature of that
  operation.

A compiler-provided member is the compiler's entity: `P.name` and, once
the file says `use P`, the bare `name` both denote it, so it is one hit
under R-12-COLL-2 however many packages write it down. When a package
declares an operation compiler-provided, its other declarations of that
name are the operation's implementations for their argument types,
reached through the operation. Every other member is the package's
own entity, whatever its name: `Parse.split` and
`Math.abs` (bodies), and a function of a user class, even one named
`insert` (R-07-STRUCT-8). The rule is the same for every package on every root (R-12-DISK-9).

<!-- R-12-PROVIDED-2, robust, E_TYPE -->
A call of a compiler-provided operation whose arguments no form of the
operation takes is rejected with `E_TYPE`, as a call of a declared
function whose arguments match none of its signatures is: `abs` takes
one number (an integer, `digits` or `delta` value), and `empty` and
`pop` take a `PriorityQueue` (the class whose functions implement them),
so `abs(xs)` and `pop(xs)` of a `List` are rejected at compile time.

## 12.6 Hierarchical packages

<!-- R-12-HIER-1, normal -->
Packages may use dotted names. A dotted name is a path in the
source tree (R-12-HIER-4): `Math.Trig` is the directory `Trig/`
inside `Math/`, and the dot is semantic — it decides where the
package lives and which `internal` zones it sees (R-12-ZONE-3).

```brava
package Math.Trig is
public
    function sin(x: Coordinate) return Coordinate
        require none
        ensure  none
    function cos(x: Coordinate) return Coordinate
        require none
        ensure  none
end Math.Trig
```

<!-- R-12-HIER-2, normal -->
`use Math` imports Math only, not its children. `use Math.Trig`
imports Math.Trig only.

<!-- R-12-HIER-3, normal -->
A descendant package sees each ancestor's `public` and `internal`
zones (not `private`) once it `use`s that ancestor; without the
`use` it sees nothing of it. If Math.Trig needs Math.sqrt, it says
`use Math`; `Math.Trig.Tables` may likewise `use Math` and see
`Math`'s internal zone. Qualified access: `Math.Trig.sin(x)`.

<!-- R-12-HIER-4, robust, E_PACKAGE_DIRECTORY_MISMATCH -->
**One form.** A package is always a directory. Its full name is
the path from its source root (§12.11.7), with dots for
separators: package `A.B.C` is the directory `A/B/C/` under one
root, and every `.brava` file in that directory belongs to
package `A.B.C`. A one-file package is a directory holding one
file; there is no single-file `Name.brava` form. Every file's
header still states the full package name and its closing `end`
repeats it (R-12-FILE-2); the header must match the directory,
or the build fails with `E_PACKAGE_DIRECTORY_MISMATCH`. The
directory is the authority; the header is a check that catches a
misplaced file. Sub-directories of `A/B/C/` are not part of
`A.B.C`'s source — `A/B/C/D/` is the source of package
`A.B.C.D`, regardless of whether it contains any `.brava` files.
The program's source root is the directory holding its
entry-point file and its build manifest (R-14-MANIFEST-13);
library roots are listed in the manifest (R-12-DISK-9).

<!-- R-12-HIER-5, structural -->
**One entity, one name.** Every entity has exactly one canonical
name, `P.Q.ident`: its package's full name and its own
identifier. There are no renames (`use … as`), no re-exports and
no relative package paths. A facade package wraps — it declares
its own functions that delegate — it does not re-export. The
namespace is therefore a pure function of the directory listing
of the build's roots, the package headers, the `use` clauses and
the manifest, computable before any body is parsed.

## 12.7 Declaration order

<!-- R-12-ORDER-1, normal -->
Within a package, all type, function, constant, group, class,
and contract names are visible throughout the package
regardless of declaration order. The compiler resolves all
names before checking member types.

```brava
class Node
public
    constructor Node(outgoing: @Edge)     # Edge is declared below
        require none
    is
        edge = outgoing
    end Node
private
    edge: @Edge
end Node

class Edge
public
    constructor Edge(to: @Node)
        require none
    is
        target = to
    end Edge
private
    target: @Node
end Edge
```

### 12.7.1 Resolution failure

<!-- R-12-RESOLVE-IDENT-1, robust, E_UNRESOLVED_IDENTIFIER -->
A bare identifier reference that does not bind to any
in-scope declaration (parameter, local, function, type,
imported package, universe entry) is a compile error with
diagnostic `E_UNRESOLVED_IDENTIFIER`. The resolver consults
an intrinsic-handled predicate before emitting so that
compiler-provided primitives bound `is intrinsic` in the standard
library compile cleanly without a source body.

<!-- R-12-RESOLVE-QUALIFIED-1, robust, E_UNRESOLVED_QUALIFIED_NAME -->
A qualified `P.x` reference where `P` is an in-scope package
but `x` is not in `P`'s exported zone is a compile error with
diagnostic `E_UNRESOLVED_QUALIFIED_NAME`. The same intrinsic
predicate (e.g. `Math.quotient`, `Math.remainder`) takes
precedence before the diagnostic fires.

<!-- R-12-USE-4, robust, E_USE_NOT_FOUND -->
A `use P` clause naming a package `P` that is not found under
any root of the build (R-12-DISK-9) is a compile error with
diagnostic `E_USE_NOT_FOUND`.

<!-- R-12-USE-5, robust, E_USE_REDUNDANT -->
A `use Core` clause is a compile error with diagnostic
`E_USE_REDUNDANT`: `Core` is the implicit prelude (§12.12) and
the import is unnecessary. `Core` is the only package this rule
covers; every other package, including `Memory` and `Panic`,
needs an explicit `use` (R-12-PRELUDE-3), and `String` is a
`Core` type, not a package.

## 12.8 Packages built on gateways

<!-- R-12-GATEWAY-1, normal -->
Regular packages may use gateways. Purity is tracked per
function (§0.2).

```brava
package DateTime is
    use Time
    use Clock

public
    function now() return Timestamp
        require none
        ensure  none
    function today() return Date
        require none
        ensure  none
    function is_leap_year(y: Year) return Boolean
        require none
        ensure  none
    function add_days(d: Date, n: Integral) return Date
        require none
        ensure  none
end DateTime
```

`now` and `today` are impure — they call `Clock.now`, a slot whose
provider is a gateway (§17.14.6). `is_leap_year` and `add_days` are
pure. The compiler knows the difference.

## 12.9 Package-level constants

<!-- R-12-CONST-1, normal -->
Package-level constants may be initialised by calls to pure
functions. The compiler evaluates these at compile time.

```brava
package TrigTables is
public
    SIN_TABLE: List(Coordinate) = precompute_sin()
private
    function precompute_sin() return List(Coordinate)
        require none
        ensure  none
    is
        ...
    end precompute_sin
end TrigTables
```

<!-- R-12-CONST-11, robust, E_CTE_UNSUPPORTED -->
**Every constant is evaluated at compile time.** The initialiser of a
package constant is evaluated by the compiler, and the value is the
constant: a read of it is the value itself (a scalar, a range, an inline
optional) or the address of the value in the program image (every other
type), with no allocation and no call of the function that computed it.
An initialiser the evaluator cannot evaluate, because it uses an operation
or a value outside the evaluator's model (§12.9.2), is the compile error
`E_CTE_UNSUPPORTED`, naming the constant and the construct; no part of it
is deferred to a read.

<!-- R-12-CONST-12, normal -->
**A class constant is one immutable object.** A package constant of a
class type, a `Parser(T)` among them, is built by its constructor at
compile time (R-07-CTOR-12) and is one immortal, immutable object in the
program image, whether or not it is declared `mutable`. A class value has
no identity: its fields are fixed at construction, no operation compares
or aliases references, and an update builds a new object through a
template constructor (R-07-TEMPLATE-1). Every read of the constant is
therefore the one object, and a `mutable` binding or an update made from
it works on a copy, so the constant keeps its value. A field that is a
function value holds a top-level function.

*Non-normative status note.* The current compiler emits the value it
evaluates for a constant of any type as immortal static data: a scalar
word, a real, a delta, a String (bounded or not), a range value
`Range(T)`, an optional `@T`, a List, Set or Map of such (a delta as a Set
element, a Map key or a Map value included), a non-generic group of such
fields, or a class instance of such fields. A unit whose interface cannot state a constant's value as a literal
(a class value, an exact `Real` beyond a double) is read from its source.

<!-- R-12-CONST-2, robust, E_TYPE -->
The initialising function must be pure.

<!-- R-12-CONST-8, robust, E_CTE_PANIC -->
**A constant has a value or the program does not build.** A panic
raised while evaluating a package constant's initialiser is a compile
error, `E_CTE_PANIC`, reporting the constant, the panic's type and its
message. Nothing is deferred to run time.

<!-- R-12-CONST-9, robust, E_RELEASABLE_LEAK -->
**No `Releasable` constants.** A package constant whose type is or
contains a `Releasable` type is rejected: no `with` could ever consume
it (R-15-WITH-3).

<!-- R-12-CONST-3, robust, E_RECURSION -->
Initialisation order between constants within a package is
determined by dependency. Circular dependencies are a compile
error.

<!-- R-12-CONST-4, robust, E_RECURSION -->
Cross-package constant circularity is detected the same way.
The compiler builds a global dependency graph of all
constants across all packages being compiled. If package A's
constant depends (transitively through pure function calls)
on package B's constant, and B depends on A, the compiler
reports a circular dependency error. The `.bravai` interface
file lists exported constants, making the cross-package graph
constructible during separate compilation.

### 12.9.1 Evaluation budget

<!-- R-12-CONST-5, robust, E_CTE_STEP_LIMIT -->
Pure functions guarantee determinism but not termination. The
compiler imposes a step limit on compile-time function
evaluation, counted in **steps**: one evaluated core-calculus step —
an operator application, a function call, or a loop iteration. If
evaluation exceeds the limit, compilation fails with an error:

```
error: compile-time evaluation of 'PRIMES' exceeded step limit
  (10,000,000 steps). Possible infinite loop in precompute_primes.
```

<!-- R-12-CONST-7, boundary -->
The limits are normative, so the same source builds or fails alike
under every conforming compiler. The default step limit is
10,000,000 steps per constant. A program that needs more — for
legitimate large-table generation — states it in the build manifest
(`cte_step_limit`, R-14-MANIFEST-12), never on the command line.

<!-- R-12-CONST-10, robust, E_CTE_ALLOCATION_LIMIT -->
**Allocation limit.** Compile-time evaluation of one constant may
create at most 67,108,864 (2^26) **allocation units** — one unit per
collection element, string code point, and group or class value
created — unless the manifest's `cte_allocation_limit` states another.
Exceeding the limit is the compile error `E_CTE_ALLOCATION_LIMIT`,
never a compile-time `AllocationFailure`. The unit is defined on the
core semantics, not on host memory, so the result does not depend on
the compiler's host.

The manifest itself (§14.3) is evaluated under the default limits;
its limit fields apply to every other compilation unit of the build.

### 12.9.2 Same semantics as run time

<!-- R-12-CONST-6, normal -->
Compile-time evaluation uses the run-time core semantics: exact
integer arithmetic, the same binding-time range checks, the same
panics, and IEEE floating point identical to the target. For `digits`
(approximate) types the compiler evaluates with a software
floating-point library, not the host FPU, including signed-zero
normalisation at binding (R-02-FLOAT-ZERO-1). This guarantees
bit-identical results regardless of host architecture (x86, ARM,
etc.), preventing drift between compile-time constants and runtime
calculations on the target.

Bounded analysis. The compiler evaluates a constant's initialiser
exactly where the evaluator models every operation in it, and emits the
result as static data; an initialiser outside the model is the compile
error `E_CTE_UNSUPPORTED` (R-12-CONST-11). The model is: literals and the
operators of the core types; the function calls whose body the evaluator
runs (a function of the unit, of a used package read from its source, or
of a class-declaring package such as Parse); the construction of groups,
classes, Lists, Sets and Maps; `for` over a List, Set or String; the
`count` and `append` operations; the Parse combinators, `member_of` and
`boundary_of` of a glyph set, and `map` of a Parser; the code point forms
`CodePoint.Member` and `T'code(n)`; the Platform facts of the build
target; and the File name primitives `os_name_from_string` and
`os_name_join` (a name is UTF-16 code units, R-16-OSNAME-1). Outside the
model are a call of any other operation that has no Brava body (an
`is external` or `is intrinsic` function) and a call into a used package
the build reads from its interface, whose bodies are absent: a constant's
meaning must not depend on whether a unit was built before, so the compiler
reads a used package from its source whenever a package constant of the
reading unit calls a function (R-12-CONST-13). The static layout of each
shape is checked against the layout the run-time construction produces. The
named rounding of a delta (R-02-CONV-8) is exact at every width a delta has
(R-02-DELTA-1): the evaluator forms the exact quotient, so a constant is
the exact rounded value whatever its size.

<!-- R-12-CONST-13, normal -->
**Evaluation does not depend on build state.** Whether a constant
evaluates, and to what value, is a function of the source alone. A unit
that is read from its interface (§12.11.6) offers no function bodies, so a
unit one of whose package constants calls a function reads every package it
uses from source, and the packages those read in turn.

The cost is slower compilation for float-heavy constant
tables. This is acceptable — large floating-point tables are
rare, and correctness outweighs compilation speed.

## 12.10 Platform selection

Platform selection is a compiler concern, not a language
feature. The mechanism is defined by the compiler
documentation, not the language specification. The *language*
hook that lets a single pure package source serve every
platform — deferring its varying operations with `is separate`
and binding one provider per build — is specified in §12.14.

## 12.11 Multi-file packages

<!-- R-12-MULTIFILE-1, normal -->
A package may be split across several source files in the
package's directory. Each file is a complete `package Name is
... end Name` envelope. The compiler treats every `.brava`
file in the directory declaring the same package name as one
logical package.

```brava
# Math/arithmetic.brava
package Math is
public
    function abs(x: Coordinate) return Coordinate is ... end abs
    function sign(x: Coordinate) return Sign is ... end sign
end Math
```

```brava
# Math/transcendental.brava
package Math is
public
    function sqrt(x: Coordinate) return Coordinate is ... end sqrt
    function ln(x: Coordinate) return Coordinate is ... end ln
private
    function newton_step(x: Coordinate,
                         y: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end newton_step
end Math
```

`Math` has four public functions and one private function;
they live in two files but compile as one package.

### 12.11.1 Header agreement

<!-- R-12-MULTIFILE-2, robust, E_PACKAGE_NAME_MISMATCH -->
Every `.brava` file in the directory declaring `package Name
is` (or `gateway Name is`) must agree on `Name` and on the
introducer. A mismatch is a compile error naming both files
with diagnostic `E_PACKAGE_NAME_MISMATCH`.

<!-- R-12-MULTIFILE-3, robust, E_PACKAGE_DIRECTORY_MISMATCH -->
A file under directory `Math/` that declares `package
Math.Trig is ...` is a placement error: `Math.Trig` lives in
`Math/Trig/`. The compiler reports the offending file and the
directory it expected with diagnostic
`E_PACKAGE_DIRECTORY_MISMATCH`. The same diagnostic fires for a
package file placed directly in a root (R-12-DISK-8), such as a
`Math.brava` declaring `package Math` beside the program's
entry-point file: `Math` lives in `Math/`.

### 12.11.2 Zones across files

<!-- R-12-MULTIFILE-4, normal -->
Each file carries its own zones. Within a file, zones appear
at most once each, in the fixed order `public`, `internal`,
`private` (§12.2). Across files, zones may repeat — file A
may have a `public` zone and file B may have its own `public`
zone. The package's effective declaration set is the union of
every zone in every file.

### 12.11.3 Imports are file-local

<!-- R-12-MULTIFILE-5, normal -->
Each file declares its own `use` clauses. Imports apply
file-locally; they do not propagate to sibling files of the
same package. A name imported by file A is not visible in
file B unless file B imports it too.

```brava
# Math/transcendental.brava — uses LookupTables
package Math is
    use LookupTables
public
    function sqrt(x: Coordinate) return Coordinate is ... end sqrt
end Math
```

```brava
# Math/arithmetic.brava — does not see LookupTables
package Math is
public
    function abs(x: Coordinate) return Coordinate is ... end abs
end Math
```

### 12.11.4 Visibility within the package

<!-- R-12-MULTIFILE-6, normal -->
The §12.7 declaration-order rule extends across files for
`public` and `internal` declarations. Every public or internal
name in the package is visible from every file regardless of
which file declares it; a public function in file A may call
an internal function declared in file B.

<!-- R-12-VIS-PRIVATE-CROSS-FILE, robust, E_VISIBILITY_PRIVATE_CROSS_FILE -->
`private` declarations are scoped to the declaring source file
only. A reference from file A to a `private` declaration in
sibling file B is a compile error with diagnostic
`E_VISIBILITY_PRIVATE_CROSS_FILE`. A name needed by sibling
files belongs in the `internal` zone (or `public`).

<!-- R-12-MULTIFILE-11, normal -->
Because a `private` name lives only in its file's scope, sibling
files may each declare a `private` name of the same spelling
without conflict. Each file's references resolve to its own
declaration; neither is visible to the other. Two files of
`Math` may each declare a private `newton_step`.

<!-- R-12-MULTIFILE-12, robust, E_SHADOW -->
A `private` name may not reuse the spelling of a `public` or
`internal` name of the same package, whichever file declares
that name. The package-level counterpart of R-11-SHADOW-1: a
reference in the declaring file would otherwise mean something
different from the same reference in a sibling file. The
compiler rejects the private declaration with diagnostic
`E_SHADOW`, naming both declarations.

<!-- R-12-VIS-INTERNAL, robust, E_VISIBILITY_INTERNAL -->
A reference from an importing package (`use P`) to a name in
`P`'s `internal` zone is a compile error with diagnostic
`E_VISIBILITY_INTERNAL`. The `internal` zone is package-mates
and descendant packages only (§12.2).

<!-- R-12-VIS-PRIVATE, robust, E_VISIBILITY_PRIVATE -->
A reference from an importing package (`use P`) to a name in
`P`'s `private` zone is a compile error with diagnostic
`E_VISIBILITY_PRIVATE`. The `private` zone is file-local
(§12.2).

### 12.11.5 File ordering

<!-- R-12-MULTIFILE-10, normal -->
File order within a package is unobservable by construction.
Package-level constants are pure and are evaluated in dependency
order (§12.9), and packages hold no variables (R-12-PUBCONT-2),
so no program's meaning can depend on the order in which the
compiler reads the files of a package directory. The compiler
may read them in any order; every order yields the same
package.

### 12.11.6 Compilation unit

<!-- R-12-MULTIFILE-8, normal -->
The package is the unit of separate compilation regardless of
file count. A package directory containing N files produces
one `.bravai` and one `.obj`. Any source change in any file
in the directory triggers recompilation of the whole package.

<!-- R-12-MULTIFILE-9, normal -->
A package's `.bravai` interface records, for every public function,
its inferred **panic set** (the catchable panic types it may raise),
its **purity**, whether it **may allocate** (R-14-NOALLOC-3), each
including its dependence on the function's
function-typed parameters (R-00-PURITY-5), and the parameters it
**retains** (R-00-MUTABLE-22), against which a caller's `mutable`
argument is checked (R-00-MUTABLE-21). A consumer compiles against
these records — its `try` unions, its own purity and its borrows are
computed from them, never from the producer's bodies — and checks its own code
against them at its own compile. Link time checks provider bindings
only (R-12-IMPL-5, R-12-IMPL-6); it recomputes no panic set and no
purity.

The interface also records what the proof of a consumer needs
(R-00-VERIFY-5, R-00-VERIFY-6): that the unit's own obligations were
proven when it was compiled, and against which interfaces of the units
it uses, named by their digests, so the record holds only while those
interfaces are the ones it is linked with; each public function's `require` and
`ensure` clauses; the expression of each expression-bodied predicate,
which is that function's contract; and the body of each generic
function, with the non-public declarations it names, from which a
consumer proves the instances it creates.

*Non-normative status note.* The current compiler records all of these
(`.bravai` format version 3, which carries the unit's public units and
scales (§2.14) as their declarations; a file of another version is never
read, its unit is compiled from source). It also records the expression of
every body that is the single statement `return e`, and whether the
function is in the proof layer's pure set, both of which the reference
analysis reads of a callee (R-00-VERIFY-7), so a consumer proven
against a unit's interface is proven exactly as against its source. A
consumer reads a used unit from its interface when the unit's cached
object is current, its public surface is functions only with no
overloaded name, and, under the proof, its interface records that it
was proven by this language version against the interfaces it records
(`proved <version> against sha256:<digest>`, the digest over each
dependency's name and interface digest); any other used unit is
compiled from its source in the same build. The proof does not yet read
another unit's expression-bodied predicate as its condition, from its
source or its interface. A constant whose
value is static data is stated as a `static NAME` line, which the Static
profile's allocation analysis of a reading unit reads as a read that
allocates nothing. Every function entry states
its retained parameters (`retains none` when there is none); an entry
without the line is not read. A retained parameter whose retention depends
on a callback also has one `retains_if parameter callback argument` line
per dependency. All positions are one-based. The parameter is retained if
any listed callback retains its listed argument (R-00-MUTABLE-22).
A `retention_checked` line identifies the current analysis. A consumer
without source treats a record without that line conservatively.
A function that takes a parameter by move
(its body gives the whole value to a holder) also states
`owns` and those parameters, after `retains`; a consumer then passes the
caller's reference with the call and the producer's object carries the
function's owned entry. An entry without an `owns` line takes every
parameter borrowed.

<!-- R-12-MULTIFILE-13, normal -->
**Reference list.** Each function and each constant of a package is
compiled into its own object-file section, and the package's `.bravai`
also records its **reference list**: every function and constant the
unit defines, and for each, the functions and constants it references —
by call, by taking a function value (§11.7), or by reading a constant
(shared tables such as a reduction table are separate constants, each
its own entry). The binder (§14.4) computes reachability from these
lists alone. A package has no initialisation state (no package-level
variables, R-12-PUBCONT-2; constants are compile-time values,
§12.9), so importing a package costs nothing until something in it is
referenced.

*Non-normative status note.* The current compiler writes the reference
list into every `.bravai` (format version 5): per function and constant,
including the non-public ones, a line for each `call`, `value` (a
function taken as a value) and `const` reference, marked `contract` when
the name stands in a `require` or `ensure`. A call of an operation the
compiler provides (`enqueue` of a priority queue) is recorded by the
operation's name and the head of its first argument's type, and reaches
every library function that answers to both. A provider's functions are
listed under the consumer's name, so a call of a slot reaches the
provider's function. From these lists and `main` the compiler computes
the set of functions the proof of R-00-VERIFY-9 covers, and writes it beside
the image (`<image>.proof`); the binder's report is computed from the
sealed modules of the link (§14.4).

### 12.11.7 Source roots and disk layout

The namespace is the source tree: a package is a directory, its
name is its path, and each visibility zone is a fixed extent on
disk (R-12-ZONE-3).

<!-- R-12-DISK-6, robust, E_PACKAGE_DIRECTORY_MISMATCH -->
**Exact names.** Each directory segment of a package's path is
spelt exactly as the package identifier, case included; a segment
spelt otherwise does not match the header
(`E_PACKAGE_DIRECTORY_MISMATCH`, R-12-HIER-4). Sibling directories
whose names differ only in case or underscores — `HttpServer/` and
`HTTPServer/` — are two packages with equal skeletons, rejected by
the skeleton rule with `E_NAME_SKELETON`, naming both, whatever the
file system (R-01-SKELETON-3): the same tree means the same
packages on a case-sensitive and a case-insensitive file system.

<!-- R-12-DISK-7, robust, E_SOURCE_FILE_NAME -->
Files inside a package directory are named `lower_snake.brava`
(lowercase letters, digits and underscores, starting with a
letter: `arithmetic.brava`, `transcendental.brava`). Their names
carry no meaning — the package name comes from the directory — and
appear only in diagnostics. Any other name for a `.brava` file in
a package directory is `E_SOURCE_FILE_NAME`.

<!-- R-12-DISK-8, robust, E_PACKAGE_DIRECTORY_MISMATCH -->
**The root holds programs.** The program's source root
(R-14-MANIFEST-13) contains the manifest and program files —
files containing `function main` — only; a library root
(R-12-DISK-9) contains package directories only. Every
subdirectory of a root that contains `.brava` files is a package.
Location decides what a file is, not its content: a file holding a
`package_decl` directly in a root is
`E_PACKAGE_DIRECTORY_MISMATCH` (its package lives in a directory),
and a program file inside a package directory is a package file
with free declarations, `E_PACKAGE_FREE_DECL` (R-12-FILE-1).

<!-- R-12-DISK-9, robust, E_PACKAGE_AMBIGUOUS -->
**Roots are a set, not a path.** The roots of a build are the
program's source root, the standard library's root, and each
library root the manifest lists in its `roots` field (§14.3.2),
in no order. The package names they supply must be disjoint; a
package name supplied by two roots is `E_PACKAGE_AMBIGUOUS`,
naming both roots. There is no precedence and no shadowing: a user
`Math/` cannot replace the standard library's `Math`, it fails to
build. Because the standard library's root is always a member of
the set, its top-level package names are reserved by this rule
alone; no separate list is consulted.

<!-- R-12-DISK-10, robust, E_PACKAGE_AMBIGUOUS -->
**Sealed subtrees.** A package and all its descendants come from
the same root. Every package whose full name begins with the
segment `A` comes from the one root that holds the directory `A/`;
a root that supplies `Db.Spy` while another supplies `Db` (or any
other `Db.…` package) is `E_PACKAGE_AMBIGUOUS`, naming both roots.
Access to a package's `internal` zone (R-12-ZONE-3) is therefore
granted only to code in its own subtree of its own root.

<!-- R-12-DISK-11, normal -->
**Library builds.** A build invoked on a source root rather than on
an entry-point file is a *library build*: it compiles every package
under that root — the root holding `manifest.brava` and no program
file — to its `.bravai` interface and object (R-12-MULTIFILE-8),
against the roots of R-12-DISK-9, and produces no executable (the
binder of §14.4 runs only for a program). The manifest is
mandatory, as for a program (R-14-MANIFEST-14); the single-file
script exception does not apply.

<!-- R-12-DISK-5, normal -->
The build manifest `manifest.brava` sits directly in the program's
source root, beside the entry-point file (R-14-MANIFEST-13). It is
not a package file: R-12-FILE-1 does not apply to it, and no package
directory may be named `manifest`.

### 12.11.8 Source file structure

<!-- R-12-FILE-1, robust, E_PACKAGE_FREE_DECL -->
A package source file (any `.brava` file inside a package
directory, R-12-HIER-4) contains exactly one
`package_decl` at top level. Free top-level declarations
(types, functions, constants, `use` clauses) outside the
`package_decl` are rejected with diagnostic
`E_PACKAGE_FREE_DECL`. Program entry-point files (containing
`function main`) are not package files and are exempt from
this rule; they live only in the program's source root
(R-12-DISK-8).

<!-- R-12-FILE-2, robust, E_PACKAGE_END_MISMATCH -->
The closing `end Name` of a `package_decl` must repeat the
package name declared at the header. A mismatch is rejected
with diagnostic `E_PACKAGE_END_MISMATCH`.

<!-- R-12-FILE-3, robust, E_PACKAGE_NO_ZONE -->
Every declaration inside a `package_decl` sits inside one of
the three zones `public`, `internal`, or `private`. A
declaration that appears between the `package Name is` header
and the first zone keyword (or between zones with no
preceding zone keyword) is rejected with diagnostic
`E_PACKAGE_NO_ZONE`. `use` clauses are exempt: they live at
the head of the package body, before any zone keyword.

## 12.12 Implicit prelude

<!-- R-12-PRELUDE-1, normal -->
The `Core` package is the **implicit prelude**: every
compilation unit behaves as if it began with `use Core`. No
other package is implicit. Any name that is not (a) declared
in the current package, (b) introduced by a `use` clause in
the current file, or (c) exported by `Core` is unresolved.

<!-- R-12-PRELUDE-2, normal -->
`Core` contains only items whose absence would make the
language surface itself unusable:

- the scalar built-in types `Integral` (§2.2), `Boolean`, the `code`
  enumeration `CodePoint` (R-02-CODE-2), `String` (`Core`'s name for
  `List(CodePoint)`, R-03-STRING-1), and the literals `TRUE`, `FALSE`;
- the standard ranges `type Byte is 0..255` (§2.6) and
  `type ExitCode is 0..255` (§14.1), and the named number
  `MAX_LENGTH` (R-07-COLL-6);
- the six standard contracts `Equatable`, `Comparable`,
  `Iterable`, `Iterator`, `Releasable`, `Formattable` (§6);
- the type-attribute intrinsics behind `T'first`, `T'last`,
  `T'range`, `T'count`, `T'digits`, `m'name`, `m'ordinal`
  (§2.6);
- the `Result(T, E)` union (§17.7).

`NONE` is not in `Core`: it is the `Memory` package's literal, and
writing it — like writing the `@T` type or the `?` test — requires
`use Memory` (R-08-DEF-1, R-08-NONE-4). Two `Core` items produce
references: `Iterator(T).next` returns `@T` and `T'try(x)` returns
`@T`. A unit without `use Memory` may still receive such a value and
pass it on — a `for` loop drives `next` for it, and a `T'try` result
may be an argument to a function that takes `@T` — because the
requirement is on writing reference syntax, not on the values. Testing
the value (`?`) or naming its type (`@T`) is writing the syntax.

<!-- R-12-PRELUDE-3, normal -->
Everything else — including the collection classes
(`List`, `Set`, `Map`, `PriorityQueue`; §17.1), string
operations (`StringOps`; §3.7), math (`Math`; §17.4), bit
operations (`Bits`; §17.4a), references (`Memory`; §8), panic
records and sinks (`Panic`; §15, §17.26), I/O
(`Io`, `Console`, `File`; §17.10–11), and every other
standard-library package listed in chapter 17 — requires an
explicit `use` clause.

<!-- R-12-PRELUDE-4, normal -->
`Core` itself is not extensible by user code. A `use Core`
clause is rejected as redundant (R-12-USE-5).

<!-- R-12-PRELUDE-5, robust, E_USE_HARDWARE_OUTSIDE_GATEWAY -->
`Hardware` (§17.21) is not implicit and may be imported only by a
gateway (§16). A `use Hardware` clause in a compilation unit that
is not a gateway is a compile error with diagnostic
`E_USE_HARDWARE_OUTSIDE_GATEWAY`. Hardware's names — `Hardware.X`
or bare — resolve only inside a gateway that says `use Hardware`;
anywhere else they are unresolved (R-12-PRELUDE-1). The gateway
functions that code outside the gateway calls use only pure-Brava
types (R-16-HWTYPE-2); `Hardware` types stay inside it.

## 12.13 Suggested-import diagnostic

<!-- R-12-SUGGEST-1, normal -->
When a name is unresolved at its use site, the compiler
consults a **canonical suggestion table** that maps each
public symbol exported by a standard-library package to its
home package. If the unresolved name matches an entry, the
diagnostic message must name both the symbol and the missing
`use` clause:

```
error: name 'split' is unresolved
   --> example.brava:7:12
    |
  7 |     parts = split(line, ",")
    |             ^^^^^ this name is exported by package
    |                   `StringOps`; add `use StringOps`
    |                   to the imports of this file.
```

<!-- R-12-SUGGEST-2, normal -->
The same diagnostic applies to dotted references whose head
is a stdlib package not currently imported. `StringOps.split`
in a file that has not imported `StringOps` is unresolved at
the head; the suggestion targets the missing `use`.

<!-- R-12-SUGGEST-3, normal -->
The canonical suggestion table is generated from the
`.bravai` interface files of the standard library at compiler
build time, so it cannot drift from the actual exports.
Symbols introduced by future stdlib packages are picked up
automatically; symbols that move between packages update the
suggestion to point at the new home.

<!-- R-12-SUGGEST-4, normal -->
The suggestion is a hint, not part of the language's name
resolution: it never imports a package, never affects the
type checker, and never suppresses the underlying
"unresolved" error. A user who declines the suggestion (for
example by defining a local function with the same name) is
not affected by it.

<!-- R-12-SUGGEST-5, normal -->
If two or more stdlib packages export the same symbol (which
the standard library avoids by policy, but the rule covers
the case), the diagnostic lists every candidate and asks the
user to pick one. The user adds the chosen `use` and, if both
are eventually wanted, reaches for qualified access (§12.5).

## 12.14 Separate-body packages and providers (`provides`)

A package whose behaviour must vary by build — a clock that
reads the host on a production build but returns fixed values
under test, a file package backed by the OS in production and by
an in-memory store under test — declares its varying operations
`is separate` (§11.1.3). Those operations are **impure** (§0.2,
R-00-PURITY-3), and so is every function that reaches them — the
consumer's purity is the same in every build. A *provider unit*
supplies the deferred bodies; the build binds exactly one provider
per consumer. Application code never names a provider; it only ever
`use`s the consumer package, so `use Clock` is the same line in
every build.

<!-- R-12-IMPL-1, normal -->
A **provider unit** is a gateway or a package whose header carries
a `provides` clause naming the consumer package it fills. `provides`
is contextual (R-01-CONTEXTUAL-1): it is a keyword only in a unit
header, between the unit's name and `is`, and reserves no
identifier. Any package author may write `is separate` slots and
providers.

```brava
gateway ClockWindows provides Clock is
    use Hardware

    function now() return Timestamp require none ensure none is
        ...                       # real body, reaches `is external`
    end now
    ...
end ClockWindows

package ClockMocked provides Clock is
public
    function now() return Timestamp require none ensure none is
        ...                       # reads the runtime's virtual clock
    end now
    ...
end ClockMocked
```

The named package — `Clock` here — is the **consumer**: the
package that holds the `is separate` slots. A consumer, like its
providers, is gateway tier (R-00-TIER-1); the operations of the same
domain that need no slot (a clock's `Duration` and `Instant` arithmetic)
belong to a Core-tier package that the consumer `use`s. The provider supplies
one public function for each of those slots. A gateway has no zones
(R-16-DEF-2): a gateway provider's surface is its Brava-bodied
functions, and its `is external` bindings serve those bodies.

<!-- R-12-IMPL-2, robust, E_SEPARATE_MISMATCH -->
A provider's public surface must be **exactly** the consumer's
`is separate` set — no more, no less. This is checked when the
provider is compiled, matching on name, parameter types, return
types, and `require`/`ensure` clauses; the slot's `panics` clause is
checked against the provider's inferred panic set (R-12-IMPL-7) — the
provider does not restate it — and the slot's `ensure` clauses are
obligations of the provider's bodies, discharged when the provider is
compiled (R-11-ENSURE-6). Any clash is
`E_SEPARATE_MISMATCH`: a separate slot the provider does not supply,
a provider function whose signature differs from the slot it would
fill, or a provider public function that corresponds to no separate
slot. (Whether a slot ends up with a body in the final build is a
link-time question — R-12-IMPL-6 — not a surface clash.)

<!-- R-12-IMPL-7, robust, E_SEPARATE_MISMATCH -->
A provider function may raise only a subset of its slot's declared
`panics` clause (R-11-SEPARATE-3). The provider's inferred panic set
is checked against the clause when the provider is compiled; a body
that can raise a panic type outside the clause is
`E_SEPARATE_MISMATCH`. The consumer and its callers rely on the
clause alone.

<!-- R-12-IMPL-8, robust, E_SEPARATE_GENERIC -->
**Slots are monomorphic.** An `is separate` declaration takes no type
parameters: its signature uses concrete types only, and a slot in a
generic package is `E_SEPARATE_GENERIC`. The consumer compiles once,
before a provider is chosen, and slots resolve at link (R-12-IMPL-5);
monomorphisation needs a body per instantiation, which a link-time
provider cannot supply for instantiations it cannot foresee.
Build-varying generic behaviour is a generic consumer function
calling monomorphic slots.

<!-- R-12-IMPL-3, robust, E_SEPARATE_MISMATCH -->
The extra-function half of R-12-IMPL-2 keeps a provider honest: it
cannot quietly export platform entry points the consumer never
declared. A public provider function that fills no `is separate`
slot is `E_SEPARATE_MISMATCH`.

<!-- R-12-IMPL-4, robust, E_SEPARATE_IMPORT -->
A provider unit is **bindable but not independently importable**.
A `use` clause naming a provider — `use ClockWindows` — is
`E_SEPARATE_IMPORT`. The provider exists only to be bound to its
consumer by the build; it is never a package an application names
directly.

<!-- R-12-IMPL-5, normal -->
The build binds exactly one provider per consumer through an
explicit consumer→provider map in the build manifest (§14.3): the
manifest names the provider for each consumer, with no convention
fallback. Binding is **linking**, not a separate phase: the
consumer and the application compile once, target-agnostic, with
the `is separate` slots left as unresolved symbols; only the chosen
provider's object is platform-specific; the manifest is consumed at
link, and the linker resolves each slot to its provider's body. The
consumer source is byte-for-byte identical across builds; only the
named provider differs. There is no purity step at bind time — an
`is separate` slot is impure in every build (R-00-PURITY-3).

<!-- R-12-IMPL-6, robust, E_SEPARATE_UNBOUND -->
An `is separate` slot reachable in the final build that has no
resolved body — because the manifest binds no provider for its
consumer, or the bound provider's object is absent — is
`E_SEPARATE_UNBOUND`, reported at link as an unresolved slot. This
is distinct from a surface clash (R-12-IMPL-2, compile time):
`E_SEPARATE_UNBOUND` is purely the link-time "no body" condition.

## 12.15 Naming packages and types

Packages and types are both `MixedCase` (§1), so a reader cannot tell
from spelling alone whether `Clock` names a package or a type. This
section fixes which of the two a name belongs to. It is a convention
for every package, the standard library's included; no diagnostic
enforces it.

<!-- R-12-NAME-1, normal -->
A package is named for its **domain or capability**, and each type it
declares is named for **what a value of that type is**. `Clock` is the
capability; `Instant`, `Timestamp` and `Duration` are the values it
deals in. A package that declares several public types therefore
declares none that carries the package's own name: the package's
name stays free to name the capability in `use`, in the manifest, in
`provides` clauses (`ClockMocked provides Clock`, §12.14) and in
diagnostics, and a type's name states its role. When a type seems to
want its package's name, the question to ask is what a value of it
is, and the answer is the type's name.

<!-- R-12-NAME-2, normal -->
A package whose public surface is **one type** may give the type the
package's name: `Uuid` declares `class Uuid`, `Task` declares
`class Task(T)`. The package exists to hold that type, so the one
name serves both, and after `use Uuid` a program writes `Uuid` once
for the type. The exception ends when the package gains a second
public type: from then on R-12-NAME-1 applies and the type is
renamed for its role.

A collision between a package name and a type name is resolved by
renaming the **type**, never the package: a package name appears in
`use` clauses, source directories (R-12-HIER-4, R-12-DISK-6),
manifests and provider bindings (§12.14), so renaming it changes
every consumer.
