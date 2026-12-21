# 09. Packages and modules

A Brava package is the unit of separate compilation, the unit of
visibility control, and the unit of dependency. This chapter covers the
shape of a package body, the three visibility zones, imports and
aliasing, the program entry point, and the rules for package structure
that keep the surface small.


## 1. Zones group declarations by visibility

**The problem.** Java, C#, and C++ require an access modifier on every
declaration (`public`, `private`, `protected`, `internal`). The modifier
is repeated on every member of every class and every field of every
structure. The repetition is noise — a class with twelve public methods
carries the word `public` twelve times.

**The chosen solution.** Brava groups declarations into visibility
zones within a package body. A zone applies to every declaration
following it, until the next zone header or `end`.

```brava
package Geometry is
public

    function distance(a: Point, b: Point) return Coordinate
        require none
        ensure  none
    is
        ...
    end distance

    function midpoint(a: Point, b: Point) return Point
        require none
        ensure  none
    is
        ...
    end midpoint

internal

    function dot(a: Vector, b: Vector) return Coordinate
        require none
        ensure  none
    is
        ...
    end dot

private

    function cached_inv_sqrt(x: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end cached_inv_sqrt

end Geometry
```

Three zones, each optional, each appearing at most once per source
file, in fixed order:

- **`public`** — visible to every package that uses this one.
- **`internal`** — visible to the package itself (including sibling
  files of a multi-file package) and to its hierarchical children
  (`Db.Transaction` sees `Db`'s internal zone).
- **`private`** — visible only within the declaring source file. In a
  multi-file package, a `private` declaration in one file is invisible
  even to sibling files of the same package (§12.11.4).

**Why fixed order.** The reader's questions are ordered: first "what is
the public API?", then "what do descendants additionally see?", then
"what is hidden?". The zone order answers them in that order. Out-of-
order zones, repeated zones, or any interleaving is a compile error —
the rule is grammatical, not stylistic. Every Brava package reads the
same way.

Classes follow the same public-first order — `public` then `private`,
each at most once (§7.1) — but have no `internal` zone at all. Helpers
that several types in one package share are free functions in the
surrounding package's `internal` zone, not class members. One reading
order everywhere: API first, hidden machinery last.


## 2. Internal zone transitivity

**The problem.** A family of related packages often needs to share
implementation helpers that no external code should see. Without a
hierarchical visibility concept, the choice is "expose everything in
`public` and document that external code shouldn't touch it" or
"duplicate the helpers in every package that needs them".

**The chosen solution.** A package's `internal` zone is visible to its
hierarchical children: `Db.Transaction` sees `Db`'s internal zone, and
the rule applies again at each level down the hierarchy.

`private` remains strictly file-local: not even sibling files of the
same package see it, let alone children.

```brava
package Db is
public
    class Connection is ... end Connection
internal
    function serialise_error(e: DbError) return String
        require none
        ensure  none
    is
        ...
    end serialise_error
private
    function compress_header(h: Header) return List(Byte)
        require none
        ensure  none
    is
        ...
    end compress_header
end Db


package Db.Transaction is
    use Db      # sees Db's public + internal

public
    function begin_tx(c: Connection) return Transaction
        require none
        ensure  none
    is
        # Can call Db.serialise_error (internal, visible to children)
        # Cannot call Db.compress_header (private, file-local)
        ...
    end begin_tx
end Db.Transaction
```

**Why.** Internal zones with transitive descendant visibility replace
the "friend" mechanism in C++, the `internal` modifier in C#, and
package-level access in Java. A hierarchical package name encodes the
intended relationship, and the compiler enforces it. Since the
namespace became the source tree (§13), the relationship is also a
fixed place: a descendant must come from the same root as its
ancestor, so `internal` reaches exactly one subtree on disk and no one
can gain access by creating a child directory on another root.


## 3. Single definition per function

**The problem.** Ada requires a separate `package` spec file (with
signatures) and `package body` file (with implementations). Every
public function appears in both. Changing a signature means editing two
files. The split served separate compilation from the spec file alone.

**The chosen solution.** A function is declared once, with
its body, in the zone that controls its visibility.

```brava
package Math is
public
    function sqrt(x: Coordinate) return Coordinate
        require none
        ensure  none
    is
        ...
    end sqrt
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

Separate compilation works through `.bravai` interface files, which the
compiler generates automatically (§12.11.6). No manual spec/body split
is required.

**Why.** The split was a solution to a problem that no longer exists.
Modern compilers see multiple files. Brava's two-pass compilation
(§12.7 resolves every package-level name before checking bodies)
visits the whole package, generates an interface artefact, and uses
that artefact for downstream packages that `use` this one. The
programmer writes each function once.


## 4. Importing with `use`

**The problem.** Every language needs syntax to bring another module's
names into scope. Options range from Python's selective import
(`from math import sqrt, pi`) to Java's package-path qualifier
(`java.util.Map`) to Rust's `use` tree.

**The chosen solution.** `use` imports the entire public zone of a
package. Its public names become directly usable; qualified access
(`Clock.now()`) is always available and is how collisions between two
imported packages are resolved (§12.5). One `use` clause may name
several packages, comma-separated — pure shorthand for one `use` per
name:

```brava
package Telemetry is
    use Clock, Net.Http, Json

public
    function report(reading: SensorReading)
        require none
        ensure  none
    is
        now: Time = Clock.now()
        body: String = Json.encode(SensorEvent(reading, now))
        Net.Http.post("https://telemetry.example.ch/ingest", body)
    end report
end Telemetry
```

`use` brings in the whole public zone in one form; collisions are
handled by aliasing (§5 below) or by qualified access. Selective
imports (`use Math (sqrt, pi)`) were considered and rejected — the
public zone is already the package's contract, and re-curating at
every import site duplicates the decision.

**Why `use` imports the whole public zone.** The public zone was
already curated at the package-author end. Re-curating at every import
site duplicates the decision. Qualified access preserves unambiguous
origin.


## 5. No aliased imports

**The problem.** Hierarchical package names can be long
(`Graphics.Rendering.LowLevel.Raster`), and repeatedly qualifying a
long name at every call site is noise. Additionally, two packages may
export a name that the importing package wants to use from both.

**The chosen solution.** A `use` clause is `use Name` and nothing
else — there is no rename. A package has exactly one name everywhere
it appears. Name collisions between two imported packages are
resolved by qualified access (§12.5):

```brava
use Math
use Physics

straight = Math.distance(a, b)
straight = Physics.distance(a, b)
```

Long hierarchical names rarely bite in practice, because `use` makes
the public names directly usable — the qualified form is needed only
on collision, and a collision between two deep hierarchies is a hint
that the importing package is reaching too far down.

**The rejected alternative.** `use Math.Trig as Trig` — the rename
syntax of Python and Haskell — was considered and rejected. An alias
makes the same package appear under a different name in every file
that imports it: `grep` for `Math.Trig` no longer finds its uses, two
files reading identically may mean different packages, and reviewers
must hold a per-file rename table in their heads. The cost of the
occasional long qualifier is smaller than the cost of breaking the
one-name-one-package property.


## 6. Imports form a DAG

**The problem.** If package A uses B (directly or transitively) and B
uses A, the compiler cannot schedule compilation coherently. Cyclic
imports also indicate a design problem: two packages that each depend
on the other are probably one package split across two files.

**The chosen solution.** Package dependencies form a directed acyclic
graph (DAG). Cyclic imports are a compile error. The reported error
names the cycle so the programmer can see which dependency to break.

```
Error: cyclic package dependency
  Db depends on Db.Transaction (line 7)
  Db.Transaction depends on Db (line 3)
Factor the shared types or contracts into a third package that both A
and B depend on.
```

**Why.** Standard acyclic-dependency rule, enforced at compile time.
The workaround — factor shared material into a third package that both
A and B depend on — is a design improvement, not a workaround.


## 7. The entry point is `main`

**The problem.** Every program needs an entry point. Ada uses a main
procedure designated by the linker; C uses the function literally named
`main`; Go uses a `main` function in a `main` package. Package-level
`begin … end` blocks (as in Pascal) were considered; they required the
`begin` keyword, which is absent from Brava (Chapter 07).

**The chosen solution.** A Brava program's entry point is a function
named `main` in an entry-point source file. Entry-point files are not
package files — `main` is a free top-level function, exempt from the
package-envelope rule (§12.11.8):

```brava
use Telemetry, Args

function main() return ExitCode
    require none
    ensure  none
is
    case load_config(arg(1)) is
        when Ok
            run_until_signal(result.value)
            return 0
        when Err
            Io.print_error_line(f"config: {result.error.reason}")
            return 1
    end case
end main
```

- `main` takes no parameters. It either has no return type or returns
  an `ExitCode` (`0..255`) that becomes the program's exit code (§14.1).
- With no return type, normal return exits with code 0.
- Command-line arguments come through the `Args` package (§17.13).
- An unrecovered panic walks the panic-sink stack and terminates with
  exit code 134 (§15.1.1); a sink may set another code in its
  `SinkResult`.
- Packages may define a function named `main` — those are ordinary
  package functions with no special status.

**Why.** `main` is an ordinary lowercase function using the standard
function form. No new keyword, no package-level construct other than
what already existed. The build designates one entry-point file; the
compiler expects `function main()` there and links it.


## 8. Gateway packages: same shape, different role

A gateway is declared with `gateway Name is … end Name` instead of
`package Name is … end Name`. Otherwise the structure is familiar —
imports, single definitions per function. The differences are:

- A gateway may contain `is external` and `callback` declarations.
  Non-gateway packages may not. `is intrinsic` is also a gateway form,
  with one carve-out: an intrinsic on Brava's normative allowlist may
  be bound inside a package and stays pure (§16.9.9).
- A gateway may `use Hardware` for platform-specific types. Non-gateway
  packages may not.
- A gateway's Brava-facing functions present only pure Brava types.
  Hardware types are confined to `is external` / `callback` / C-export
  signatures and the gateway's internals (§Chapter 12).

Client code does not see any difference at the call site:

```brava
use Net
use Hash

body: List(Byte) = Net.Http.get_body("https://example.com")
digest: List(Byte) = Hash.sha_256(body)
```

Both `Net.Http` and `Hash` are gateway packages, but `Net.Http.get_body`
takes a `String` and returns `List(Byte)` — pure types — and
`Hash.sha_256` takes `List(Byte)` and returns `List(Byte)`. The gateway
boundary is invisible at the call site.

**Why.** The gateway/package distinction matters to the compiler
(purity analysis, `use Hardware` restriction, C-interop rules) and to
the audit reader ("which packages touch the outside world?"). It does
not matter to the calling programmer, who simply uses the public API.


## 9. Packages hold constants, not variables

**The problem.** Mutable state at package level is a global variable
under another name. It is shared by every caller and every task, and a
function that reads it depends on hidden state.

**The chosen solution.** A package declares constants only, in every
zone, each evaluated at compile time (§12.3, §12.9). Long-lived mutable state
lives in a task's locals and is reached through channels — the
resource-actor pattern (§13.2.2, §16.10).

**Why.** The rule used to forbid variables only in the `public` and
`internal` zones, so by omission a `private` zone could hold global
mutable state. A function using it touched neither a gateway nor an
`is separate` slot and was classified pure while depending on hidden
state — undermining compile-time evaluation, parallel queries and
mock-free testing. The state was shared across tasks, contradicting
the immutability of shared state (§0.3), and it was exactly the
process-global mutable cell that §16.10 forbids gateways to launder
through C — achieved without C. With constants only, the impure leaves
of the purity analysis (gateways and `is separate` slots) are complete
by construction (§0.2).

The `use Memory` requirement is unaffected: only `Core` is implicit
(§12.12, R-12-PRELUDE-3), and `use Hardware` is legal only in a
gateway (R-12-PRELUDE-5).

## 10. Reproducible compile-time evaluation

**The problem.** Package constants are evaluated at compile time
(spec §12.9), and with no package-level variables every package-level
declaration is a constant, so compile-time evaluation carries real
weight. The specification did not say what happens when an initialiser
panics; the step limit was implementation-defined, with an undefined
"operation" and a compiler flag to raise it, so the same source could
build under one compiler or setting and fail under another; and nothing
forbade a `Releasable` constant, which no `with` can consume.

**The chosen solution**. Compile-time evaluation uses the run-time
core semantics — exact integers, the same range checks, soft-float IEEE
identical to the target. A constant has a value or the program does
not build: a panic is a compile error naming the constant. The step
(an operator, a call or a loop iteration) and an allocation unit (an
element, a code point or a value created) are defined by the language,
with normative defaults (10,000,000 steps, 2^26 units); a different
limit is a build-manifest field, never a command-line flag. `Releasable`
constants are rejected.

**Why.** Recording limits in the manifest makes them travel with the
source, so a build is reproducible from the tree alone. Defining the
units on the core semantics, not on host memory or time, makes the
outcome independent of the machine that compiles. The manifest itself
is evaluated under the defaults, which breaks the circularity of a
limit read from the file it governs.


## 11. Multi-file packages: file order is unobservable

**The problem.** A package may span several files in its directory
(§12.11). The specification read them in alphabetical order and called
any program whose meaning depended on that order "ill-formed", with no
diagnostic — a miniature of C's "undefined, no diagnostic required".
Same-named `private` declarations in two sibling files were left
unspecified: the zones were a union (R-12-MULTIFILE-4) yet `private` was
file-local (R-12-VIS-PRIVATE-CROSS-FILE).

**The chosen solution**.
File order is unobservable by construction (R-12-MULTIFILE-10). A
`private` name lives only in its file's scope, so sibling files may each
declare one of the same spelling (R-12-MULTIFILE-11); a `private` name
may not reuse the spelling of a `public` or `internal` name of the same
package (R-12-MULTIFILE-12, `E_SHADOW`).

**Why.** With pure constants evaluated in dependency order and no
package-level variables (§9), there is nothing left whose value could
depend on file order: the "ill-formed" clause described a program that
can no longer be written, so it is deleted rather than diagnosed.
File-scoped privates let two files keep their own helpers without
coordinating names; forbidding a private from reusing a package-wide
name keeps one spelling meaning one thing across the files of a package,
as R-11-SHADOW-1 does for nested scopes.


## 12. Only reachable code in the executable

**The problem.** DO-178C forbids dead code in a delivered executable.
"The linker probably removed it" is not evidence, and link-time
optimisation, which would also drop unused code, decides inside LLVM
with no record traceable to source.

**The chosen solution**. Each function and constant gets its own
section, and each package interface records what each one references
(spec R-12-MULTIFILE-13). A binder follows those references from `main`
and the runtime's named fixed roots, writes a reachability report, the
linker discards every other section, and the executable's symbol table
must equal the report exactly (§14.4). A program that calls only `sin`
gets `sin`, its reduction routine, its tables and the integer helpers
it uses.

**Why.** The decision stays in Brava and LLVM does the mechanics; the
symbol check catches linker surprises and reference-list errors alike,
so the linker is checked, not trusted — the precedent is GNAT's binder.
Brava makes reachability tight by construction: packages have no
initialisation state (§9), so importing one costs nothing until it is
used; shared tables are separate constants; function values are formed
only by naming a top-level function, so a taken value is an ordinary
reference. The word is "dead-section elimination", never "garbage
collection": nothing runs at run time.


## 13. The namespace is the source tree

**The problem.** Chapter 12 half-trusted the folder structure. It
offered two disk forms (`Name.brava` or `Name/`), which needed an
ambiguity rule and a precedence rule — Rust's `foo.rs` versus
`foo/mod.rs` mistake. Roots were searched in order and the first hit
won, which is Python's shadowing: a user `Math/` on an earlier root
silently replaced the standard library's. Directory names matched
package names case-insensitively, so the same tree meant different
things on NTFS and ext4. The dot was called "organisational, not
semantic" while children got `internal` access — access open to anyone
able to create a child directory on any root. Import cycles were
rejected only by this chapter (§6), and a package's own declaration
against an imported name was unspecified.

**The chosen solution**. A package is a directory, always; its name is its path
from its root and the header is a check (R-12-HIER-4). Names match
exactly, case included, and case-only siblings are an error
(R-12-DISK-6). A root holds programs and the manifest only; every
directory with `.brava` files is a package (R-12-DISK-8). The roots —
the source root, the standard library and the manifest's `roots` — are
an unordered set whose package names must be disjoint (R-12-DISK-9),
and a subtree is sealed to its root (R-12-DISK-10). Visibility is
distance on disk: file, subtree, everyone who says `use`. Every entity
has one canonical name, with no renames or re-exports (R-12-HIER-5);
imports are acyclic, parent and child included (R-12-USE-6); and a bare
name resolves against one flat set, so anything but exactly one hit is
`E_NAME_AMBIGUOUS` (R-12-COLL-2).

**Why.** Go patches descendant access with a magic `internal/` name and
Rust with the crate boundary; sealing uses a boundary that already
exists, the root. Renames and re-exports (Ada, Rust) give one entity
several names, so a reviewer cannot trace a use to its definition by
name alone. With one flat resolution set, adding a declaration anywhere
never changes the meaning of existing code; at worst it stops that code
compiling. The namespace becomes a pure function of the directory
listing, the package headers, the `use` clauses and the manifest:
computable before any body is parsed, checkable by a small tool, and
hashable into the build record. Flat names suit a community that
vendors a few audited Brava libraries; a clash between two of them is
caught at build time and resolved deliberately.


## Summary

| Concept | Mechanism | Spec |
|---|---|---|
| Visibility | `public` / `internal` / `private` zones in fixed order | §12.2 |
| Hierarchy | `internal` visible to every descendant (same root); `private` file-local | §12.2, §12.11.4 |
| Namespace | A package is a directory; roots an unordered disjoint set; exact names; one flat resolution set | §12.6, §12.5, §12.11.7 |
| Function declaration | Single definition in its zone, no spec/body split | §12.1 |
| Import | `use PackageName` (brings in whole public zone; comma-list form) | §12.4 |
| Collisions | Qualified access; no import aliasing | §12.5 |
| Cyclic imports | Compile error, `E_IMPORT_CYCLE` | §12.4 |
| Entry point | `function main() is …` in the entry-point file | §14.1, §12.11.8 |
| Gateway | `gateway Name is …` — similar structure, extra capabilities | Chapter 12 |
| Package state | Constants only, every zone; state lives in tasks | §12.3 |
| Multi-file packages | File order unobservable; `private` per file, never reusing a package-wide name | §12.11 |
| Reachable code | Per-symbol sections, reference lists, binder report, dead-section elimination, exact symbol check | §12.11.6, §14.4 |
