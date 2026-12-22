# verification/

Brava's conformance suite and the tools that run it. Every normative rule
in the specification (`docs/spec/`) has a rule id such as `R-03-LITERAL-2`;
every rule has a fixture directory under `tests/core/<chapter>/<rule id>/`
with programs that must be accepted, programs that must be rejected with a
named diagnostic, and the output or panic each accepted program must
produce.

## Layout

```
verification/
  brava-verify/            # compiles and runs the fixture corpus
  brava-directive_lint/    # lint for test directive headers
  brava-bravafmt/          # format check for .brava files
  brava-lsp/               # language-server stub
  brava-prof/              # sampling profiler for Brava executables
  internal/                # shared Go packages
  tests/
    core/<chapter>/<rule>/ # one directory per normative rule
    core/claims/           # fixtures for the safety claims (C-n-m)
    core/acceptance/       # whole-program acceptance tests
    integration/           # integration tests
  diagnostic_codes.md      # every E_* code, with the rules it enforces
  ci.bat, ci.sh            # full pipeline: build, then the core run
```

Each chapter directory has an `INDEX.md` that lists its rules and fixtures.

## Building

From the repository root, `build.bat` (Windows) or `./build.sh` (Linux)
builds `bravac`, the runtime and these tools into `verification/bin/`.

## Running the verifier

A whole layer:

```
verification/bin/brava-verify --layer core
```

Only the rules a change touches, listed one directory per line (relative
to `verification/tests/core/`) in a text file:

```
verification/bin/brava-verify --layer core --subset rules.txt
```

One fixture:

```
verification/bin/brava-verify --single verification/tests/core/03_strings/R-03-LITERAL-2/pos.brava
```

The verifier writes its results to `runs/<tag>/<layer>/`: the stderr of
each test, a pass/fail manifest and coverage roll-ups.

### Where a fixture's time goes

A small compile-and-run fixture takes about 12 s of bravac and LLVM time on
an idle host (a larger one about 18 s):

| step | time |
|---|---|
| separate front-end run (`bravac <source>`, IR to stdout) | 2.8 s |
| the build's own front end, which lowers the Core units the program loads | 3.5 s |
| `opt` on the program and those Core units (7 runs) | 1.4 s |
| `lld-link`: whole-program LTO over the program and the runtime, one thread | 5.4 s |
| `llvm-dlltool` for the import libraries (2 runs) | 0.03 s |

The link needs no `llc`: its LTO is the code generation. It is also what the
fixture tests, so it is not reduced.

The verifier takes out the first row and most of the second and third:

- A compile-and-run fixture is built first, and the build is its front end. A
  separate front-end run is made only when the build fails or prints
  something, and its verdict then decides as it always did.
  `--separate-compile` makes the separate run for every fixture. A `link-fail`
  fixture makes none, because its build is the whole verdict.
- Each build starts with the Core units earlier builds compiled (the Core
  seed, `runs/_core-seed/`, kept from one run to the next): the verifier
  copies them into the build's own directory, and bravac reuses a unit only
  when its own freshness check passes (same sources, dependency interfaces,
  compiler binary and build configuration). A compile-only fixture that
  expects to compile is compiled from the seed first for the same reason.
  A fixture that reads a library of its own (`#@stdlib-path`, manifest roots,
  a package directory beside the source, `#@package-dir`) and a
  `--bravac-flag` run build without the seed, because bravac files a used
  package under its package name alone. `--core-seed=false` turns the seed
  off. bravac's `--core-cache` is not used: it proves every Core unit it
  files, and `Time` does not prove yet (#3241).

On 37 compile-and-run fixtures with two workers on a busy host the whole run
took 710 s before, 566 s with the build first, 475 s with the seed and
388 s with both (437 s on a cold seed). The run ends with a line saying how
many fixtures took each path.

## Fixture format

A fixture is an ordinary Brava program whose header comments carry `#@`
directives, which `brava-verify` reads. For example:

```
#@test_id:           T-03-LITERAL-2-pos
#@spec:              R-03-LITERAL-2
#@mode:              compile-and-run
#@expect:            run-pass
#@expect-stdout:     C:\Users\Alice\file.txt
```

`#@spec` names the rule the fixture tests. `#@mode` is usually
`compile-and-run` or `compile-only`. `#@expect` is the verdict (`run-pass`,
`run-fail`, `compile-pass`, `compile-fail`), and further directives give
the expected standard output line by line (`#@expect-stdout`), the
diagnostic code a rejected program must produce (`#@expect-diagnostic`,
catalogued in [`diagnostic_codes.md`](diagnostic_codes.md)) or the panic it
must raise (`#@expect-panic`). `#@prove: off` exempts a fixture from the
prover.
