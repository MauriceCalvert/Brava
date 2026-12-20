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
