@echo off
rem verification/ci.bat — minimal CI orchestrator, replaces brava-ci.
rem
rem Builds the four verification binaries and the bravac compiler, runs
rem the LLVM-backend core verifier. The tracking system is retired (archived).
setlocal
rem Usage: ci.bat [--workers N]  (N is passed to brava-verify and the
rem examples check; default: the verifier's own default).
set VERIFY_ARGS=
if /i "%~1"=="--workers" (
    if "%~2"=="" ( echo ERROR: --workers needs a value & exit /b 1 )
    set VERIFY_ARGS=--workers %~2
    set BRAVA_EXAMPLES_WORKERS=%~2
)
cd /d "%~dp0"
if not exist bin mkdir bin
go build -o bin\brava-verify.exe         .\brava-verify         || exit /b 1
go build -o bin\brava-directive_lint.exe .\brava-directive_lint || exit /b 1
go build -o bin\brava-bravafmt.exe       .\brava-bravafmt       || exit /b 1
go build -o bin\brava-lsp.exe            .\brava-lsp            || exit /b 1
go build -o bin\brava-prof.exe           .\brava-prof           || exit /b 1
cd /d ..\llvm_compiler
if not exist bin mkdir bin
set /p BRAVA_VERSION=<..\VERSION
if "%BRAVA_VERSION%"=="" ( echo ERROR: VERSION is missing or empty & exit /b 1 )
rem -buildvcs=false -trimpath: identical source gives an identical binary
rem whichever commit or worktree builds it (the Core and proof cache keys
rem hash bravac.exe); see llvm_compiler\ensure_bravac.ps1.
go build -buildvcs=false -trimpath -ldflags "-X main.languageVersion=%BRAVA_VERSION%" -o bin\bravac.exe .\cmd\bravac\|| exit /b 1
rem rt.bat rebuilds runtime\runtime.obj when it is older than any
rem runtime\*.brava source or rt.bat itself. The freshness gate
rem inside rt.bat keeps this call near-free when the cache is hot.
rem Must run after bravac (rt.bat invokes bravac) and before
rem brava-verify (which links consumer .obj files against
rem runtime.obj). Without this invocation, runtime.obj drifts
rem behind runtime\*.brava and brava-verify surfaces lld-link
rem undefined-symbol errors that look like semantic failures
rem (see work_status 2026-05-25 operator merge of resolver/r_f4a7d6).
call .\rt.bat                                                   || exit /b 1
rem rt_debug.bat: the guarded debug runtime `#@heap-live-max:` fixtures
rem link (docs/debug_heap.md); same freshness gate.
call .\rt_debug.bat                                             || exit /b 1
rem The Windows display worker the live R-17-DISPLAY-WIN fixtures run
rem (build.bat builds it the same way).
call .\bl.bat ..\tools\brava_display_windows\brava_display_windows.brava brava-display-windows >nul || exit /b 1
cd /d "%~dp0"
rem Build hygiene: fail if a stray bravac.exe exists outside the
rem canonical llvm_compiler\bin (retired go backend, old verification\bin,
rem root mirror) — strays shadow the real compiler and miscompile stale.
python check_bravac_singleton.py                                || exit /b 1
rem R-17-MATH-15: the trusted base vouches for one version of the Math kernels
rem (the SHA-256 of their sources). A kernel changed without its evidence being
rem regenerated (verification\tools\crmath\evidence\README.md) fails here.
python -I tools\crmath\kernel_version.py --check                || exit /b 1
rem Type-matrix generator regen-clean gate (matrixgen, step 10).
rem Regenerate the generated fixture subtree, then fail if it differs from
rem what is committed. matrixgen is deterministic, so a clean tree
rem regenerates byte-identically; any drift means a generated fixture was
rem hand-edited or the generator output was not re-committed after a change.
rem `go run` leaves no binary (build hygiene), and the regen also feeds the
rem brava-verify core run below with the canonical fixtures.
go run .\tools\matrixgen                                        || exit /b 1
rem The collection-function matrix fixtures (FX7, tools\collprobe.py) regenerate
rem from the committed model and rejected list; the drift check below covers them.
python -I tools\collprobe.py fixtures                           || exit /b 1
rem The scalar representation matrix fixtures (FX14, tools\scalarprobe.py)
rem likewise regenerate from the committed model and rejected list.
python -I tools\scalarprobe.py fixtures                         || exit /b 1
set MX_DRIFT=
for /f "delims=" %%i in ('git status --porcelain -- tests/core') do set MX_DRIFT=1
if defined MX_DRIFT (
    echo ERROR: matrixgen output differs from committed fixtures:
    git status --porcelain -- tests/core
    echo Run "go run .\tools\matrixgen" from verification\ then commit the result.
    exit /b 1
)
rem The collection-function matrix run (FX10): every case of tools\collprobe.py
rem compiles and prints the value the spec defines (or is rejected as the
rem model says), and runs again linked with the guarded debug heap, 2 and 4
rem rounds in one process: a growth of the live counted blocks (a leak) or a
rem debug-heap violation fails the gate. One bravac per job.
set CP_JOBS=4
if defined BRAVA_EXAMPLES_WORKERS set CP_JOBS=%BRAVA_EXAMPLES_WORKERS%
python -I tools\collprobe.py run --leak --jobs %CP_JOBS%          || exit /b 1
rem The scalar representation matrix run (FX14): every scalar kind x every
rem operation x the boundary values of tools\scalarprobe.py is rejected with
rem the spec's diagnostic, prints the spec's value or panics the spec's panic;
rem the printing cases run again under the guarded debug heap (leak /
rem exit-live, as collprobe). A wrong value, a missing or unexpected panic, an
rem accepted invalid program or an unlisted rejection fails the gate.
python -I tools\scalarprobe.py run --leak --jobs %CP_JOBS%        || exit /b 1
rem The collection-binding matrix (FX13, tools\bindprobe.py): every value kind
rem with a binding to a List, Set, Iterable or bounded slot (a range, an
rem Iterable object, a stream, a String, a Map, a bounded value) at every
rem binding position is rejected as the model says or runs, prints the
rem elements the spec defines and leaks nothing under the debug heap.
python -I tools\bindprobe.py run --leak --jobs %CP_JOBS%          || exit /b 1
bin\brava-verify.exe --backend llvm --layer core %VERIFY_ARGS%    || exit /b 1
rem W7 of docs/spec/design/rc_reliability.md: the debug heap at every gate. A fixed subset of
rem the core suite (debug_heap_gate.txt) runs again linked with the guarded
rem runtime; a use after free, double free, overflow or foreign pointer the
rem debug heap reports fails the gate. The whole suite runs so at phase
rem closes (brava-verify --debug-heap without --subset).
bin\brava-verify.exe --backend llvm --layer core --debug-heap --subset debug_heap_gate.txt --tag w7 %VERIFY_ARGS% || exit /b 1
rem stdlib_gate.py (brief 76): fail CI if any 2.7-in-scope stdlib
rem package stops compiling, or if the non-normative Testing package's
rem behavioural smoke regresses. The in-scope packages with chapter
rem fixtures are already behaviourally gated by the brava-verify run
rem above; this adds the explicit per-package compile-clean check and
rem the Testing smoke (Testing has no conformance rule of its own).
python stdlib_gate.py                                            || exit /b 1
rem examples_check.py: every program under examples/ must pass
rem bravac -check-only and then compile, lower and link (or be on the
rem allow-lists in the script, each with its finding in examples/failing.md);
rem programs whose .md gives an "## Expected output" block are run and diffed.
python -I tools\examples_check.py                               || exit /b 1
rem R-00-VERIFY-7 (finding #910): the Go proof layer agrees with the Lean reference
rem on every unit it proves (fixtures and examples); 0 disagreements to pass
cd /d "%~dp0..\lean\featherweight"
lake build featherweight                                         || exit /b 1
cd /d "%~dp0"
python -I tools\prove_agree.py                                  || exit /b 1
echo OK
