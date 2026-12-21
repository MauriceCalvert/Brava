@echo off
rem build.bat — canonical compile-only path for project binaries.
rem
rem Mirrors verification\ci.bat's build steps without the verifier run
rem or tracking sync. Use this for iterative compiler work; use
rem verification\ci.bat for the canonical CI pipeline.
rem
rem Hand-run `go build` and `go install` are forbidden in this project
rem — they deposit stale binaries in wrong locations. See TODO.md
rem "Build hygiene".
setlocal
set ROOT=%~dp0
cd /d "%ROOT%verification"
if not exist bin mkdir bin
go build -o bin\brava-verify.exe         .\brava-verify         || exit /b 1
go build -o bin\brava-directive_lint.exe .\brava-directive_lint || exit /b 1
go build -o bin\brava-bravafmt.exe       .\brava-bravafmt       || exit /b 1
go build -o bin\brava-lsp.exe            .\brava-lsp            || exit /b 1
go build -o bin\brava-prof.exe           .\brava-prof           || exit /b 1
cd /d "%ROOT%llvm_compiler"
if not exist bin mkdir bin
set /p BRAVA_VERSION=<"%ROOT%VERSION"
if "%BRAVA_VERSION%"=="" ( echo ERROR: VERSION is missing or empty & exit /b 1 )
rem -buildvcs=false -trimpath: identical source gives an identical binary
rem whichever commit or worktree builds it (the Core and proof cache keys
rem hash bravac.exe); see ensure_bravac.ps1.
go build -buildvcs=false -trimpath -ldflags "-X main.languageVersion=%BRAVA_VERSION%" -o bin\bravac.exe .\cmd\bravac\|| exit /b 1
if not exist bin\brava_lldb mkdir bin\brava_lldb
copy /Y debug\brava_lldb\*.py bin\brava_lldb\ >nul || exit /b 1
rem rt.bat brings the default runtime (Runtime\runtime.units, its units'
rem bitcode) up to date through bravac's runtime builder, which reuses
rem every unit whose sources and dependencies are unchanged. The other variants (dwarf, linux-x86_64, none,
rem check, avxfma, the debug-heap runtime) are built on demand by the
rem first build that links one. Must run after bravac is built.
call .\rt.bat                                                   || exit /b 1
cd /d "%ROOT%"
rem The Windows display worker (R-17-DISPLAY-WIN-0), shipped beside
rem bravac as llvm_compiler\bin\brava-display-windows.exe; the Windows
rem display host launches it from beside the program's executable. Built
rem with the runtime above; bc.bat's incremental cache keeps a rebuild of
rem an unchanged worker cheap.
call llvm_compiler\bl.bat tools\brava_display_windows\brava_display_windows.brava brava-display-windows >nul || exit /b 1
rem Sync root brava-verify.exe to the canonical binary (per brief 16
rem stage 3 discipline). brava-verify resolves bravac via PATH-walk,
rem so the root mirror lets callers from anywhere find a fresh binary.
copy /Y verification\bin\brava-verify.exe brava-verify.exe >nul  || exit /b 1
rem Guard against stale root bravac.exe — there is no root mirror for
rem bravac. All wrappers (bv.bat, bc.bat, bcr.bat, rt.bat) point at
rem llvm_compiler\bin\bravac.exe; a root copy would be a footgun.
if exist bravac.exe del bravac.exe
rem Same guard for the relic bravac locations: the retired go backend and
rem the pre-restructure verification\bin. The only valid bravac binary is
rem llvm_compiler\bin\bravac.exe; stray copies shadow it and cause stale-
rem binary miscompiles. verification\check_bravac_singleton.py enforces this.
if exist verification\bin\bravac.exe del verification\bin\bravac.exe
if exist go_compiler\bin\bravac.exe del go_compiler\bin\bravac.exe
rem Same guard for stale verification\brava-verify.exe — there is no
rem verification mirror for brava-verify. The canonical is
rem verification\bin\brava-verify.exe; the root mirror is brava-verify.exe.
rem A copy at verification\brava-verify.exe is the footgun that brief 24
rem hit (stale binary passed a stale runtime path to bravac).
if exist verification\brava-verify.exe del verification\brava-verify.exe
echo OK
