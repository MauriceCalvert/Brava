@echo off
:: rt.bat - bring the default runtime (Runtime\runtime.units) up to date.
::
:: The runtime is a tree of packages under Runtime\, each built as its own
:: unit (docs\implement\runtime_units_plan.md) by bravac's runtime builder
:: (cmd\bravac\rtbuild.go): a unit whose sources and dependencies are
:: unchanged is reused, and the store check and the stack profile are redone
:: only for units whose module changed.
::
:: The other variants (dwarf, linux-x86_64, linux-x86_64/dwarf, none, check,
:: avxfma, and the guarded debug-heap runtime) are built on demand, the
:: first time a build links one, under a per-variant lock. `rt.bat all`
:: builds them all now; `rt.bat NAME` one of them.
setlocal
set VARIANT=%~1
if "%VARIANT%"=="" set VARIANT=default
"%~dp0bin\bravac.exe" --build-runtime %VARIANT%
if errorlevel 1 (
    echo FAIL: runtime %VARIANT%
    exit /b 1
)
echo OK: runtime %VARIANT%
exit /b 0
