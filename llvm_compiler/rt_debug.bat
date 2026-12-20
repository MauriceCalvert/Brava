@echo off
:: rt_debug.bat - bring the guarded debug runtime (Runtime\runtime_debug.obj,
:: the -debug-heap build's) up to date.
::
:: bravac's runtime builder (cmd\bravac\rtbuild.go, buildDebugRuntime)
:: assembles it from the runtime's sources as one package (the guarded
:: allocator of runtime_debug_src\memory_debug.brava in place of memory, a
:: slot check before every element-slot access of the sequence accessors)
:: and builds it as one module at -O0 with debug information. Any build that
:: links it builds it first when it is stale, so this script is only for
:: building it ahead of time.
setlocal
"%~dp0bin\bravac.exe" --build-runtime debug-heap
if errorlevel 1 (
    echo FAIL: debug-heap runtime
    exit /b 1
)
echo OK: debug-heap runtime
exit /b 0
