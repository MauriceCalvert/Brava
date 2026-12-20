# Evidence for the trusted base of Math (R-17-MATH-15)

`report.md` states what was tested, how, and the result; `kernel_versions.json`
records the kernel sources (SHA-256 per group, `kernel_version.py`) the report
vouches for. `python verification/tools/crmath/kernel_version.py --check` (a
`ci.bat` gate) fails when a kernel source changes without this evidence being
regenerated. None of the runs below is part of `ci.bat`.

## Regenerating

From the repository root, after `build.bat` (the runtime object and bravac
must be current). `$B` is any scratch directory, `$X` its Windows form for the
Python drivers. Heavy runs use at most 8 worker processes at idle priority;
do not run them beside a `ci.bat` / `brava-verify` run.

1. Build the two harnesses (qualification tools, built with `--prove=false`):

       for h in exhaust32 sweep; do
         llvm_compiler/bin/bravac.exe --prove=false --stdlib standard_source --out $B \
           --opt "C:\Program Files\LLVM\bin\opt.exe" --llc "C:\Program Files\LLVM\bin\llc.exe" \
           --link --linker "C:\Program Files\LLVM\bin\lld-link.exe" \
           --runtime llvm_compiler/Runtime/runtime.obj --exe $h verification/tools/crmath/$h.brava
       done

2. Exhaustive binary32, every one-argument kernel, all 2^32 inputs (about
   1 to 2 hours with 8 workers):

       python verification/tools/crmath/exhaust32.py run $X/exhaust32.exe \
         sin cos tan asin acos atan exp ln log2 log10 cbrt --jobs 8

3. The reference's libm against mpmath (the margin assumption; minutes):

       python verification/tools/crmath/exhaust32.py sample 100000 \
         sin cos tan asin acos atan exp ln log2 log10 cbrt

4. Sampled runs: binary32 `atan2`, `power` (10^6 pairs each) and every
   binary64 function (10^5 random arguments plus the hard cases; minutes):

       python verification/tools/crmath/sweep.py $X/sweep.exe all --jobs 8

5. Record the versions and update `report.md` from the JSON results in this
   directory:

       python verification/tools/crmath/kernel_version.py --write
       python verification/tools/crmath/make_report.py
