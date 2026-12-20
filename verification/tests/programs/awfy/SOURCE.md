# Are-We-Fast-Yet: source

- **Upstream.** Are-We-Fast-Yet benchmark suite, Stefan Marr et al.,
  "Cross-Language Compiler Benchmarking: Are We Fast Yet?", DLS 2016.
  <https://github.com/smarr/are-we-fast-yet>, master branch snapshot
  (downloaded 2026-12-18).
- **Ported from.** `benchmarks/Java/src`, following the upstream suite's
  porting guidelines (`docs/guidelines.md` upstream).
- **Licence.** MIT (upstream `LICENSE.md`); the Java sources carry the SOM
  class-library MIT notice, reproduced below.

## Reference output

The upstream suite verifies each benchmark's result inside the benchmark
(`verifyResult`); a wrong result ends the run with an error. The harness
then prints the run summary, which is the expected stdout here.

Reference runs (2026-12-18), the AWFY Python port, run as `test.conf`
does:

```text
python -s -E benchmarks/Python/harness.py <Benchmark> 1 <inner>
```

with `<inner>` = 1 for every benchmark except CD (10). Each `<n>us` timing
in the output is written `0us`; nothing else is changed. The C++ and C#
ports (built locally) are a second reference when the speed comparison
lands.

## Upstream licence

```text
Copyright (c) 2001-2016 see AUTHORS.md file

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
```

## Native comparators (C++ and C#)

The reference outputs are cross-checked against upstream's C++ and C# ports,
which are also the speed comparison (plan R1). Both are built from an
out-of-tree copy of `benchmarks/C++` and `benchmarks/CSharp`. At test sizes
all fourteen benchmarks produce the reference output in both languages.

C++, with upstream's flags (`build.sh`), clang 22.1 targeting MinGW-w64
(the Windows SDK's C runtime headers are not installed here; the MinGW-w64
15.2 sysroot is), statically linked:

```text
clang++ --target=x86_64-w64-mingw32 --sysroot=<mingw64> -O3 -flto
  -march=native -fuse-ld=lld -ffp-contract=off -std=c++17 -static
  src/harness.cpp src/deltablue.cpp src/memory/object_tracker.cpp
  src/richards.cpp -o harness.exe -Wl,-Bstatic -lpthread
```

C#, `dotnet build Benchmarks.slnx -c Release -p:DebugType=none` with the .NET
9 SDK: `global.json` removed, `TargetFramework` net9.0 instead of net11.0,
and `<LangVersion>preview</LangVersion>` for the one C# 14 form the sources
use (`a?.b = c`, null-conditional assignment). Run as
`dotnet bin/Release/net9.0/Benchmarks.dll <Benchmark> <iterations> <inner>`
(JIT, tiered compilation as shipped).

The C++ harness prints one blank line before `Total Runtime` where Java,
C# and Python print two; the comparison ignores blank lines.

### Java (Temurin 21)

AWFY's reference implementation, the baseline all published AWFY results
are normalised to. Eclipse Temurin JDK 21.0.13.1+2 (zip from adoptium.net,
SHA-256 checked) unpacked at `P:\tools\jdk-21.0.13.1+2`; no installer.

```
javac -nowarn -d classes @sources.txt     # sources.txt: every .java under benchmarks/Java/src
java -cp classes Harness <Benchmark> <iterations> <inner>
```

The JIT needs AWFY's long iteration counts to reach steady state: report
the steady-state iterations, as AWFY does, not the first ones. Upstream CD
fails with one aircraft (`NullPointerException` in `RedBlackTree.treeInsert`);
it runs and verifies with 10, the count the Brava port uses.
