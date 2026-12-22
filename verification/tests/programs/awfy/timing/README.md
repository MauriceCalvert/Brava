# AWFY timing

`awfy_time.py` builds the ports in `..` with one or more compilers and times them interleaved
against each other and, if given, the C++ harness (median of the steady half of the iterations,
best of the rounds). Usage line:

    python awfy_time.py --work P:/brava-scratch/awfy L3=<built checkout>:3 L0=<built checkout>:0 cpp=<harness.exe>

A variant is `label=<checkout>[:<-test-inline-values level>]`; the checkout is built (`build.bat`).
Options and the method are in the script's docstring. The ports' `ClockMocked` is replaced by
`ClockWindows` in a copy; the tree is not touched. Run it on a quiet host and compare variants
only within one run.

The C++ baseline is the upstream are-we-fast-yet `benchmarks/C++` tree (see `../SOURCE.md`), built with
`CXX=clang++ OPT='-O3 -flto -march=native' ./build.sh` from that directory (clang as in LLVM 22 or later; its
`harness` is the file to pass as `cpp=`, `harness.exe` on Windows). Build it on the host that times.

## Binary layout moves times

The linked program's code layout alone moves some benchmarks by up to 30%: a runtime-only change that left
Sieve's own code untouched (and Sieve has no allocation in its loop) made it 30% slower with one batch size
and level with another. A time difference under about 30% therefore needs a layout control or a matching
change in instructions executed: add a third variant built from the unchanged base commit
(`ctl=<checkout>:3`) beside the base and the change, and read the change against both; a change that moves
the control as much as it moves the variant is layout.

`update_micro.py` times one update of a value per kind of binding (a local, a group, a class
through a `mutable` parameter, a List element of integers and of groups), per compiler, in ns
per update: `python update_micro.py --work P:/brava-scratch/micro base=<checkout> new=<checkout>`.

## Benchmark ratchet

`ratchet.py` keeps the counted operations of the 14 ports from rising: allocations, frees, retains and
releases (plain and atomic) from the `--debug-heap` exit report, and instructions executed (single-stepped,
the program's own code only). `python ratchet.py check` builds the ports from a built checkout and compares
with the benchmark baseline file; `shrink` lowers the baseline after an improvement (in the same
commit); a rise needs an `exceptions` entry with a reason and an open finding. Details and the sizes are in
the script's docstring; `python ratchet_test.py` runs its rejecting tests. A run takes about 3.5 minutes at 6
workers (the instructions of the benchmark's inner loop are single-stepped, ~9k a second, so they are taken for
the 7 ports whose smallest size is short; the other seven keep their heap counts).

Notes: the instruction count is exact over the inner loop alone (3 full runs, 2 checkouts). Counted from process
start, the same benchmarks read exactly 11 instructions high in 2 of 8 full runs; the cause was not found (it is in
the start-up part, which is no longer stepped). A change to a port's own sources moves its counts for reasons that
are not the compiler's: `ratchet.py rebase --bench X --reason "..."` takes new counts for X alone and records the
old counts, the new ones, the reason and the commit in the baseline; it refuses while X's sources are those of the
last baseline. Concurrent runs share one work directory (its path is in the program, so a count is exact for one
path): a lock file with the holder's pid serialises them, waits up to 30 minutes for a live holder and takes over a
dead one's.
