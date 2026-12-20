#!/usr/bin/env bash
# rt_debug.sh -- bring the Linux guarded debug runtime
# (Runtime/linux-x86_64/runtime_debug.obj, the -debug-heap build's) up to
# date on the Linux host.
#
# bravac's runtime builder (cmd/bravac/rtbuild.go, buildDebugRuntime)
# assembles it from the runtime's sources as one package (the guarded
# allocator of runtime_debug_src/memory_debug.brava in place of memory, a
# slot check before every element-slot access of the sequence accessors)
# and builds it as one module at -O0 with debug information.
#
# Usage: BRAVAC=/path/to/bravac OPT=opt LLC=llc ./rt_debug.sh
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
BRAVAC="${BRAVAC:-$here/bin/bravac}"
OPT="${OPT:-opt}"
LLC="${LLC:-llc}"
"$BRAVAC" --opt "$OPT" --llc "$LLC" --build-runtime linux-x86_64/debug-heap
echo "OK: $here/Runtime/linux-x86_64/runtime_debug.obj"
