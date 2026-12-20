#!/usr/bin/env bash
# rt.sh -- bring the Linux x86-64 runtimes (Runtime/linux-x86_64 and its
# dwarf/ variant) up to date on the Linux host.
#
# The runtime is a tree of packages under Runtime/, each built as its own
# unit (docs/implement/runtime_units_plan.md) by bravac's runtime builder
# (cmd/bravac/rtbuild.go): a unit whose sources and dependencies are
# unchanged is reused. The builder writes Runtime/linux-x86_64/runtime.units,
# the link's runtime inputs, with runtime.facts and runtime.stack beside it.
#
# Usage: BRAVAC=/path/to/bravac OPT=opt LLC=llc ./rt.sh
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
BRAVAC="${BRAVAC:-$here/bin/bravac}"
OPT="${OPT:-opt}"
LLC="${LLC:-llc}"
for v in linux-x86_64 linux-x86_64/dwarf; do
    "$BRAVAC" --opt "$OPT" --llc "$LLC" --build-runtime "$v"
done
echo "OK: $here/Runtime/linux-x86_64"
