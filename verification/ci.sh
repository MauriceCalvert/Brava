#!/usr/bin/env bash
# verification/ci.sh -- the Linux counterpart of ci.bat: build everything
# (build.sh) and run the LLVM-backend core verifier, optionally on a subset.
#
# Usage: ci.sh [--workers N] [--subset FILE]     (N defaults to 4)
# The full corpus takes hours; pass --subset (one directory under
# verification/tests/core per line) for a targeted run, as on the Windows
# side. Needs Go and LLVM's opt, llc and ld.lld on PATH.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
workers=4
args=()
while [ $# -gt 0 ]; do
    case "$1" in
        --workers) workers="$2"; shift 2 ;;
        --subset)  args+=(--subset "$2"); shift 2 ;;
        *) echo "usage: ci.sh [--workers N] [--subset FILE]" >&2; exit 2 ;;
    esac
done
bash "$here/../build.sh"
cd "$here/.."
exec "$here/bin/brava-verify" --layer core --workers "$workers" "${args[@]}"
