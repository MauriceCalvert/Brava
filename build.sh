#!/usr/bin/env bash
# build.sh -- the Linux counterpart of build.bat: the canonical compile-only
# path for the project's binaries. The verification tools go to
# verification/bin, bravac to llvm_compiler/bin, and rt.sh keeps the runtime
# units (llvm_compiler/Runtime/linux-x86_64/runtime.units) in step with
# the runtime's sources (llvm_compiler/Runtime and its Rt* packages).
#
# Needs Go, and LLVM's opt, llc and ld.lld on PATH (or LLVM_BIN pointing at
# their directory). Hand-run `go build` into the tree is not the way: this is.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT/verification"
mkdir -p bin
for tool in brava-verify brava-directive_lint brava-bravafmt brava-lsp; do
    go build -o "bin/$tool" "./$tool"
done
cd "$ROOT/llvm_compiler"
mkdir -p bin
VERSION="$(tr -d '\r\n' < "$ROOT/VERSION")"
[ -n "$VERSION" ] || { echo "ERROR: VERSION is missing or empty" >&2; exit 1; }
go build -ldflags "-X main.languageVersion=$VERSION" -o bin/bravac ./cmd/bravac
install -d bin/brava_lldb
install -m 644 debug/brava_lldb/*.py bin/brava_lldb/
BRAVAC="$PWD/bin/bravac" bash ./rt.sh
