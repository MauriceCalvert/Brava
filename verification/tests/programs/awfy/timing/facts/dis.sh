#!/bin/bash
# dis.sh <out-dir> <unit> : optimised IR of stdlib/<unit>.bc (or <unit>.bc in out-dir) without debug noise -> <unit>.opt.ll
d=$1; u=$2
src=$d/stdlib/$u.bc; [ -f "$src" ] || src=$d/$u.bc
"${LLVM_BIN:-C:/Program Files/LLVM/bin}/opt.exe" -S "$src" -o "$d/$u.raw.ll" 2>/dev/null
sed -E 's/, !dbg ![0-9]+//g; s/ !dbg ![0-9]+//g; s/, !tbaa ![0-9]+//g; s/, !noundef ![0-9]+//g; s/, !range ![0-9]+//g; s/, !prof ![0-9]+//g; s/, !llvm.loop ![0-9]+//g; s/, !alias.scope ![0-9]+//g; s/, !noalias ![0-9]+//g' "$d/$u.raw.ll" | grep -v "llvm.dbg" > "$d/$u.opt.ll"
rm -f "$d/$u.raw.ll"
grep -n "^define" "$d/$u.opt.ll" | cut -c1-150
