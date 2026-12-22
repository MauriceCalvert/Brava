#!/bin/bash
# irsum.sh <file.opt.ll> <regex-of-define-name> : IR size and operation counts of one function
f=$1; pat=$2
awk -v pat="^define .*@$pat[ (]" '$0 ~ pat {p=1} p{print} p&&/^}/{exit}' $f > ${TMPDIR:-/tmp}/awfy_f.ll
n=$(wc -l < ${TMPDIR:-/tmp}/awfy_f.ll)
echo "=== $pat: $n IR lines | acquire=$(grep -c 'call.*@brava_rt_acquire' ${TMPDIR:-/tmp}/awfy_f.ll) free=$(grep -c 'call.*@brava_rt_free' ${TMPDIR:-/tmp}/awfy_f.ll) held_retain=$(grep -c 'call.*@brava_held_retain' ${TMPDIR:-/tmp}/awfy_f.ll) held_release=$(grep -c 'call.*@brava_held_release' ${TMPDIR:-/tmp}/awfy_f.ll) rc-sites(mt loads)=$(grep -c 'load i64, ptr @brava_multitask' ${TMPDIR:-/tmp}/awfy_f.ll) atomic-rmw/cas=$(grep -c 'atomicrmw\|cmpxchg' ${TMPDIR:-/tmp}/awfy_f.ll) calls=$(grep -c ' call ' ${TMPDIR:-/tmp}/awfy_f.ll) switch=$(grep -c 'switch i' ${TMPDIR:-/tmp}/awfy_f.ll) panic=$(grep -c 'panic' ${TMPDIR:-/tmp}/awfy_f.ll)"
grep -oE "call [^@]*@[A-Za-z0-9_.\$\"]+" ${TMPDIR:-/tmp}/awfy_f.ll | sed 's/.*@//' | sort | uniq -c | sort -rn | head -${3:-8} | tr '\n' ';'; echo
