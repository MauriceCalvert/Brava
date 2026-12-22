"""hddiff.py <name>: per-benchmark-call counts from two --debug-heap runs.

Reads hd-<name>-1.txt and hd-<name>-2.txt, the stderr of the exe run for 1 and for 2 iterations
(`<exe> <Bench> 1 <inner>`, `<exe> <Bench> 2 <inner>`), and prints the difference: the acquisitions per type,
the plain/atomic retains and releases and the frees of one benchmark() call (docs/debug_heap.md).
"""
import re, sys
def rd(p):
    acq, counts = {}, None
    for l in open(p, encoding="utf-8", errors="replace"):
        m = re.match(r"debug-heap acquired (.+) (\d+)$", l.strip())
        if m: acq[m.group(1)] = int(m.group(2))
        m = re.match(r"debug-heap counts (\d+) (\d+) (\d+) (\d+) (\d+)", l.strip())
        if m: counts = list(map(int, m.groups()))
    return acq, counts
n = sys.argv[1]
a1, c1 = rd(f"hd-{n}-1.txt"); a2, c2 = rd(f"hd-{n}-2.txt")
print(f"== {n}: per benchmark() call (2 iterations minus 1)")
for k in sorted(set(a1) | set(a2), key=lambda k: -(a2.get(k, 0) - a1.get(k, 0))):
    d = a2.get(k, 0) - a1.get(k, 0)
    if d: print(f"   acquired {k:34s} {d:>10,}")
if c1 and c2:
    d = [b - a for a, b in zip(c1, c2)]
    print(f"   retain plain/atomic {d[0]:,} / {d[1]:,}   release plain/atomic {d[2]:,} / {d[3]:,}   frees {d[4]:,}")
