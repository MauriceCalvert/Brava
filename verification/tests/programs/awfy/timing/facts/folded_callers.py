"""folded_callers.py <file.folded> : time spent in runtime memory machinery (store_take/free/acquire/release*/held_*/seq_*), attributed to the nearest non-runtime frame."""
import re, sys, collections
tot = 0; rt = 0; by = collections.Counter()
RT = re.compile(r"^(Runtime\.|held_|Kernel32\.|brava_)")
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    line = line.rstrip("\n")
    if " " not in line: continue
    stack, n = line.rsplit(" ", 1)
    try: n = int(n)
    except: continue
    fr = stack.split(";")
    tot += n
    leaf = fr[-1]
    if not RT.match(leaf): continue
    rt += n
    # nearest non-runtime frame walking up
    caller = None
    for f in reversed(fr):
        if not RT.match(f) and not f.startswith(("ntdll", "kernel32", "main", "Harness")):
            caller = f; break
    by[caller] += n
print(f"total {tot} ticks; in runtime/held helpers {rt} ({100*rt/tot:.1f}%)")
for k, v in by.most_common(int(sys.argv[2]) if len(sys.argv) > 2 else 8):
    print(f"  {100*v/tot:5.1f}%  {k}")
