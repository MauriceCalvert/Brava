"""callsites.py <exe> <map> "<args>" <target-regex> <caller-regex> : hits per call site (in the callers) of the target functions.
Finds the call instructions with llvm-objdump, breakpoints each with count.py's addr: support, prints hits per caller function."""
import os, re, subprocess, sys
exe, mapf, args, tre, cre = sys.argv[1:6]
OD = os.path.join(os.environ.get("LLVM_BIN", r"C:\Program Files\LLVM\bin"), "llvm-objdump.exe")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count as C  # the sibling count.py
syms = C.symbols(mapf)
pref = 0x140000000
callers = {k: a for k, a in syms.items() if re.search(cre, k) and not k.startswith("brava_ft.")}
targets = {k for k in syms if re.search(tre, k)}
out = subprocess.run([OD, "-d", "--no-show-raw-insn", os.path.abspath(exe)], capture_output=True, text=True).stdout
sites = []  # (label, va)
cur = None
for line in out.splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
    if m:
        cur = m.group(1); continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(call|jmp)q?\s+0x[0-9a-f]+ <([^>+]+)(\+0x[0-9a-f]+)?>", line)
    if m and cur in callers and m.group(3) in targets and m.group(4) is None:
        sites.append((f"{cur}@{m.group(1)}->{m.group(3)}", int(m.group(1), 16)))
print(len(sites), "call sites", file=sys.stderr)
names = [f"addr:{l}=0x{va:x}" for l, va in sites]
r = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "count.py"), exe, mapf, args] + names, capture_output=True, text=True)
per = {}
for line in r.stdout.splitlines():
    q = line.split()
    if len(q) == 2 and q[0].isdigit():
        f = q[1].split("@")[0]; t = q[1].split("->")[1]
        per.setdefault((f, t), 0); per[(f, t)] += int(q[0])
for (f, t), n in sorted(per.items(), key=lambda kv: -kv[1])[:30]:
    print(f"{n:9d}  {f}  ->  {t}")
