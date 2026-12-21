# Kernel versions of the trusted base (R-17-MATH-15): a SHA-256
# per kernel source group over LF-normalised bytes, plus a combined hash.
# The evidence report (evidence/report.md) vouches for exactly the
# versions recorded in evidence/kernel_versions.json; a kernel whose
# source changes needs the evidence regenerated (evidence/README.md).
#
# Usage:
#   python kernel_version.py --print     # print the current versions
#   python kernel_version.py --check     # exit 1 if a group changed
#   python kernel_version.py --write     # record the current versions (and
#                                        # re-pin the Lean axioms' kernelVersion)
#
# The Lean axioms (lean/featherweight MathAxioms.lean) vouch for the same
# sources: its `kernelVersion` is the `combined` hash, pinned by --write and
# compared by --check, so the Lean side cannot drift from the evidence record.
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
RECORD = Path(__file__).resolve().parent / "evidence" / "kernel_versions.json"
LEAN =ROOT / "lean" / "featherweight" / "Featherweight" / "MathAxioms.lean"
LEAN_PIN = re.compile(rb'(def kernelVersion : String := ")([0-9a-f]*)(")')

GROUPS = {
    # binary64: the Math bodies and their generated kernels
    "binary64": ["standard_source/Math/" + f + ".brava" for f in
                 ("math", "wide_words", "trig_kernels", "atan_kernels", "exp_kernels",
                  "log_kernels", "cbrt_kernel")],
    # runtime: the binary32 kernels and the `**` kernels (both formats),
    # with the rounding and error-free transforms they share
    "runtime": ["llvm_compiler/Runtime/" + f + ".brava" for f in
                ("RtRealmath32/realmath32", "RtRealtrig32/realtrig32",
                 "RtRealpow/realpow", "RtRealpowslow/realpowslow",
                 "RtRealpowL0/realpow_l0")],
}


def group_hash(files):
    h = hashlib.sha256()
    for rel in files:
        data = (ROOT / rel).read_bytes().replace(b"\r\n", b"\n")
        h.update(rel.encode() + b"\0")
        h.update(hashlib.sha256(data).digest())
    return h.hexdigest()


def versions():
    v = {g: group_hash(fs) for g, fs in GROUPS.items()}
    c = hashlib.sha256()
    for g in sorted(v):
        c.update(g.encode() + b"\0" + v[g].encode())
    v["combined"] = c.hexdigest()
    return v


def lean_pin():
    m = LEAN_PIN.search(LEAN.read_bytes())
    return m.group(2).decode() if m else None


def write_lean_pin(combined):
    data = LEAN.read_bytes()
    new, n = LEAN_PIN.subn(lambda m: m.group(1) + combined.encode() + m.group(3), data)
    if n != 1:
        raise SystemExit(f"kernel_version: FAIL: no single `def kernelVersion` in {LEAN}")
    if new != data:
        LEAN.write_bytes(new)


def main(argv):
    mode = argv[1] if len(argv) > 1 else "--print"
    cur = versions()
    if mode == "--print":
        for g, h in cur.items():
            print(f"{g:9} {h}")
        return 0
    if mode == "--write":
        RECORD.parent.mkdir(parents=True, exist_ok=True)
        RECORD.write_text(json.dumps({"groups": GROUPS, "versions": cur}, indent=1) + "\n",
                          encoding="utf-8", newline="\n")
        write_lean_pin(cur["combined"])
        print(f"kernel_version: recorded {cur['combined'][:16]} in {RECORD} and {LEAN}")
        return 0
    if mode == "--check":
        if not RECORD.exists():
            print(f"kernel_version: FAIL: no evidence record {RECORD}")
            return 1
        rec = json.loads(RECORD.read_text(encoding="utf-8"))["versions"]
        bad = [g for g in GROUPS if rec.get(g) != cur[g]]
        if bad:
            for g in bad:
                print(f"kernel_version: FAIL: kernel group {g} changed "
                      f"({rec.get(g, 'none')[:16]} -> {cur[g][:16]}); "
                      "regenerate the evidence: see verification/tools/crmath/evidence/README.md")
            return 1
        pin = lean_pin()
        if pin != cur["combined"]:
            print(f"kernel_version: FAIL: the Lean pin (MathAxioms.kernelVersion, "
                  f"{(pin or 'none')[:16]}) is not the combined kernel hash "
                  f"({cur['combined'][:16]}); after the evidence is regenerated, "
                  "run kernel_version.py --write")
            return 1
        print(f"kernel_version: ok ({cur['combined'][:16]}, Lean pin matches)")
        return 0
    print(__doc__ or "usage: kernel_version.py --print|--check|--write")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
