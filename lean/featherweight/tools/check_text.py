"""Check Featherweight's float text (R-17-FORMAT-2) against Python's repr, the shortest
round-trip printing of the platform (the same digits as Ryu's).

    python -I tools/check_text.py [N]        (default 20000)

`featherweight text N` prints `bits text` for N finite doubles; for each, the digits and the
decimal exponent of the text must equal those of `repr(float)`, the text must be in the notation
R-17-FORMAT-2 fixes (plain for -6 < n <= 21, else scientific, always with a point), and must read
back to the same double. Exit code 1 on any difference.
"""
import os, re, struct, subprocess, sys
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(os.path.dirname(HERE), ".lake", "build", "bin", "featherweight" + (".exe" if os.name == "nt" else ""))
n = sys.argv[1] if len(sys.argv) > 1 else "20000"
out = subprocess.run([EXE, "text", n], capture_output=True, text=True, check=True).stdout.splitlines()

def digits_exp(s):
    """(digit string without trailing zeros, n) with value = 0.d * 10^n"""
    d = Decimal(s)
    sign, ds, e = d.as_tuple()
    ds = "".join(map(str, ds)).lstrip("0") or "0"
    ds = ds.rstrip("0") or "0"
    # d = int(digits) * 10^e0 for the original tuple; recompute exponent
    t = Decimal(s).normalize().as_tuple()
    dig = "".join(map(str, t.digits))
    return dig, len(dig) + t.exponent

bad = 0
for line in out:
    bits, text = line.split(" ", 1)
    v = struct.unpack("<d", struct.pack("<Q", int(bits)))[0]
    if v == 0:
        ok = text == "0.0"
    else:
        want = digits_exp(repr(abs(v)))
        got = digits_exp(text.lstrip("-"))
        n10 = want[1]
        plain = -6 < n10 <= 21
        shape = ("e" not in text) == plain and "." in text.split("e")[0]
        ok = got == want and shape and float(text) == v and text.startswith("-") == (v < 0)
    if not ok:
        bad += 1
        if bad <= 15:
            print(f"DIFF bits {bits}: {text}  python repr {v!r}")
print(f"{len(out)} doubles checked, {bad} differences")
sys.exit(1 if bad else 0)
