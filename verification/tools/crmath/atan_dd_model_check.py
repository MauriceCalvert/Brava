# Bit equality of the compiled double-double first tier (inverse_trig_kernel_0)
# with its Python model atan_dd.py (finding #1680): the kernel's (high, low)
# pair for random arguments of every range, not only its rounded result.
#
# The pair is read from two builds of the sweep harness (sweep.brava) whose
# stdlib copy has the last three lines of inverse_trig_kernel_0 (the Ziv test
# and the returns) replaced by `return placed_high` (HI_EXE) resp. `return
# placed_low` (LO_EXE), each negated when the result is negative; the
# arguments the first tier declines (the model returns None) are skipped.
#   python verification/tools/crmath/atan_dd_model_check.py HI_EXE LO_EXE N [FN ...]
import os
import random
import struct
import subprocess
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import atan_dd as D
from atan_dd_draws import draw, valid

FNS = ['sin', 'cos', 'tan', 'asin', 'acos', 'atan', 'exp', 'ln', 'log2', 'log10', 'cbrt', 'atan2', 'power']
IDLE = 0x00000040


def bits64(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def run(exe, fn, pairs):
    lines = []
    for a, b in pairs:
        ba, bb = bits64(a), bits64(b)
        lines.append(f"{FNS.index(fn)} 64 {ba >> 32} {ba & 0xFFFFFFFF} {bb >> 32} {bb & 0xFFFFFFFF}")
    r = subprocess.run([exe], input=("\n".join(lines) + "\nend\n").encode(), capture_output=True,
                       creationflags=IDLE if os.name == "nt" else 0)
    return [float(t) for t in r.stdout.decode().split()]


def main():
    hi_exe, lo_exe, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    fns = sys.argv[4:] or ['atan', 'atan2', 'asin', 'acos']
    random.seed(16801)
    for fn in fns:
        pairs, want = [], []
        while len(pairs) < n:
            a, b = draw(fn)
            if not valid(fn, a, b):
                continue
            if fn == 'atan2':
                r = D.evaluate(fn, abs(a), b)
            else:
                r = D.evaluate(fn, abs(a), None, negx_acos=a < 0.0)
            if r is None:
                continue
            negative = a < 0.0 and fn != 'acos'
            hi, lo = r
            pairs.append((a, 0.0 if b is None else b))
            want.append((-hi, -lo) if negative else (hi, lo))
        bad = 0
        for j in range(0, n, 5000):
            chunk = pairs[j:j + 5000]
            hs = run(hi_exe, fn, chunk)
            ls = run(lo_exe, fn, chunk)
            for (a, b), (h, l), gh, gl in zip(chunk, want[j:j + 5000], hs, ls):
                if gh != h or gl != l:
                    bad += 1
                    if bad <= 5:
                        print('DIFFERS', fn, repr(a), repr(b), 'model', repr(h), repr(l), 'kernel', repr(gh), repr(gl))
            if len(hs) != len(chunk) or len(ls) != len(chunk):
                bad += 1
                print('MISSING results', fn, len(hs), len(ls), len(chunk))
        print(fn, 'arguments', n, 'differences', bad, flush=True)


if __name__ == '__main__':
    main()
