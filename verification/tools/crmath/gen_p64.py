# binary64 power cases: random, subnormal, exact midpoints (k = 0..3,
# scaled, subnormal), exact representable, near-midpoint (a = c^2,
# y = 1.5, c^3 within 2^-27 ulp of a midpoint), and binary32 midpoints.
import numpy as np, sys, random
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
pw = []
for _ in range(N):
    lb = rng.uniform(-30, 30); b = float(np.exp(lb)); y = float(rng.uniform(-700, 700) / (abs(lb) + 1e-3))
    pw.append((b, y))
for _ in range(N // 3):
    lb = rng.uniform(-5, -0.1); b = float(np.exp(lb)); t = rng.uniform(-744.4, -708.5); pw.append((b, t / lb))
for _ in range(N // 3):
    pw.append((float(rng.uniform(0.1, 10)), float(int(rng.integers(-40, 40)))))
pw += [(0.5, 1074.0), (0.5, 1073.5), (2.0, -1074.4), (2.0, -1022.5), (3.0, -679.0), (2.0**-43, 25.0), (2.0**43, -25.0), (2.0**-50, 21.5), (4.0, 0.5), (2.0**-1070, 0.5)]
R = random.Random(9)
def odd(lo, hi):
    return R.randrange(lo, hi) | 1
exact = []
for _ in range(40):                      # k=1, n=3: c^3 54-bit midpoint
    c = odd(int(2**17.67) + 2, 2**18); exact.append((float(c * c), 1.5))
    exact.append((float(c * c) * 2.0**-100, 1.5)); exact.append((float(c * c) * 2.0**-680, 1.5))
for _ in range(20):                      # k=1, n=5; k=2, n=5; k=2, n=7; k=0, n=3
    c = odd(int(2**10.8), int(2**10.8) + 50); exact.append((float(c**2), 2.5))
    c = odd(int(2**10.8), int(2**10.8) + 50); exact.append((float(c**4), 1.25))
    c = odd(int(2**7.72), 2**8 - 1); exact.append((float(c**4), 1.75))
    c = odd(int(2**17.67) + 2, 2**18); exact.append((float(c), 3.0)); exact.append((float(c) * 2.0**-300, 3.0))
for _ in range(20):                      # binary64 exactly representable
    c = odd(3, 2**17); exact.append((float(c * c), 1.5)); exact.append((float(c**4), 0.75))
pw += exact
# near-midpoint: a = c^2 <= 2^53, c^3 = 80 bits with its 27 dropped bits 2^26 + r
near = []
for D in (25, 26, 27):
    for r in range(-300, 301, 2):
        t = (2**(D - 1) + r) | 1
        c0 = 1
        for bit in range(1, D):          # Hensel lift: c0^3 = t mod 2^(bit+1)
            if pow(c0, 3, 2**(bit + 1)) != t % 2**(bit + 1): c0 += 2**bit
        for c in (c0, c0 + 2**D, c0 + 2**(D + 1)):
            if c * c < 2**53 and (c**3).bit_length() - 53 == D: near.append((float(c * c), 1.5))
pw += near
pw = [(b, y) for b, y in pw if b > 1e-300]
print(len(exact), 'exact', len(near), 'near', file=sys.stderr)
L = ['use Io', 'use Math', '', 'type Wide is digits 15 -1.0e308..1.0e308', 'type Idx is 1..100000', '',
     'function main() require none ensure none is']
L.append('    pb: List(Wide) = List(%s)' % ', '.join(repr(b) for b, _ in pw))
L.append('    py: List(Wide) = List(%s)' % ', '.join(repr(y) for _, y in pw))
L += ['    i: Idx = 1', '    while i <= count(pb)', '        b: Wide = pb[i]', '        y: Wide = py[i]',
      '        Io.print_line(f"{b} {y} {b ** y}")', '        i += 1', '    end while', 'end main']
open('p64.brava', 'w', newline='').write('\n'.join(L) + '\n')
