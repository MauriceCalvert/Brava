import numpy as np, json, sys, os
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
H = os.path.dirname(os.path.abspath(__file__))
f32 = np.float32
def lit(v):
    s = repr(float(np.float32(v)))
    if 'e' not in s and '.' not in s: s += '.0'
    if 'e' in s and '.' not in s.split('e')[0]:
        a, b = s.split('e'); s = a + '.0e' + b
    return s
def rand_all(n):
    b = rng.integers(1, 0x7F7FFFFF, n, dtype=np.uint32)
    x = [v for v in b.view(np.float32) if v < 3.0e38]
    return [f32(v if i % 2 else -v) for i, v in enumerate(x)]
def rr(lo, hi, n): return [f32(v) for v in rng.uniform(lo, hi, n)]
hard = {}
hp = os.path.join(H, 'hard_trig.json')
if os.path.exists(hp):
    hard = {k: [c for _, c in v['hardest']] for k, v in json.load(open(hp)).items()}
spec = [f32(0.0), f32(1e-45), f32(-1e-45), f32(1e-38), f32(np.pi/2), f32(np.pi), f32(np.pi/4), f32(-np.pi/4), f32(3.0e38), f32(1.0), f32(-1.0), f32(0.5)]
cases = {}
for n in ('sin', 'cos', 'tan', 'atan'):
    h = hard.get(n, [])
    cases[n] = rand_all(N) + rr(-10, 10, N // 3) + spec + [f32(v) for v in h] + [f32(-v) for v in h]
for n in ('asin', 'acos'):
    h = hard.get(n, [])
    cases[n] = rr(-1, 1, N) + [f32(v) for v in rr(-1e-3, 1e-3, N // 4)] + [f32(1 - 2.0**-k) for k in range(1, 25)] + [f32(0.0), f32(1.0), f32(-1.0), f32(1e-45), f32(0.5), f32(-0.5)] + [f32(v) for v in h] + ([f32(-v) for v in h] if n == 'asin' else [])
at = [(a, b) for a, b in zip(rand_all(N), rand_all(N))] + [(a, b) for a, b in zip(rr(-5, 5, N), rr(-5, 5, N))]
at += [(f32(0.0), f32(1.0)), (f32(0.0), f32(-1.0)), (f32(1.0), f32(0.0)), (f32(-1.0), f32(0.0)), (f32(1e-45), f32(3e38)), (f32(3e38), f32(1e-45)), (f32(-1e-45), f32(-3e38)), (f32(1.0), f32(1.0)), (f32(-2.0), f32(-2.0))]
L = ['use Io', 'use Math', '', 'type Single is digits 6 -3.0e38..3.0e38', 'type Idx is 1..100000', '',
     'function main() require none ensure none is']
for name, xs in cases.items():
    L.append('    %s_in: List(Single) = List(%s)' % (name, ', '.join(lit(v) for v in xs)))
    L.append('    for v in %s_in' % name)
    L.append('        r: Single = Math.%s(v)' % name)
    L.append('        Io.print_line(f"%s {v} {r}")' % name)
    L.append('    end for')
L.append('    pb: List(Single) = List(%s)' % ', '.join(lit(b) for b, _ in at))
L.append('    py: List(Single) = List(%s)' % ', '.join(lit(y) for _, y in at))
L.append('    i: Idx = 1')
L.append('    while i <= count(pb)')
L.append('        b: Single = pb[i]')
L.append('        y: Single = py[i]')
L.append('        Io.print_line(f"atan2 {b} {y} {Math.atan2(b, y)}")')
L.append('        i += 1')
L.append('    end while')
L.append('end main')
open(os.path.join(H, 'trigcheck.brava'), 'w', newline='').write('\n'.join(L) + '\n')
