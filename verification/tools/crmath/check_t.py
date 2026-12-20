import sys, numpy as np, mpmath as mp
from trig32 import cr32
mp.mp.prec = 400
MF = {'sin': mp.sin, 'cos': mp.cos, 'tan': mp.tan, 'asin': mp.asin, 'acos': mp.acos, 'atan': mp.atan}
bad = 0; n = {}
for line in open(sys.argv[1], encoding='utf-8', errors='replace'):
    p = line.split()
    if not p or p[0] not in list(MF) + ['atan2']: continue
    if p[0] == 'atan2':
        y, x, r = np.float32(p[1]), np.float32(p[2]), np.float32(p[3])
        v = mp.atan2(mp.mpf(float(y)), mp.mpf(float(x)))
    else:
        x, r = np.float32(p[1]), np.float32(p[2]); v = MF[p[0]](mp.mpf(float(x)))
    want = cr32(v)
    n[p[0]] = n.get(p[0], 0) + 1
    if want != r:
        bad += 1
        if bad < 30: print('MISMATCH', line.strip(), 'want', repr(want))
print(n, 'mismatches', bad)
