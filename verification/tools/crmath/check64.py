import sys, mpmath as mp, numpy as np
mp.mp.prec = 400
def cr64(v):
    c = float(v); best=None
    for cand in (np.nextafter(c,-np.inf), c, np.nextafter(c,np.inf)):
        d = abs(mp.mpf(float(cand)) - v)
        if best is None or d < best[0] or (d == best[0] and (np.array(cand).view(np.uint64) & 1) == 0): best = (d, float(cand))
    return best[1]
bad=0; n=0; sub=0
for line in open(sys.argv[1]):
    p=line.split()
    if len(p)!=3: continue
    try: b,y,r=map(float,p)
    except ValueError: continue
    n+=1; w=cr64(mp.power(mp.mpf(b),mp.mpf(y)))
    if abs(w) < 2.2250738585072014e-308: sub+=1
    if w!=r:
        bad+=1
        if bad<10: print('MISMATCH',line.strip(),repr(w))
print(n,'cases',sub,'subnormal','mismatches',bad)
