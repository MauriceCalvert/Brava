# Measured error of the K-word values of trig64.py against mpmath, in
# units of the result's last place (the Ziv test assumes EPS units:
# 128 for sin and cos, 512 for tan). Usage: python trig64_errors.py [n]
import random, sys
import mpmath as mp
import trig64 as T

mp.mp.prec = 1200
random.seed(898)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000


def sample():
    r = random.random()
    if r < 0.25:
        return random.uniform(2.0 ** -27, 0.785)
    if r < 0.5:
        return random.uniform(0.785, 10.0)
    if r < 0.7:
        return random.uniform(10.0, 2.0 ** 30)
    while True:   # any finite exponent
        b = random.getrandbits(63)
        x = T.float_of(b)
        if x == x and x != float('inf') and x > 0.8:
            return x


for which in ('sin', 'cos', 'tan'):
    worst = {}
    for k, nw in T.PATHS:
        mx = mp.mpf(0)
        for _ in range(n):
            x = sample()
            if which == 'tan':
                x = min(x, 1.5707963267948966)
            e = T.err_units(x, which, k, nw)
            if e > mx:
                mx = e
        worst[k] = float(mx)
    print(which, 'max error (units):', worst, 'EPS', T.EPS[which])
