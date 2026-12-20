# Lower bound of |f| over every binary64 x > pi/4, where x 2/pi = n + f
# with n the nearest integer (the Payne-Hanek fraction the binary64 trig
# kernels of standard_source/Math/math.brava normalise). For x = m 2^e,
# m < 2^53, the best approximations of alpha = 2^e 2/pi mod 1 bound
# ||m alpha|| below by ||q alpha|| for the largest convergent denominator
# q <= 2^53 (Legendre), so the minimum over all e is a proven bound.
import mpmath as mp
mp.mp.prec = 1600
TWO_OVER_PI = 2 / mp.pi
def frac_dist(v):
    return abs(v - mp.nint(v))
def bound_for(e):
    alpha = (TWO_OVER_PI * mp.mpf(2)**e) % 1
    # continued fraction of alpha; convergent denominators q_k
    a = alpha; q_prev, q = 0, 1; best = None; B = 2**53
    p_prev, p = 1, 0
    x = a
    while True:
        if x == 0: break
        x = 1 / x
        ai = int(mp.floor(x)); x = x - ai
        q_prev, q = q, ai * q + q_prev
        if q > B: break
        best = q
    return frac_dist(best * alpha) if best else mp.mpf(1)
worst = None
for e in range(-53, 972):
    b = bound_for(e)
    if worst is None or b < worst[0]:
        worst = (b, e)
print('min |f| >=', mp.nstr(worst[0], 8), '= 2^%.3f' % float(mp.log(worst[0], 2)), 'at e =', worst[1])
