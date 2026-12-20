# Random arguments for the double-double tier's error and edge tests
# (atan_dd_errors.py, ziv_edge_atan.py, finding #1680): atan, atan2, asin and
# acos over the exponents, [0, 1], [1, 4], beside the table points j/64 and
# the boundaries (j + 1/2)/64 of the index choice, and their inverses; atan2
# with operands anywhere in the exponent range (subnormal ones included)
# and ratios near the tier's range.
import random


def sign():
    return random.choice((-1.0, 1.0))


def draw_atan():
    t = random.random()
    if t < 0.25:
        x = 2.0 ** random.uniform(-26, 52) * random.uniform(1, 2)
    elif t < 0.45:
        x = random.uniform(0, 1)
    elif t < 0.65:
        x = random.uniform(1, 4)
    elif t < 0.85:
        j = random.randint(0, 64)          # beside a table point, a rounding boundary or their inverses
        x = ((j + random.choice((0, 0.5, -0.5))) / 64.0) * (1 + random.uniform(-2, 2) * 2.0 ** random.uniform(-14, -5))
        if random.random() < 0.3 and x > 0:
            x = 1.0 / x
    else:
        x = 2.0 ** random.uniform(-26, -6) * random.uniform(1, 2)
    return sign() * x, None


def draw_atan2():
    if random.random() < 0.2:
        # any exponents (subnormal operands included), the ratio near the tier's range
        ex = random.uniform(-1074, 1020)
        x = 2.0 ** ex * random.uniform(1, 2)
        y = x * 2.0 ** random.uniform(-405, 405) * random.uniform(1, 2)
        if not (5e-324 <= y < 1.7e308):
            y = x
        return sign() * y, sign() * x
    t = random.random()
    y = 2.0 ** random.uniform(-390, 390) * random.uniform(1, 2) if t < 0.2 else 2.0 ** random.uniform(-40, 40) * random.uniform(1, 2)
    t = random.random()
    if t < 0.2:
        x = 2.0 ** random.uniform(-40, 40) * random.uniform(1, 2)
    elif t < 0.45:
        x = y / random.uniform(0.01, 1.0)
    elif t < 0.7:
        x = y / random.uniform(1.0, 130.0)
    elif t < 0.9:
        j = random.randint(0, 64)
        x = y / (((j + random.choice((0, 0.5, -0.5))) / 64.0 + 1e-300) * (1 + random.uniform(-2, 2) * 2.0 ** random.uniform(-14, -5)))
    else:
        x = y * random.uniform(60, 1e6)
    return sign() * y, sign() * x


def draw_asin():
    t = random.random()
    if t < 0.4:
        x = random.uniform(0, 1)
    elif t < 0.55:
        x = 1 - 2.0 ** random.uniform(-52, -1)
    elif t < 0.7:
        x = 0.7071067811865476 * (1 + random.uniform(-1, 1) * 2.0 ** random.uniform(-20, -2))
    elif t < 0.85:
        x = 2.0 ** random.uniform(-57, -1) * random.uniform(1, 2)
    else:
        j = random.randint(1, 63)
        r = (j + random.choice((0, 0.5, -0.5))) / 64.0
        x = r / (1 + r * r) ** 0.5 * (1 + random.uniform(-2, 2) * 2.0 ** random.uniform(-14, -5))
    x = float(x)
    if not 0 < x < 1:
        x = 0.5
    return sign() * x, None


def draw(fn):
    if fn == 'atan':
        return draw_atan()
    if fn == 'atan2':
        return draw_atan2()
    return draw_asin()


def valid(fn, a, b):
    if fn == 'atan':
        return 2.0 ** -27 <= abs(a) < 2.0 ** 53
    if fn == 'atan2':
        return a != 0.0 and b != 0.0
    if fn == 'asin':
        return 2.0 ** -26 <= abs(a) < 1.0
    return 2.0 ** -57 <= abs(a) < 1.0
