"""beyond_check.py : exact checks (fractions) for steps with sign -1 in one direction s only, any share.  h = 1, s = 2.
(1) if k(w)k(w+u) >= k(w+u')k(w+u+u') for u = h, s, h+s, the orbit of w contributes >= 0, for phi = t, t^3, t/(1-t^2), sign
(2) the orbit of 0 always has w = 0 as such a point
(3) the example with rare steps g+h, g+s, g+h+s: ratio of the other orbit to the orbit of 0 for a small share c
(4) the summand is not positive definite on the quotient group: one exact point with r = 3"""
import random
from fractions import Fraction as F

PHI = {"t": lambda t: t, "t^3": lambda t: t ** 3, "t/(1-t^2)": lambda t: t / (1 - t * t), "sign": lambda t: F((t > 0) - (t < 0))}


def walk(n, steps):
    a = [F(1)] + [F(0)] * (n - 1)
    for v, u in steps:
        a = [(1 + u) / 2 * a[w] + (1 - u) / 2 * a[w ^ v] for w in range(n)]
    return a


def orbit(k, u, w, phi):
    """sum over the pairs {w, w+h}, {w+s, w+s+h} of phi(t) nu nu_h (g^2 - g_h^2)"""
    p, q, tot = (1 + u) / 2, (1 - u) / 2, F(0)
    nu = lambda x: p * k[x] + q * k[x ^ 2]
    m = lambda x: p * k[x] - q * k[x ^ 2]
    for x in (w, w ^ 2):
        A, B = nu(x), nu(x ^ 1)
        tot += phi((A - B) / (A + B)) * A * B * ((m(x) / A) ** 2 - (m(x ^ 1) / B) ** 2)
    return tot


random.seed(5)
good = bad = zero_bad = other = neg = 0
for trial in range(1500):
    r = random.choice((3, 3, 4))
    n = 1 << r
    st = [(v, F(random.choice((1, 1, 3, 10, 19, 20, 20)), 20)) for v in range(2, n)]
    k, u = walk(n, st), F(random.randint(1, 19), 20)
    if min(k) == 0: continue          # the walk does not reach every element
    used = globals().get("used", 0) + 1
    for o in range(0, n, 4):
        ok = [w for w in range(o, o + 4) if all(k[w] * k[w ^ x] >= k[w ^ y] * k[w ^ 3 ^ (y ^ x ^ 3)]
                                                for x, y in ((1, 2), (2, 1), (3, 1)))]
        if o == 0 and 0 not in ok: zero_bad += 1
        for f in PHI.values():
            z = orbit(k, u, o, f)
            if ok:
                good += 1
                bad += z < 0
            else:
                other += 1
                neg += z < 0
print("(1) orbits with such a point:", good, "negative:", bad, "| without:", other, "negative:", neg)
print("(2) orbit of 0 without w = 0 as such a point:", zero_bad, "of", used)

for sg in (F(1, 4), F(1, 3)):
    # (s,-) with share sg and rare steps 5 = g+h, 6 = g+s, 7 = g+h+s with share c each
    for c in (F(1, 1000), F(1, 100000)):
        k = walk(8, [(5, 1 - 2 * c), (6, 1 - 2 * c), (7, 1 - 2 * c)])
        for name, want in (("t", sg * (1 - sg) / (1 + sg) + (1 - sg) * sg / (2 - sg)), ("sign", F(1))):
            a, b = (orbit(k, 1 - 2 * sg, w, PHI[name]) for w in (0, 4))
            print("(3) sigma", sg, "c", float(c), name, "ratio %.6f  formula %.6f" % (float(b / a), float(-want)))

k = walk(8, [(2, F(2, 3)), (5, F(3, 5)), (6, F(3, 5))])
for u in (F(9, 10), F(99, 100)):
    a, b = orbit(k, u, 0, PHI["t"]), orbit(k, u, 4, PHI["t"])
    print("(4) u", u, "orbit of 0: %s = %.3e, other: %.3e, character sum %.3e" % (a, float(a), float(b), float(a - b)))
