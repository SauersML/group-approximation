"""level_check.py : exact values.  (1) the level form at the point where level.c found it negative for r = 3; T(y) at the same point.
(2) the coefficients T_j of T(y) = sum_j T_j y^j, and the sign of T_j at random points for r = 3, 4.  (3) rare steps: any increasing odd phi."""
import random
from fractions import Fraction as F


def walk(r, steps):
    n = 1 << r
    a, b = [F(1)] + [F(0)] * (n - 1), [F(1)] + [F(0)] * (n - 1)
    for v, e, u in steps:
        p, q = (1 + u) / 2, (1 - u) / 2
        a, b = [p * a[w] + q * a[w ^ v] for w in range(n)], [p * b[w] + e * q * b[w ^ v] for w in range(n)]
    return a, b


def pairs(a, b):
    """(t, nu nu_h (g^2 - g_h^2)) with t >= 0, largest t first"""
    out = []
    for w in range(0, len(a), 2):
        c = w if a[w] >= a[w ^ 1] else w ^ 1
        A, B = a[c], a[c ^ 1]
        out.append(((A - B) / (A + B), A * B * ((b[c] / A) ** 2 - (b[c ^ 1] / B) ** 2)))
    return sorted(out, reverse=True)


s = "2+0.1000 2-0.1000 3+0.1000 3-0.9000 4+0.1368 4-0.1364 5+0.1000 5-0.9000 6+0.1000 6-0.9000 7+0.1085 7-0.1084"
st = [(int(x[0]), 1 if x[1] == "+" else -1, F(x[2:])) for x in s.split()]
L = pairs(*walk(3, st))
c = F(0)
for t, y in L:
    c += y
    print("ratio nu/nu_h = %.6f  term %.3e  sum so far %.3e" % ((1 + t) / (1 - t), y, c))
print("T(y) at y = 0, 1/2, 1:", ["%.3e" % sum(4 * y * t / (1 - z * t * t) for t, y in L) for z in (F(0), F(1, 2), F(1))])
print("T_j, j = 0..4:", ["%.3e" % sum(4 * y * t ** (2 * j + 1) for t, y in L) for j in range(5)])

random.seed(14)
for r, runs in ((3, 2000), (4, 400)):
    neg, lev, done = [0] * 6, 0, 0
    for _ in range(runs):
        a, b = walk(r, [(v, e, F(random.choice((1, 2, 5, 10, 15, 18, 19)), 20)) for v in range(2, 1 << r) for e in (1, -1) if random.random() < 0.6])
        if min(a) == 0: continue
        L, c = pairs(a, b), F(0)
        done += 1
        for j in range(6): neg[j] += sum(y * t ** (2 * j + 1) for t, y in L) < 0
        for i, (t, y) in enumerate(L):
            c += y
            if t > 0 and (i + 1 == len(L) or L[i + 1][0] < t) and c < 0: lev += 1; break
    print("r", r, "points", done, "T_j < 0 for j = 0..5:", neg, " level form negative:", lev)

phi = lambda t: t ** 3 + (F(1, 2) if t > F(1, 5) else -F(1, 2) if t < -F(1, 5) else 0)
ok = True
for _ in range(200):
    f = [F(random.randint(1, 30)) for _ in range(8)]
    for s in range(8):
        t = [(f[w] - f[w ^ 1]) / (f[w] + f[w ^ 1]) for w in range(8)]
        left = -sum(f[w ^ s] * f[w ^ 1] * phi(t[w]) for w in range(8))
        ok &= left >= 0
print("rare steps, phi = t^3 with a jump: all >= 0:", ok)
