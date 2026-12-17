"""wheel_exact.py : exact counterexample (fractions) to the convex order 'fair below planted' on 5 points.

Points 0, x, a, b, c.  Triangle a, b, c with strength u; weak bonds of strength l: 0a, 0b, xa, xc.  With the bond 0x this is the
wheel with four spokes (hub a).  All seven signs fair.  phi(t) = (t - k)_+ .  Also t, t^2, t^3, t^4 at the same points.
In the limit l -> 0, g/l^2 takes the values 1+3m, 1-m (three times) if the triangle is not frustrated, m = (u+u^2)/(1+u^3),
and 1+n (three times), 1-3n if it is, n = (u-u^2)/(1-u^3)."""
from fractions import Fraction as F
from itertools import product

E = [(2, 3), (3, 4), (2, 4), (0, 2), (0, 3), (1, 2), (1, 4)]


def table(u, l):
    st = [u, u, u, l, l, l, l]
    spins = [(1,) + s for s in product((1, -1), repeat=4)]
    out = []
    for e in product((1, -1), repeat=7):
        Z = N = F(0)
        for s in spins:
            w = F(1)
            for (i, j), k, v in zip(E, e, st):
                w *= 1 + k * v * s[i] * s[j]
            Z += w
            N += w * s[1]
        out.append((Z / 16, abs(N / Z)))
    return out


for u, l in ((F(1, 2), F(1, 100)), (F(11, 20), F(1, 100)), (F(1, 2), F(1, 10)), (F(1, 2), F(1, 5))):
    T = table(u, l)
    assert sum(z for z, g in T) == len(T)
    n = (u - u * u) / (1 - u**3)
    best = None
    for k in sorted({g for z, g in T}):
        f, p = sum(max(g - k, 0) for z, g in T) / len(T), sum(z * max(g - k, 0) for z, g in T) / len(T)
        if f and (best is None or p / f < best[0]):
            best = (p / f, k, f, p)
    r, k, f, p = best
    print("u", u, "l", l, " k/l^2 = %.5f: fair %.6e planted %.6e  planted/fair - 1 = %+.4e" % (k / l**2, f, p, r - 1), "FALSE" if r < 1 else "holds")
    for q in (1, 2, 3, 4):
        f, p = sum(g**q for z, g in T), sum(z * g**q for z, g in T)
        print("     t^%d: planted/fair - 1 = %+.4e" % (q, p / f - 1), "FALSE" if p < f else "holds")
