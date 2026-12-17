"""flip_check.py : independent check of peredge.c with fractions, all signs and all spins, no classes.
For random tau_e that are squares of fractions: E N^2 - E N(x)^2 Z(h x)^2 / Z(x)^2 for every edge set h that is flipped, on K_4 and K_4 without 01.
peredge.c says: never negative.  Also prints one value per graph, times F, to compare with peredge (argument "value" there is not needed: sign only)."""
import itertools
import random
from fractions import Fraction as F

random.seed(3)
K4 = list(itertools.combinations(range(4), 2))
spins = [(1,) + s for s in itertools.product((1, -1), repeat=3)]
for name, ed in (("K4", K4), ("K4 without 01", K4[1:])):
    k, bad, zero, tried, small = len(ed), 0, 0, 0, None
    for run in range(40):
        us = [F(random.choice((1, 3, 10, 17, 19, 39)), 40 if run % 2 else 41) for _ in ed]
        Z, N = {}, {}
        for J in itertools.product((1, -1), repeat=k):
            z = x = F(0)
            for s in spins:
                w = F(1)
                for (a, b), j, u in zip(ed, J, us): w *= 1 + j * s[a] * s[b] * u
                z += w
                x += w * s[1]
            Z[J], N[J] = z, x
        EN = sum(x * x for x in N.values())
        g = {J: (N[J] / Z[J]) ** 2 for J in Z}
        for h in itertools.product((1, -1), repeat=k):
            v = EN - sum(g[J] * Z[tuple(a * b for a, b in zip(J, h))] ** 2 for J in Z)
            tried += 1
            bad += v < 0
            zero += v == 0
            if v > 0 and (small is None or v / EN < small): small = v / EN
    print(name, "patterns times strengths:", tried, "negative:", bad, "zero (trivial patterns: 8 per choice, so %d):" % (8 * 40), zero, "smallest positive share %.3g" % small, flush=True)
