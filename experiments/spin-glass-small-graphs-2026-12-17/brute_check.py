"""brute_check.py : independent check of exact_pm.py, and the first exact values with a different strength on each edge.

Nothing is shared with exact_pm.py: all 2^edges signs (no gauge fixing), all 2^points spins, Fractions.  First the triangle against the formula
worked out by hand, then K_4 and K_5 minus some edges at a few u, then random strengths k/20 per edge on K_4 and on 5 points with at most 8 edges.
"""
import itertools
import os
import random
import sys
from fractions import Fraction as F


def both(n, ed, us):
    """glass E<s0 s1>^2 and ferromagnet E N^2 / E Z^2"""
    spins = [s for s in itertools.product((1, -1), repeat=n) if s[0] == 1]
    k, g, NN, ZZ = len(ed), F(0), F(0), F(0)
    for J in itertools.product((1, -1), repeat=k):
        Z = N = F(0)
        for s in spins:
            w = F(1)
            for (a, b), j, u in zip(ed, J, us): w *= 1 + j * s[a] * s[b] * u
            Z += w
            N += w * s[1]
        g += (N / Z) ** 2
        NN += N * N
        ZZ += Z * Z
    return g / 2 ** k, NN / ZZ


ok = True
for u in (F(1, 3), F(9, 10)):
    t = u * u
    A, P = t + t * t, t ** 3
    want = ((A * (1 + P) - 4 * P) / (1 - P) ** 2, A / (1 + P))
    got = both(3, [(0, 1), (0, 2), (1, 2)], [u] * 3)
    ok &= want == got
print("triangle agrees with the formula by hand:", ok)

K4 = list(itertools.combinations(range(4), 2))
K5 = list(itertools.combinations(range(5), 2))
for name, n, ed in (("K4", 4, K4), ("K4 without 01", 4, K4[1:]), ("K5 without 01 and 23", 5, [e for e in K5 if e not in ((0, 1), (2, 3))])):
    for u in (F(1, 5), F(1, 2), F(9, 10), F(99, 100)):
        g, f = both(n, ed, [u] * len(ed))
        print(name, "u =", u, "glass %.9f ferromagnet %.9f" % (g, f), "ok" if g < f else "NOT STRICT", flush=True)

def exact(n, ed, u):
    sys.argv = ["exact_pm.py", str(n), "functions"]
    d = {"__name__": "exact_pm"}
    try: exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "exact_pm.py")).read(), d)
    except SystemExit: pass
    d["test"](sum(1 << d["E"].index(e) for e in ed))
    a, b = d["test"].last
    return d["value"](a, u) / d["value"](b, u)


same = tried = 0
for n, full, runs in ((4, K4, 30), (5, K5, 10)):
    for i in range(runs):
        random.seed(i)
        ed, u = sorted(random.sample(full, random.randint(4, min(8, len(full))))), F(random.randint(1, 39), 40)
        comp = {0}
        for _ in range(n): comp |= {x for e in ed if set(e) & comp for x in e}
        if 1 not in comp: continue
        g, f = both(n, ed, [u] * len(ed))
        tried += 1
        same += f - g == exact(n, ed, u)
print("difference equal, as a fraction, to the one from exact_pm.py:", same, "of", tried, flush=True)

random.seed(1)
for n, full, most, runs in ((4, K4, 6, 600), (5, K5, 8, 12)):
    worst, bad = None, 0
    for _ in range(runs):
        ed = sorted(random.sample(full, min(most, len(full))))
        us = [F(random.choice((1, 2, 5, 10, 15, 18, 19)), 20) for _ in ed]
        g, f = both(n, ed, us)
        bad += g > f
        if f and (worst is None or g / f > worst[0]): worst = (g / f, ed, us)
    print(n, "points, random strengths:", runs, "violations:", bad, "largest glass/ferromagnet %.6f" % worst[0], worst[1], [str(u) for u in worst[2]], flush=True)
