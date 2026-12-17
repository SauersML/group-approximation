"""overlap_check.py : fact 9 for couplings +-J, exactly (fractions): two sign patterns that agree on each bond with correlation 1 - t have
|E <s_x s_y>_J <s_x s_y>_J'| <= (1 - t)^|x-y|, for different strengths on every bond and different temperatures of the two copies.
Also: every coefficient of <s_x s_y> in the signs belongs to a set of bonds in which x and y are joined."""
import itertools
import random
from fractions import Fraction as F


def corr(n, bonds, u, x, y):
    """<s_x s_y> for every sign pattern; weight prod (1 + sign u_e s_e)"""
    out = []
    for sg in itertools.product((1, -1), repeat=len(bonds)):
        Z = N = F(0)
        for sp in itertools.product((1, -1), repeat=n - 1):
            s = (1,) + sp
            w = F(1)
            for (a, b), v, e in zip(bonds, u, sg): w *= 1 + e * v * s[a] * s[b]
            Z += w
            N += w * s[x] * s[y]
        out.append(N / Z)
    return out


def coeffs(f, m):
    f = list(f)
    for i in range(m):          # bit order: first bond = highest place
        h = 1 << i
        for j in range(0, len(f), 2 * h):
            for k in range(j, j + h): f[k], f[k + h] = (f[k] + f[k + h]) / 2, (f[k] - f[k + h]) / 2
    return f


def dist(n, bonds, x, y):
    seen, d = {x}, 0
    while y not in seen:
        new = {b for a, b in bonds if a in seen} | {a for a, b in bonds if b in seen}
        if new <= seen: return None
        seen, d = seen | new, d + 1
    return d


random.seed(11)
graphs = {"path 4": (4, [(0, 1), (1, 2), (2, 3)]), "square": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
          "ladder": (6, [(0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)])}
bad = cases = split = 0
closest = F(0)
for name, (n, bonds) in graphs.items():
    m = len(bonds)
    for x, y in itertools.combinations(range(n), 2):
        for rep in range(2):
            fs = [coeffs(corr(n, bonds, [F(random.randint(1, 19), 20) for _ in bonds], x, y), m) for _ in range(2)]
            for S in range(1 << m):
                sub = [bonds[i] for i in range(m) if S >> (m - 1 - i) & 1]
                if fs[0][S] != 0 and dist(n, sub, x, y) is None: split += 1
            d = dist(n, bonds, x, y)
            for t in (F(1, 10), F(1, 2), F(9, 10)):
                v = sum(a * b * (1 - t) ** bin(S).count("1") for S, (a, b) in enumerate(zip(*fs)))
                cases += 1
                bad += abs(v) > (1 - t) ** d
                closest = max(closest, abs(v) / (1 - t) ** d)
print("cases", cases, "above the bound", bad, "largest quotient %.4f" % float(closest), "| coefficients where x, y are not joined:", split)
