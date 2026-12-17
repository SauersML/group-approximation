"""Three Fleming-Viot particles on a birth-death chain 1..m, killed only below site 1: is a certain kernel positive definite?  Exact fractions.

w_3(x,y;z) = chance that in the end all particles descend from the one at z, against rivals at x and y;  V(y,z) = the same when the third
particle has just died, = the value of w_3 at x = wall.  K_z(x,y) = 1 - V(x,z) - V(y,z) + w_3(x,y;z).
Without rebirth K_z(x,y) = P(x and y both outlive z), which is positive definite in (x,y).  Then K_z(x,x) = w_1(x;z,z).
If K_z is positive definite, two particles of one family do better when they move independently than when they move together,
and from this follows that a family of one never gains by getting older.
The sign of every pivot in the elimination of K_z is exact: all pivots > 0 means positive definite.
"""
import sys
import time
from fractions import Fraction as F


def solve(u, d):
    """w[x,y,z] with x <= y rivals, z the particle asked for; and V[y,z]."""
    m = len(u)
    keys = [(x, y, z) for x in range(m) for y in range(x, m) for z in range(m)]
    pos = {k: i for i, k in enumerate(keys)}
    at = lambda x, y, z: pos[(min(x, y), max(x, y), z)]
    rows = []
    for x, y, z in keys:
        row = {-1: F(0)}

        def add(q, v):
            row[q] = row.get(q, F(0)) + v
        for a, b in ((x, y), (y, x)):                 # the rival at a moves or dies
            add(at(x, y, z), -(u[a] + d[a]))
            if u[a]:
                add(at(a + 1, b, z), u[a])
            if a:
                add(at(a - 1, b, z), d[a])
            else:                                     # copy of b: two rivals at b; copy of z: 1 - w_3(z,z;b)
                add(at(b, b, z), d[0] / 2)
                add(at(z, z, b), -d[0] / 2)
                row[-1] -= d[0] / 2
        add(at(x, y, z), -(u[z] + d[z]))
        if u[z]:
            add(at(x, y, z + 1), u[z])
        if z:
            add(at(x, y, z - 1), d[z])
        rows.append(row)
    piv = {}
    for r in rows:
        while True:
            c = min(q for q in r if q >= 0 and r[q] != 0)
            f = r[c]
            if c not in piv:
                piv[c] = {q: v / f for q, v in r.items() if v != 0 or q == -1}
                break
            for q, v in piv[c].items():
                r[q] = r.get(q, F(0)) - f * v
    w = [F(0)] * len(keys)
    for c in sorted(piv, reverse=True):
        w[c] = piv[c][-1] - sum(v * w[q] for q, v in piv[c].items() if q > c)
    g = lambda x, y, z: w[at(x, y, z)]
    V = {(y, z): (g(y, y, z) + 1 - g(z, z, y)) / 2 for y in range(m) for z in range(m)}
    return g, V


def pivots(K):
    """Pivots of a symmetric matrix, in fractions; stops at the first one that is not positive."""
    K = [r[:] for r in K]
    out = []
    for i in range(len(K)):
        p = K[i][i]
        out.append(p)
        if p <= 0:
            break
        for j in range(i + 1, len(K)):
            f = K[j][i] / p
            K[j] = [a - f * b for a, b in zip(K[j], K[i])]
    return out


def test(name, u, d):
    m = len(u)
    t = time.time()
    g, V = solve(u, d)
    bad, least = [], None
    twins = None
    for z in range(m):
        K = [[1 - V[x, z] - V[y, z] + g(x, y, z) for y in range(m)] for x in range(m)]
        p = pivots(K)
        if p[-1] <= 0:
            bad.append((z + 1, len(p), float(p[-1])))
        rel = min(float(a / K[i][i]) for i, a in enumerate(p))
        least = rel if least is None else min(least, rel)
        E = [[F(0)] * (m + 1)] + [[F(0)] + r for r in K]      # the wall is site 0, K = 0 there
        for x in range(1, m + 1):
            up = u[x - 1] * (E[x + 1][x + 1] - 2 * E[x][x + 1] + E[x][x]) if x < m else 0
            v = up + d[x - 1] * (E[x - 1][x - 1] - 2 * E[x][x - 1] + E[x][x])
            twins = v if twins is None else min(twins, v)
    if name:
        print(f'{name} m={m}: smallest pivot / diagonal {least:.3e}, not positive definite for z in {bad}; smallest gain from moving apart {float(twins):.3e}'
              f'  ({time.time() - t:.1f} s)', flush=True)
    return bad, least, twins


if __name__ == '__main__':
    top, seconds, seed = (int(sys.argv[i]) if len(sys.argv) > i else q for i, q in ((1, 4), (2, 0), (3, 1)))
    for m in range(1, top + 1):
        test('wedge', [F(1)] * (m - 1) + [F(0)], [F(1)] * (m - 1) + [F(2) if m > 1 else F(1)])
    if seconds:
        import random
        random.seed(seed)
        for m in (2, 3, 4, 5):
            for width in (3.0, 30.0, 1000.0):
                start, k, nb, nt, first = time.time(), 0, 0, 0, None
                while time.time() - start < seconds:
                    u, d = ([F(max(1, round(1000 * width ** random.uniform(-1, 1))), 1000) for _ in range(m)] for _ in range(2))
                    u[-1] = F(0)
                    bad, least, twins = test('', u, d)
                    k += 1
                    nb += bool(bad)
                    nt += twins < 0
                    if bad and first is None:
                        first = ([float(a) for a in u], [float(a) for a in d], bad)
                print(f'random m={m} width={width}: {k} chains, not positive definite in {nb}, moving apart hurts in {nt}; first: {first}', flush=True)
