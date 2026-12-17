"""two_cycles_check.py : every step of the proof for two independent cycles, with fractions at random points (a check of the algebra, not a proof).
Also: the walk form of the flip inequality gives the same numbers as the graph (K_4, all signs and spins)."""
import itertools
import random
from fractions import Fraction as F

random.seed(8)
r = lambda: F(random.choice((0, 1, 2, 5, 10, 15, 18, 19)), 20)
bad = {}


def need(name, ok): bad[name] = bad.get(name, 0) + (not ok)


for _ in range(3000):
    p1, p2, p3, q1, q2, q3 = (r() for _ in range(6))
    n1, n2, n3 = p1 * q1, p2 * q2, p3 * q3
    nu, M = {}, {}
    for w in itertools.product((1, -1), repeat=2):
        z1, z2 = w
        z3 = z1 * z2
        nu[w] = 1 + z1 * n2 * n3 + z2 * n1 * n3 + z3 * n1 * n2
        M[w] = q1 * q2 * q3 + z1 * q1 * p2 * p3 + z2 * q2 * p1 * p3 + z3 * q3 * p1 * p2
    W = sum(M[w] ** 2 * (1 - nu[w[0], -w[1]] ** 2 / nu[w] ** 2) for w in nu)
    x, y, m, K = p1 ** 2, q1 ** 2, n2 * n3, (1 - n2 ** 2) * (1 - n3 ** 2)
    P = {s: 1 + s * m for s in (1, -1)}
    Q = {s: n3 + s * n2 for s in (1, -1)}
    a = {s: q2 * q3 + s * p2 * p3 for s in (1, -1)}
    b = {s: q2 * p3 + s * q3 * p2 for s in (1, -1)}
    S = lambda x, y: sum(P[s] * Q[s] * (a[s] * P[s] - x * b[s] * Q[s]) * (b[s] * P[s] - y * a[s] * Q[s]) / (P[s] ** 2 - x * y * Q[s] ** 2) ** 2 for s in (1, -1))
    need("W = 16 n1^2 S(x,y)", W == 16 * n1 ** 2 * S(x, y))
    need("K = P^2 - Q^2", all(P[s] ** 2 - Q[s] ** 2 == K for s in P))
    L = {s: a[s] * P[s] - b[s] * Q[s] for s in P}
    N = {s: b[s] * P[s] - a[s] * Q[s] for s in P}
    need("L = L1 +- L2", all(L[s] == q2 * q3 * (1 - p2 ** 2) * (1 - p3 ** 2) + s * p2 * p3 * (1 - q2 ** 2) * (1 - q3 ** 2) for s in P))
    need("N = N1 +- N2", all(N[s] == q2 * p3 * (1 - p2 ** 2) * (1 - q3 ** 2) + s * p2 * q3 * (1 - q2 ** 2) * (1 - p3 ** 2) for s in P))
    need("K b = P N + Q L", all(K * b[s] == P[s] * N[s] + Q[s] * L[s] for s in P))
    need("endpoints: S(x,y) >= min", S(x, y) >= min(S(F(1), x * y), S(x * y, F(1))))
    i = sum(P[-s] ** 4 * P[s] ** 2 * Q[s] * b[s] * L[s] for s in P)
    ii = sum(P[-s] ** 4 * P[s] * Q[s] * L[s] * N[s] + 2 * K * P[-s] ** 2 * P[s] ** 2 * Q[s] * b[s] * L[s] for s in P)
    iii = sum(P[-s] ** 2 * P[s] * Q[s] * L[s] * N[s] for s in P)
    iv = sum(P[s] ** 2 * Q[s] * b[s] * L[s] for s in P)
    v = sum(P[s] * Q[s] * L[s] * N[s] for s in P)
    for name, t in (("i", i), ("ii", ii), ("iii", iii), ("iv", iv), ("v", v)): need(name + " >= 0", t >= 0)
    t = 1 - y
    d = {s: P[s] ** 2 - y * Q[s] ** 2 for s in P}
    need("sum at x = 1", S(F(1), y) * (d[1] * d[-1]) ** 2 == t ** 3 * i + t ** 2 * y * ii + t * y ** 2 * (2 * K * iii + K ** 2 * iv) + y ** 3 * K ** 2 * v)
    p, q = sum(P[-s] ** 3 * Q[s] * L[s] * N[s] for s in P), sum(Q[s] ** 2 * L[s] ** 2 for s in P)
    need("ii rewritten", ii == P[1] * P[-1] * (sum((3 + m * m - s * m * (1 + 3 * m * m)) * Q[s] * L[s] * N[s] for s in P) + 2 * P[1] * P[-1] * q))
    sP, sQ, pP, pQ = p2 ** 2 + p3 ** 2, q2 ** 2 + q3 ** 2, (p2 * p3) ** 2, (q2 * q3) ** 2
    need("i rewritten", i == 2 * (P[1] * P[-1]) ** 2 * (pQ * (1 - p2 ** 2) * (1 - p3 ** 2) * ((1 + pP * pQ) * sP - 2 * pP * sQ) + pP * (1 - q2 ** 2) * (1 - q3 ** 2) * ((1 + pP * pQ) * sQ - 2 * pQ * sP)))
    need("i brackets", (1 + pP * pQ) * sP >= 2 * pP * sQ and (1 + pP * pQ) * sQ >= 2 * pQ * sP)
print("failures in 3000 random points:", bad)

# walk form against the graph: K_4, cycles through the edges away from 0
K4 = list(itertools.combinations(range(4), 2))
us = [F(3, 10), F(1, 2), F(7, 10), F(9, 10), F(2, 5), F(4, 5)]
cyc = [(0, 1, 3), (0, 2, 4), (1, 2, 5)]                      # 01 02 12 ; 01 03 13 ; 02 03 23, as edge numbers
vec = [sum(1 << i for i, c in enumerate(cyc) if e in c) for e in range(6)]
nu, M = [F(1)] + [F(0)] * 7, [F(1)] + [F(0)] * 7
for e, u in enumerate(us):
    eps = -1 if e == 0 else 1                                # path from 0 to 1: the edge 01
    nu = [(1 + u) / 2 * nu[w] + (1 - u) / 2 * nu[w ^ vec[e]] for w in range(8)]
    M = [(1 + u) / 2 * M[w] + eps * (1 - u) / 2 * M[w ^ vec[e]] for w in range(8)]
walk = sorted(sum(M[w] ** 2 * nu[w ^ h] ** 2 / nu[w] ** 2 for w in range(8)) / sum(x * x for x in M) for h in range(8))
Z, X = {}, {}
for J in itertools.product((1, -1), repeat=6):
    z = x = F(0)
    for s in itertools.product((1, -1), repeat=3):
        s, w = (1,) + s, F(1)
        for (i, j), g, u in zip(K4, J, us): w *= 1 + g * s[i] * s[j] * u
        z += w
        x += w * s[1]
    Z[J], X[J] = z, x
tot = sum(x * x for x in X.values())
graph = {sum(X[J] ** 2 * Z[tuple(i * j for i, j in zip(J, h))] ** 2 / Z[J] ** 2 for J in Z) / tot for h in Z}
print("walk form = graph on K_4:", set(walk) == graph, len(graph), "different values")
