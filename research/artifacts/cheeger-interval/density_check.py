"""Exact check of property 4 in Section 1 of the proof.

For small primes p and fractions m/n the graph Theta on SL_2(p) x Z/n is built.
Each edge is divided between its two ends as in the proof.  Checked:
 - every share lies in [0,1] and the two shares of an edge have sum 1,
 - every vertex receives exactly 3 + m/n,
 - the average degree is 6 + 2m/n,
 - in 200 random sets U (balls and random sets) E(U) <= (3 + m/n)|U|.
For such small p the graph may have short cycles or double edges; this does
not matter for the count (a loop or double edge is counted as it is).
"""
from fractions import Fraction as Fr
from math import floor
import random


def mul(x, y, p):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e + b*g) % p, (a*f + b*h) % p, (c*e + d*g) % p, (c*f + d*h) % p)


def gens(p):
    A, B, Bi = (1, 2, 0, 1), (1, 0, 2, 1), (1, 0, -2, 1)
    out, x = [], A
    for _ in range(4):
        out.append(tuple(t % p for t in x))
        x = mul(mul(B, x, p), Bi, p)
    return out


def test(p, m, n, rnd):
    a, b, b2, c = gens(p)
    H = [(x, y, z, t) for x in range(p) for y in range(p) for z in range(p)
         for t in range(p) if (x*t - y*z) % p == 1]
    r = Fr(m, n)
    fl = [floor(i * r) for i in range(n + 1)]
    M = {i for i in range(n) if fl[i+1] - fl[i] == 1}
    s = [(i + 1) * r - fl[i + 1] for i in range(n)]
    edges = []
    for h in H:
        for i in range(n):
            edges.append(((h, i), (mul(h, a, p), (i+1) % n), s[i], 1 - s[i]))
            for g in (b, b2):
                edges.append(((h, i), (mul(h, g, p), i), Fr(1, 2), Fr(1, 2)))
            if i in M:
                edges.append(((h, i), (mul(h, c, p), i), Fr(1, 2), Fr(1, 2)))
    load, nb = {}, {}
    for u, v, x, y in edges:
        assert 0 <= x <= 1 and x + y == 1
        load[u] = load.get(u, 0) + x
        load[v] = load.get(v, 0) + y
        nb.setdefault(u, []).append(v)
        nb.setdefault(v, []).append(u)
    V = len(H) * n
    assert len(M) == m and len(load) == V
    assert all(x == 3 + r for x in load.values())
    assert Fr(2 * len(edges), V) == 6 + 2 * r
    verts = list(load)
    best = Fr(0)
    for t in range(200):
        size = rnd.randrange(1, V + 1)
        if t % 2:
            U = set(rnd.sample(verts, size))
        else:
            U, todo = set(), [rnd.choice(verts)]
            while todo and len(U) < size:
                u = todo.pop(0)
                if u not in U:
                    U.add(u)
                    todo += nb[u]
        E = sum(1 for u, v, _, _ in edges if u in U and v in U)
        assert E <= (3 + r) * len(U)
        best = max(best, Fr(2 * E, len(U)))
    print(f"p={p} m/n={m}/{n} vertices={V} average degree={6 + 2*r}"
          f" densest set tried={float(best):.4f} ok")


rnd = random.Random(1)
for p, m, n in ((3, 0, 1), (3, 2, 5), (3, 3, 7), (5, 1, 2), (5, 2, 3)):
    test(p, m, n, rnd)
