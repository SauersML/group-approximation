"""Attempt 20: can the two noise steps of Pei (doi:10.5281/zenodo.25042583, Theorem 1) give E g^2 <= E Z g^2 ?

Bonds side by side between 0 and x, strengths u_e.  P: independent signs y_e with means u_e.  g(y) = <s_0 s_x>.
The argument needs, for every set S of bonds with even degree everywhere (here: every S with |S| even),
    E_P[y_S g] >= u_S E_P[g].
Exact fractions.  Also printed: fair and planted mean of g^2, where the claim itself is a theorem.
"""
from fractions import Fraction as F
from itertools import combinations, product


def corr(y, u):
    p = q = F(1)
    for a, b in zip(y, u):
        p *= 1 + a * b
        q *= 1 - a * b
    return (p - q) / (p + q), (p + q) / 2


def prod(xs):
    r = F(1)
    for x in xs:
        r *= x
    return r


def run(u):
    k = len(u)
    fair = planted = eg = F(0)
    need = {S: F(0) for r in range(2, k + 1, 2) for S in combinations(range(k), r)}
    for y in product((1, -1), repeat=k):
        g, z = corr(y, u)
        fair += g * g / 2**k
        planted += z * g * g / 2**k
        w = prod((1 + a * b) / 2 for a, b in zip(y, u))
        eg += w * g
        for S in need:
            need[S] += w * g * prod(F(y[i]) for i in S)
    assert eg == planted                      # mean of g under P is the planted mean of g^2
    bad = [(S, v - prod(u[i] for i in S) * eg) for S, v in need.items()]
    bad = [(S, d) for S, d in bad if d < 0]
    print(k, "bonds, strengths", *u, "| fair %.6f planted %.6f" % (fair, planted), "claim", fair <= planted,
          "| sets that fail:", len(bad), "of", len(need), *(("e.g. S = %s: %s = %.6f" % (bad[0][0], bad[0][1], bad[0][1]),) if bad else ()))


for u in (F(1, 10), F(1, 2), F(9, 10)):
    for k in (2, 3, 4, 5):
        run([u] * k)
