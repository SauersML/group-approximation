"""Exact power series of the limit cost G near the state with one giant.

G = 1/2 sum_i i x_i b_i^2
    + 1/4 sum_{i,j} i j x_i x_j (2 b_i b_j + b_{i+j}^2 - 2 (b_i+b_j) b_{i+j}),
b_i = dG/dx_i,  G = 2 sum x_i/i + higher order.
Monomials are exponent tuples; everything is graded by degree and by weight
sum i k_i.  Prints the coefficients of x_1^n and checks signs.
"""
import sys
from collections import defaultdict
from fractions import Fraction as F

W = int(sys.argv[1])


def unit(i):
    t = [0] * W
    t[i - 1] = 1
    return tuple(t)


def add(a, b):
    return tuple(p + q for p, q in zip(a, b))


def wt(a):
    return sum((i + 1) * k for i, k in enumerate(a))


def mul(p, q, cap):
    r = defaultdict(F)
    for a, c in p.items():
        wa = wt(a)
        for b, d in q.items():
            if wa + wt(b) <= cap:
                r[add(a, b)] += c * d
    return r


def der(p, i):
    r = {}
    for a, c in p.items():
        if a[i - 1]:
            t = list(a)
            t[i - 1] -= 1
            r[tuple(t)] = c * a[i - 1]
    return r


U = [None] + [unit(i) for i in range(1, W + 1)]
G = {1: {U[i]: F(2, i) for i in range(1, W + 1)}}
b = {1: [None] + [der(G[1], i) for i in range(1, W + 1)]}
total = F(0)
for n in range(1, W + 1):
    if n > 1:
        K = defaultdict(F)
        for n1 in range(2, n):
            n2 = n + 1 - n1
            for i in range(1, W + 1):
                for a, c in mul(b[n1][i], b[n2][i], W - i).items():
                    K[add(a, U[i])] += F(i, 2) * c
        for n1 in range(1, n):
            n2 = n - n1
            m1 = {a: wt(a) * c for a, c in G[n1].items()}
            m2 = {a: wt(a) * c for a, c in G[n2].items()}
            for a, c in mul(m1, m2, W).items():
                K[a] += c / 2
            for k in range(2, W + 1):
                sq = mul(b[n1][k], b[n2][k], W - k)
                for i in range(1, k):
                    j = k - i
                    s = add(U[i], U[j])
                    for a, c in sq.items():
                        K[add(a, s)] += F(i * j, 4) * c
                    for a, c in mul(b[n1][k], b[n2][i], W - k).items():
                        K[add(a, s)] -= i * j * c
        G[n] = {a: -c / (2 * n - 1) for a, c in K.items() if c}
        b[n] = [None] + [der(G[n], i) for i in range(1, W + 1)]
    one = tuple([n] + [0] * (W - 1))
    c = G[n].get(one, F(0))
    total += c
    pos = sum(1 for v in G[n].values() if v > 0)
    print(n, c, float(c), "sum", float(total), "terms", len(G[n]), "positive", pos)
    if n in (2, 3):
        for a, v in sorted(G[n].items(), key=lambda t: (wt(t[0]), t[0]))[:12]:
            print("   ", {i + 1: k for i, k in enumerate(a) if k}, v)
    sys.stdout.flush()
