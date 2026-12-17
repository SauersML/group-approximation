"""Sign patterns of natural expressions in the exact power series (see exact.py)."""
import sys
from collections import defaultdict
from fractions import Fraction as F

W = int(sys.argv[1])
NEWTON1 = len(sys.argv) > 2  # only the first policy (linear equation)


def unit(i):
    return tuple(1 if j == i - 1 else 0 for j in range(W))


def add(a, b):
    return tuple(p + q for p, q in zip(a, b))


WT = {}


def wt(a):
    if a not in WT:
        WT[a] = sum((i + 1) * k for i, k in enumerate(a))
    return WT[a]


def mul(p, q, cap):
    r = defaultdict(F)
    q = sorted(((wt(b), b, d) for b, d in q.items()), key=lambda t: t[0])
    for a, c in p.items():
        wa = wt(a)
        for w, b, d in q:
            if wa + w > cap:
                break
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
Z = tuple([0] * W)
G = {1: {U[i]: F(2, i) for i in range(1, W + 1)}}
b = {1: [None] + [der(G[1], i) for i in range(1, W + 1)]}
for n in range(2, W + 1):
    K = defaultdict(F)
    for n1 in range(1, n + 1):
        for i in range(1, W + 1):
            n2 = n + 1 - n1
            if not NEWTON1 and 2 <= n1 <= n - 1:
                for a, c in mul(b[n1][i], b[n2][i], W - i).items():
                    K[add(a, U[i])] += F(i, 2) * c
    for n1 in range(1, n):
        n2 = n - n1
        if NEWTON1 and n1 > 1 and n2 > 1:
            continue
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
    p = sum(1 for v in G[n].values() if v > 0)
    print("degree", n, "coefficient of x1^n", float(G[n].get(tuple([n] + [0] * (W - 1)), 0)), "positive", p, "of", len(G[n]))
if NEWTON1:
    sys.exit()

B = {i: {} for i in range(1, W + 1)}
for n in b:
    for i in range(1, W + 1):
        B[i].update(b[n][i])


def lin(*t):
    r = defaultdict(F)
    for c, p in t:
        for a, v in p.items():
            r[a] += c * v
    return r


def inv(p, cap):
    c0 = p[Z]
    d = {a: -v / c0 for a, v in p.items() if a != Z}
    r, t = {Z: F(1)}, {Z: F(1)}
    for _ in range(cap):
        t = mul(t, d, cap)
        for a, v in t.items():
            r[a] = r.get(a, F(0)) + v
    return {a: v / c0 for a, v in r.items()}


def show(name, p, cap):
    v = [c for a, c in p.items() if a != Z and wt(a) <= cap and c]
    neg = min([(wt(a), a, c) for a, c in p.items() if a != Z and wt(a) <= cap and c < 0], default=None)
    pos = min([(wt(a), a, c) for a, c in p.items() if a != Z and wt(a) <= cap and c > 0], default=None)
    f = lambda t: None if t is None else ({i + 1: k for i, k in enumerate(t[1]) if k}, str(t[2]))
    print("%-28s const %-10s +%d -%d first+ %s first- %s" % (
        name, p.get(Z, 0), sum(1 for c in v if c > 0), sum(1 for c in v if c < 0), f(pos), f(neg)))


for i in range(1, 4):
    for j in range(i, 5):
        k = i + j
        cap = W - k
        t = lin((1, B[i]), (1, B[j]), (-1, B[k]))
        show("theta %d %d" % (i, j), t, cap)
        show("b_i-b_k %d %d" % (i, k), lin((1, B[i]), (-1, B[k])), cap)
        q = lin((1, mul(t, t, cap)), (-1, mul(B[i], B[i], cap)), (-1, mul(B[j], B[j], cap)))
        show("q %d %d" % (i, j), q, cap)
        show("sup2 %d %d" % (i, j), lin((-(i * i + i * j + j * j), B[k]), (i * i, B[i]), (j * j, B[j])), cap)
        show("sum k b %d %d" % (i, j), lin((-k, B[k]), (i, B[i]), (j, B[j])), cap)
        ri, rj, rk = inv(B[i], cap), inv(B[j], cap), inv(B[k], cap)
        show("r_k-r_i-r_j %d %d" % (i, j), lin((1, rk), (-1, ri), (-1, rj)), cap)
        show("theta/b_i %d %d" % (i, j), mul(t, ri, cap), cap)
        show("b_k/b_i %d %d" % (k, i), mul(B[k], ri, cap), cap)
        show("k b_k/(i b_i) - .. q r_i r_j", mul(mul(q, ri, cap), rj, cap), cap)
        show("q r_i^2", mul(mul(q, ri, cap), ri, cap), cap)
