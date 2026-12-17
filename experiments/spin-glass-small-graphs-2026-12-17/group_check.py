"""group_check.py : identities and examples for the page on the group form. Fractions only."""
import random
from fractions import Fraction as F

random.seed(12)
U = (0, 1, 4, 10, 16, 19)


def walk(r, steps):
    """steps (v, eps, u): laws of (end, sign) : x[+1], x[-1]"""
    n = 1 << r
    x = {1: [F(1)] + [F(0)] * (n - 1), -1: [F(0)] * n}
    for v, e, u in steps:
        p, q = (1 + u) / 2, (1 - u) / 2
        x = {s: [p * x[s][w] + q * x[s * e][w ^ v] for w in range(n)] for s in (1, -1)}
    return x


def W(nu, M, h): return sum(m * m * (1 - (nu[w ^ h] / nu[w]) ** 2) for w, m in enumerate(M))


bad = {}


def need(name, ok): bad[name] = bad.get(name, 0) + (not ok)


for run in range(400):
    r, h = random.choice((2, 3)), 1
    steps = [(v, e, F(random.choice(U), 20)) for v in range(2, 1 << r) for e in (1, -1) if random.random() < 0.7]
    x = walk(r, steps)
    nu = [a + b for a, b in zip(x[1], x[-1])]
    M = [a - b for a, b in zip(x[1], x[-1])]
    if min(nu) == 0: continue
    N = range(len(nu))
    # 1. the steps along h taken out: W with them = 16 xy S(x,y) / 16, pairs once
    p1, q1 = F(random.choice(U), 20), F(random.choice(U), 20)
    y = q1 ** 2
    z = walk(r, steps + [(1, 1, p1), (1, -1, q1)])
    n2, M2 = [a + b for a, b in zip(z[1], z[-1])], [a - b for a, b in zip(z[1], z[-1])]
    S = T = T0 = C0 = F(0)
    S1 = F(0)
    for w in N:
        if w & 1: continue
        P, Q, a, b = nu[w] + nu[w ^ 1], nu[w] - nu[w ^ 1], M[w] + M[w ^ 1], M[w] - M[w ^ 1]
        X, D = p1 ** 2, P * P - y * Q * Q
        S += P * Q * (a * P - X * b * Q) * (b * P - y * a * Q) / (P * P - X * y * Q * Q) ** 2
        S1 += P * Q * (a * P - b * Q) * (b * P - y * a * Q) / D ** 2
        K, L, R = P * P - Q * Q, a * P - b * Q, b * P - a * Q
        T += P * Q * L * R / (K * D) + (1 - y) * (P * Q * L) ** 2 / (K * D * D)
        t, al, be = Q / P, a / P, b / P
        T0 += P * Q * L * R / (K * P * P)
        C0 += P * P * t * (al - be * t) * (be - al * t) / (1 - t * t)
    c = 4 * p1 ** 2 * q1 ** 2
    need("steps along h taken out", W(n2, M2, 1) == c * S)
    need("S(1,y) = T(y) + squares", S1 == T)
    H = [x[1][w] * x[-1][w] / nu[w] for w in N]
    need("T(0) = covariance form", T0 == C0)
    need("T(0) = 4 x form with H", T0 == 4 * sum(H[w] * nu[w ^ 1] * (nu[w ^ 1] - nu[w]) / (nu[w ^ 1] + nu[w]) for w in N))
    need("T(0) >= 0", T0 >= 0)
    # 2. rare steps: any positive function f
    f = [F(random.randint(1, 30)) for _ in N]
    for s in N:
        left = sum(f[w ^ s] * f[w ^ 1] * (f[w ^ 1] - f[w]) / (f[w ^ 1] + f[w]) for w in N)
        right = sum((f[w] * f[w ^ s ^ 1] - f[w ^ 1] * f[w ^ s]) ** 2 / ((f[w] + f[w ^ 1]) * (f[w ^ s] + f[w ^ s ^ 1])) for w in N) / 2
        need("rare steps: sum of squares", left == right)
print("failures:", bad)

print("each power of t for itself (R = 1, all steps v = 1), signs (eps, eta) with strengths ++ 0.99, -+ 0.97, +- 0.96, -- 0.96:")
P, st = {}, [((1, 1), F(99, 100)), ((-1, 1), F(97, 100)), ((1, -1), F(96, 100)), ((-1, -1), F(96, 100))]
P = {(0, 1, 1): F(1)}
for (e, g), u in st:
    new = {}
    for (w, a, b), m in P.items():
        for k, c in (((w, a, b), (1 + u) / 2), ((w ^ 1, a * e, b * g), (1 - u) / 2)): new[k] = new.get(k, F(0)) + c * m
    P = new
for i in (0, 1, 2):
    tot, T = F(0), F(0)
    for w in (0, 1):
        p = sum(m for k, m in P.items() if k[0] == w)
        t, al, be = (sum(m * o(k) for k, m in P.items() if k[0] == w) / p for o in (lambda k: k[2], lambda k: k[1], lambda k: k[1] * k[2]))
        c = p * p * t ** (2 * i + 1) * (al - be * t) * (be - al * t)
        tot += c
        T += c / (1 - t * t)
    print("  i =", i, " plain %.3e" % tot, " with 1/(1 - t^2) %.3e" % T)
