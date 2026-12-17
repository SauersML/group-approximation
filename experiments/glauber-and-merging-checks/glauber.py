# Independent checks for four statements on Glauber dynamics. Exact where it says exact, otherwise floating point.
from fractions import Fraction as F
from itertools import product
from math import exp, cosh
import random
import numpy as np

# 1. EXACT: path u-a-b-v, weights prod x_e^{(s s'+1)/2}; one uniformly chosen spin is redrawn per step. dbar(t) over all pairs.
S = list(product((0, 1), repeat=4)); ix = {s: i for i, s in enumerate(S)}      # order u, a, b, v
def chain(xs):
    w = {}
    for s in S:
        p = F(1)
        for i in range(3):
            if s[i] == s[i + 1]: p *= xs[i]
        w[s] = p
    P = [[F(0)] * 16 for _ in S]
    for s in S:
        for i in range(4):
            t = [tuple(c if j == i else s[j] for j in range(4)) for c in (0, 1)]
            z = w[t[0]] + w[t[1]]
            for y in t: P[ix[s]][ix[y]] += w[y] / z / 4
    return P
def mul(A, B): return [[sum(a * B[k][j] for k, a in enumerate(r) if a) for j in range(16)] for r in A]
def dbar(M):
    b = (F(-1), 0, 0)
    for i in range(16):
        for j in range(i): b = max(b, (sum(max(x - y, 0) for x, y in zip(M[i], M[j])), i, j))
    return b
A, B = chain((F(3000), F(10), F(150))), chain((F(3000), F(200), F(150)))
MA, MB, down = A, B, []
for t in range(1, 41):
    if t > 1: MA, MB = mul(MA, A), mul(MB, B)
    a, b = dbar(MA), dbar(MB)
    if b[0] < a[0]: down.append(t)
    if t in (1, 2, 5, 6, 20, 40): print('exact t', t, 'weak %.6f' % float(a[0]), 'strong %.6f' % float(b[0]), 'pairs', a[1:], b[1:])
print('exact: stronger bond gives smaller dbar at t =', down)

# general machinery, floating point: weights on {-1,1}^n, heat bath with rates, odd gap of the chain averaged over the fast spins
def spins(n): return np.array(list(product((1, -1), repeat=n)), float)
def weight(J, s): return np.exp(np.einsum('xi,ij,xj->x', s, np.triu(J, 1), s))
def flipidx(n): return [np.arange(2 ** n) ^ (1 << (n - 1 - i)) for i in range(n)]
def gapodd(w, n, slow, r):
    s = spins(n); fl = flipidx(n); k = len(slow); key = np.zeros(2 ** n, int)
    for a in slow: key = 2 * key + (s[:, a] < 0)
    m = 2 ** k; W = np.bincount(key, w, m); D = np.zeros((m, m))
    for a in slow:
        c = r[a] * w * w[fl[a]] / (w + w[fl[a]])
        for x in range(2 ** n):
            i, j = key[x], key[fl[a][x]]; D[i, i] += c[x] / 2; D[j, j] += c[x] / 2; D[i, j] -= c[x] / 2; D[j, i] -= c[x] / 2
    O = np.zeros((m, m // 2))
    for i in range(m // 2): O[i, i] = 1; O[m - 1 - i, i] = -1
    d = np.sqrt(np.diag(O.T @ np.diag(W) @ O)); return np.linalg.eigvalsh((O.T @ D @ O) / d[:, None] / d[None])[0]

# 2. at most two slow spins: signs never give a smaller odd gap; a stronger bond never gives a larger one
random.seed(12); rng = np.random.default_rng(12); lo, hi = 9, 0
for _ in range(1500):
    n = random.choice((2, 3, 4, 5)); k = random.choice((1, 2)); J = np.triu(rng.random((n, n)) * 2 * (rng.random((n, n)) < .8), 1); J = J + J.T
    e = np.triu(rng.choice((1, -1), (n, n)), 1); e = e + e.T; r = rng.random(n) + .05; sl = list(range(k)); s = spins(n)
    g = gapodd(weight(J, s), n, sl, r); lo = min(lo, gapodd(weight(J * e, s), n, sl, r) / g)
    i, j = random.sample(range(n), 2); K = J.copy(); K[i, j] += .5; K[j, i] += .5; hi = max(hi, gapodd(weight(K, s), n, sl, r) / g)
print('two slow spins: min signed/ferro', lo, ' max stronger/weaker', hi)

# 3. numbers on the open page
def gapfull(w, n, r): return gapodd(w, n, list(range(n)), r)
s = spins(4)
for K in (0, .1):
    print('four-spin term', K, 'gap %.6f' % gapfull(np.exp(.5 * s[:, 0] * (s[:, 1] + s[:, 2] + s[:, 3]) + K * s.prod(1)), 4, [.1, 1, 1, 1]))
def word(J01, wd=(1, 0, 1, 0, 1, 3, 0, 1, 0, 1, 0, 1)):
    J = np.zeros((4, 4)); J[1, 2] = J[2, 1] = 2.628; J[0, 1] = J[1, 0] = J01; J[0, 3] = J[3, 0] = 1.336
    w = weight(J, s); fl = flipidx(4); f = s[:, 1].copy()
    for x in reversed(wd): f = (w * f + (w * f)[fl[x]]) / (w + w[fl[x]])
    return (w * s[:, 1] * f).sum() / w.sum()
for h in (1e-3, 1e-4): print('word: derivative', (word(1.784 + h) - word(1.784 - h)) / 2 / h)

# 4. sweeps: n t_mix(P_alpha) >= t_rel(P)/20, on random three-, four- and five-spin systems with any interactions
mn = 9e9
for _ in range(300):
    n = random.choice((3, 4, 5)); w = np.exp(rng.normal(size=2 ** n) * random.choice((.3, 1, 3))); w /= w.sum(); fl = flipidx(n); Ps = []
    for i in range(n):
        P = np.zeros((2 ** n, 2 ** n))
        for x in range(2 ** n): y = fl[i][x]; P[x, x] = w[x] / (w[x] + w[y]); P[x, y] = w[y] / (w[x] + w[y])
        Ps.append(P)
    R = np.sqrt(w); M = sum(Ps) / n; ev = np.linalg.eigvalsh(R[:, None] * M / R[None]); rel = 1 / (1 - ev[-2])
    Q = np.linalg.multi_dot([Ps[i] for i in rng.permutation(n)]); X = Q; t = 1
    while .5 * np.abs(X - w).sum(1).max() > .25 and t < 100000: X = X @ Q; t += 1
    mn = min(mn, n * t / rel)
print('sweeps: min of n t_mix(sweep) / t_rel =', mn, '(must be at least 0.05)')
