"""Upper bound for the constant C of the claim
kun-expander-theorem-with-linear-rate for the group
< x_0..x_6 | x_i x_{i+1} x_{i+3} = 1 > (indices modulo 7), 14 letters.
The identity is Ozawa's (arXiv:1312.5431, Example 5), written in the free group
ring. The constants are those of Section 3 of the proof
page, but K is the best integer with p <= 1/2, not the least one. The proof works
for each such K. The factor 21 can be lowered to 15.
Run with: uv run --with numpy python constant-for-seven-letters.py"""
import math, sys, time
import numpy as np
S = 14; m = 28
# letter s in 0..6 is x_s, letter s+7 is x_s^{-1} as an element of S.
# a word is a tuple of (letter, +-1), leftmost applied last.
def img(w):   # free image in x_i^{+-1}, as (i, sign)
    out = []
    for (l, e) in w:
        t = (l % 7, e if l < 7 else -e)
        if out and out[-1][0] == t[0] and out[-1][1] == -t[1]: out.pop()
        else: out.append(t)
    return tuple(out)
rules = {}
for i in range(7):
    a, b, c = i, (i+1) % 7, (i+3) % 7
    for (p, q, r) in ((a, b, c), (b, c, a), (c, a, b)):
        rules[((p, 1), (q, 1))] = ((r, -1),)
        rules[((q, -1), (p, -1))] = ((r, 1),)
def nf(w):
    v = img(w)
    return rules.get(v, v)
def red(w):
    out = []
    for l in w:
        if out and out[-1][0] == l[0] and out[-1][1] == -l[1]: out.pop()
        else: out.append(l)
    return tuple(out)
def winv(w): return tuple((i, -s) for (i, s) in reversed(w))
Adj = np.zeros((S, S))
for x in range(S):
    for y in range(S):
        if x != y and len(nf(winv(((x, 1),)) + ((y, 1),))) == 1: Adj[x, y] = 1
assert (Adj == Adj.T).all() and (Adj.sum(0) == 3).all()
ev = np.linalg.eigvalsh(np.eye(S) - Adj/3)
l1 = ev[1]; print("link gap", l1, 1 - math.sqrt(2)/3)
lam = 2 - 1/l1; kap = lam/2
M = ((np.eye(S) - Adj/3)/l1 + np.ones((S, S))/S - np.eye(S))/S
w, U = np.linalg.eigh(M); assert w.min() > -1e-12
R0 = np.diag(np.sqrt(np.maximum(w, 0))) @ U.T
xis = [{((x, 1),): R0[i, x]/2 for x in range(S)} for i in range(S) if w[i] > 1e-12]
D = {(): 0.5}
for i in range(S):
    D[((i, 1),)] = -1/(4*S); D[((i, -1),)] = -1/(4*S)
R = {}
def add(w, c):
    w = red(w); R[w] = R.get(w, 0) + c
for a, x in D.items():
    for b, y in D.items(): add(a + b, x*y)
    add(a, -kap*x)
for xi in xis:
    for a, x in xi.items():
        for b, y in xi.items(): add(winv(a) + b, -x*y)
R = {w: c for w, c in R.items() if abs(c) > 1e-13}
cl = {}
for w, c in R.items(): cl.setdefault(nf(w), []).append((w, c))
pairs = []
for g, lst in cl.items():
    s = sum(c for _, c in lst)
    assert abs(s) < 1e-12, (g, s)
    w0 = min((w for w, _ in lst), key=len)
    for w, c in lst:
        if w != w0: pairs.append((c, w, w0))
C0 = sum(abs(p[0]) for p in pairs)
rho = math.sqrt(1 - kap)
print(f"identity (2) holds in R[F] modulo {len(pairs)} pairs of words; lam={lam:.4f}"
      f" kap={kap:.4f} rho={rho:.4f} C0={C0:.3f}")

# The seven rules, each begun at any of its three letters: 21 turned rules.
# If the letter s+7 is the inverse permutation of the letter s, then a point is
# bad for one of the pairs of words exactly if one of these 21 fails there.
TURN = [r for i in range(7) for a_, b_, c_ in [(i, (i+1) % 7, (i+3) % 7)]
        for r in ((a_, b_, c_), (b_, c_, a_), (c_, a_, b_))]
rg = np.random.default_rng(5)
for n_ in (3, 5, 8, 40, 200):
    for _ in range(40):
        P = [rg.permutation(n_) for _ in range(7)]
        if rg.random() < 0.5:      # near an exact picture: all rules hold for
            z = np.roll(np.arange(n_ // 3 * 3).reshape(-1, 3), 1, 1).ravel()
            z = np.concatenate([z, np.arange(n_ // 3 * 3, n_)])
            P = [z.copy() for _ in range(7)]        # x_i = one 3-cycle
            for _ in range(rg.integers(0, 3)):
                s_ = rg.integers(7)
                i_, j_ = rg.choice(n_, 2, replace=False)
                P[s_][[i_, j_]] = P[s_][[j_, i_]]
        P = P + [np.argsort(p) for p in P]
        Pi = [np.argsort(p) for p in P]

        def act(w):
            x = np.arange(n_)
            for l_ in reversed(w):
                x = (P if l_[1] == 1 else Pi)[l_[0]][x]
            return x
        b1 = np.zeros(n_, bool)
        b2 = np.zeros(n_, bool)
        b3 = np.zeros(n_, bool)
        for _c, u_, v_ in pairs:
            b1 |= act(u_) != act(v_)
        for k_, (a_, b_, c_) in enumerate(TURN):
            f_ = P[a_][P[b_][P[c_]]] != np.arange(n_)
            b2 |= f_
            if k_ % 3 == 0:
                b3 |= f_
        assert (b1 == b2).all() and b2.sum() <= 21 * b3.sum()
print("630 pairs = 21 turned rules: checked on 200 pictures")

S_, m_ = 14, 28
kappa = lam / 2
rho_ = math.sqrt(1 - kappa)
c = 36 / (kappa * m_)
gam, h = 1 / (4 * c), 1 / (200 * c)
L = 2 + 4 * S_ / gam
L1 = c * (11 * L + 5)
Mc = max(1, 8 * L1)
eps = 2 / Mc
print("relations used", len({(u, v) for _, u, v in pairs}), "longest word",
      max(max(len(u), len(v)) for _, u, v in pairs))
print("lam %.4f c %.3f gamma %.5f h %.2e L %.0f M %.3g" % (lam, c, gam, h, L,
                                                         Mc))
best = None
for K in range(1, 3000):
    p = 64 / math.sqrt(kappa) * rho_ ** K
    if p > 0.5:
        continue
    q = 64 / (math.sqrt(kappa) * rho_ ** K)
    need = min(1 / 32, h * c, eps / (4 * m_))
    J = max(1, math.ceil(math.log(need) / math.log(p)))
    C1 = max(18 / kappa * (2 * q + 1), m_ * q) * 2 ** J * C0
    delta = min(1 / 4, eps / (8 * m_)) / C1
    w = J * K
    zeta = C1 * w * (2 + 4 * c + 2 + 2 / h)
    C2 = (Mc / 4 * m_ * w / delta + Mc * (2 * C1 * w + h * zeta) + L * zeta
          + C1 * w + w / delta)
    if best is None or 2 * C2 < best[0]:
        best = (2 * C2, K, J, p, C1, delta)
    if K == next(k for k in range(1, 3000)
                 if 64 / math.sqrt(kappa) * rho_ ** k <= 0.5):
        print("least K", K, "J", J, "C %.3g" % (2 * C2))
print("best C %.3g with K %d J %d p %.2g C1 %.3g delta %.3g" % best)
C = 21 * best[0]
print("C for the seven rules as printed: 21 times as much, %.3g" % C)
for e, eta in ((0.1, 0.01), (0.01, 0.01)):
    print("eps", e, "eta", eta, "N %.3g" % (C / e * math.log(1 / eta)))
print("exact pictures: 2/(lam S) = %.3f" % (2 / (lam * S_)))
