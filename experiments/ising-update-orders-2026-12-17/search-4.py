import numpy as np, math, sys, time
rng = np.random.default_rng(1)

def setup(n):
    N = 1 << n
    s = np.array([[1 if (x >> i) & 1 else -1 for i in range(n)] for x in range(N)], float)
    flip = np.array([[x ^ (1 << i) for i in range(n)] for x in range(N)])
    return s, flip

def model(J, s):
    e = 0.5 * np.einsum('xi,ij,xj->x', s, J, s)
    p = np.exp(e - e.max()); p /= p.sum()
    T = np.tanh(s @ J)          # T[x,v] = tanh(local field)
    return p, T

def upd(F, v, T, s, flip):
    plus = np.where(s[:, v] > 0, F, F[flip[:, v]])
    minus = np.where(s[:, v] > 0, F[flip[:, v]], F)
    return 0.5 * (1 + T[:, v]) * plus + 0.5 * (1 - T[:, v]) * minus

def ratios(F, p, s, flip):
    n = s.shape[1]
    c = (p * F) @ s
    d = np.array([(0.5 * (F - F[flip[:, w]]) * s[:, w]).max() for w in range(n)])
    A = max(d[w] / c[w] if c[w] > 1e-13 else 0 for w in range(n))
    B = F[-1] / c.sum()
    return A, B

def run_seq(J, seq, v, s, flip):
    p, T = model(J, s)
    F = s[:, v].copy()
    for u in reversed(seq):
        F = upd(F, u, T, s, flip)
    return ratios(F, p, s, flip)

def randJ(n):
    J = np.zeros((n, n))
    dens = rng.choice([0.4, 0.7, 1.0]); sc = rng.choice([0.2, 0.5, 1.0, 2.0])
    for i in range(n):
        for j in range(i):
            if rng.random() < dens:
                J[i, j] = J[j, i] = sc * rng.exponential()
    return J


def plusratio(F, p, s, flip):
    # start law mu(. | A plus); influence of w, against the influence at zero field
    n = s.shape[1]; N = len(p); c = (p * F) @ s; best = 0
    for A in range(N):
        on = ((np.arange(N) & A) == A); q = p * on; z = q.sum()
        for w in range(n):
            if (A >> w) & 1 or c[w] < 1e-11: continue
            up = q * (s[:, w] > 0); dn = q * (s[:, w] < 0)
            if up.sum() < 1e-14 or dn.sum() < 1e-14: continue
            d = 0.5 * ((up * F).sum() / up.sum() - (dn * F).sum() / dn.sum())
            best = max(best, d / c[w])
    return best

def ghs(F, p, s, g):
    q = p * np.exp(s @ g); q /= q.sum()
    m = q @ s; f = q @ F; S = s - m; G = F - f
    C = np.einsum('x,x,xa,xb->ab', q, G, S, S)
    c2 = (q * G) @ S
    return (C / (1e-9 + np.abs(c2).max())).max()

def getF(J, seq, v, s, flip):
    p, T = model(J, s); F = s[:, v].copy()
    for u in reversed(seq): F = upd(F, u, T, s, flip)
    return F, p


def walsh(F):
    f = F.copy(); N = len(f); k = 1
    while k < N:
        f = f.reshape(-1, 2, k); a = f[:, 0].copy(); b = f[:, 1].copy()
        f = np.stack([a + b, b - a], axis=1).reshape(-1); k *= 2
    return f / N      # coefficient of prod_{i in A} s_i

def corr_all(p, F):   # <F s_A> for all A
    return walsh(p * F) * len(p)

def ngratio(F, p, s):
    # <F s_A> against sum_w <F s_w> <s_{A minus w}>, all odd A of size >= 3
    N = len(p); n = s.shape[1]; c = corr_all(p, F); m = corr_all(p, np.ones(N)); best = 0
    for A in range(N):
        k = bin(A).count('1')
        if k < 3 or k % 2 == 0: continue
        rhs = sum(c[1 << w] * m[A ^ (1 << w)] for w in range(n) if (A >> w) & 1)
        if rhs > 1e-11: best = max(best, c[A] / rhs)
    return best


# Search kept away from the trivial equalities: couplings on a connected graph
# stay in [lo, hi], every vertex is updated, rhs must not be tiny.
def ng2(F, p, s):
    N = len(p); n = s.shape[1]; c = corr_all(p, F); m = corr_all(p, np.ones(N)); best = 0; arg = 0
    for A in range(N):
        k = bin(A).count('1')
        if k < 3 or k % 2 == 0: continue
        rhs = sum(c[1 << w] * m[A ^ (1 << w)] for w in range(n) if (A >> w) & 1)
        if rhs > 1e-7 and c[A] / rhs > best: best = c[A] / rhs; arg = A
    return best, arg

def bq(F, p, s): return F[-1] / ((p * F) @ s).sum()
def aq(F, p, s, flip):
    c = (p * F) @ s
    return max((0.5 * (F - F[flip[:, w]]) * s[:, w]).max() / c[w] for w in range(s.shape[1]) if c[w] > 1e-9) if (c > 1e-9).any() else 0

GR = {'star3': (4, [(0,1),(0,2),(0,3)]), 'star4': (5, [(0,1),(0,2),(0,3),(0,4)]),
 'star5': (6, [(0,1),(0,2),(0,3),(0,4),(0,5)]), 'K4': (4, [(i,j) for i in range(4) for j in range(i)]),
 'K5': (5, [(i,j) for i in range(5) for j in range(i)]), 'K23': (5, [(i,j) for i in range(2) for j in range(2,5)]),
 'K33': (6, [(i,j) for i in range(3) for j in range(3,6)]), 'spider': (7, [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6)]),
 'dstar': (6, [(0,1),(0,2),(0,3),(1,4),(1,5)]), 'tristar': (6, [(0,1),(1,2),(0,2),(0,3),(1,4),(2,5)])}

def mat(J, ed, x):
    for (i, j), y in zip(ed, x): J[i, j] = J[j, i] = y
    return J

def word(J, seq, v, s, flip, r):
    F, p = getF(J, seq, v, s, flip); return F, p

def semi(J, r, t, v, s, flip):
    p, T = model(J, s); N = len(p); n = s.shape[1]; q = np.sqrt(p); L = np.zeros((N, N))
    for u in range(n):
        pu = 0.5 * (1 + s[:, u] * T[:, u])      # chance to keep the present value
        L[np.arange(N), np.arange(N)] += r[u] * (pu - 1)
        L[np.arange(N), flip[:, u]] += r[u] * (1 - pu)
    S = q[:, None] * L / q[None, :]; S = 0.5 * (S + S.T); lam, V = np.linalg.eigh(S)
    if t is None:                              # slowest odd function
        F = None
        for k in range(N - 1, -1, -1):
            f = V[:, k] / q
            if abs(f[-1] + f[0]) < 1e-6 * abs(f[-1]): F = f * np.sign(f[-1]); break
        return F, p
    return (V @ (np.exp(lam * t) * (V.T @ (q * s[:, v])))) / q, p

def climb4(g, mode, tmax, lo, hi):
    n, ed = GR[g]; s, flip = setup(n); t0 = time.time(); cnt = 0
    top = {'NG': 0, 'B': 0, 'A': 0}; med = {'NG': [], 'B': [], 'A': []}
    kinds = ['NG', 'B'] + (['A'] if mode != 'word' else [])
    while time.time() - t0 < tmax:
        kind = kinds[cnt % len(kinds)]; cnt += 1
        x = np.exp(rng.uniform(math.log(lo), math.log(hi), len(ed)))
        v = int(rng.integers(n)); r = np.exp(rng.normal(size=n)); t = float(rng.uniform(0.5, 6))
        seq = list(rng.permutation(n)) + list(rng.integers(0, n, rng.integers(0, 3 * n))); rng.shuffle(seq)
        def val(x, seq, r, t):
            J = mat(np.zeros((n, n)), ed, x)
            if mode == 'word': F, p = getF(J, seq, v, s, flip)
            else: F, p = semi(J, r, None if mode == 'eig' else t, v, s, flip)
            if F is None: return 0
            if kind == 'NG': return ng2(F, p, s)[0]
            if kind == 'B': return bq(F, p, s)
            return aq(F, p, s, flip)
        cur = val(x, seq, r, t); first = cur
        for it in range(300):
            if time.time() - t0 > tmax: break
            x2, q2, r2, t2 = x.copy(), list(seq), r.copy(), t; k = rng.integers(3)
            if k <= 1: i = rng.integers(len(ed)); x2[i] = min(hi, max(lo, x2[i] * math.exp(0.6 * rng.normal())))
            elif mode == 'word':
                i = rng.integers(len(q2)); y = int(rng.integers(n)); q2[i] = y
                if len(set(q2)) < n: continue
            else:
                r2[rng.integers(n)] *= math.exp(0.8 * rng.normal()); r2 = np.clip(r2, 0.02, 50)
                t2 = min(10, max(0.3, t * math.exp(0.4 * rng.normal())))
            new = val(x2, q2, r2, t2)
            if new >= cur: x, seq, r, t, cur = x2, q2, r2, t2, new
        med[kind].append(first)
        if cur > top[kind]:
            top[kind] = cur
            if cur > 0.99: print('c4', mode, g, kind, round(cur, 9), 'J', x.round(4).tolist(), 'seq', [int(a) for a in seq] if mode == 'word' else (r.round(3).tolist(), round(t, 3)), 'v', v, flush=True)
    print('END', mode, g, 'lo', lo, 'starts', cnt, {k: (round(top[k], 9), 'typical', round(float(np.median(med[k])), 4) if med[k] else None) for k in kinds}, flush=True)


# The examples quoted on the page, recomputed from the values as printed.
def show(name, n, ed, x, seq, v):
    s, flip = setup(n); J = mat(np.zeros((n, n)), ed, x); F, p = getF(J, seq, v, s, flip); c = (p * F) @ s
    infl = [float((0.5 * (F - F[flip[:, w]]) * s[:, w]).max()) for w in range(n)]
    print('CHECK', name, 'influence', np.round(infl, 9).tolist(), 'corr', np.round(c, 9).tolist(), 'A', round(aq(F, p, s, flip), 6), 'B', round(bq(F, p, s), 6), 'NG', round(ng2(F, p, s)[0], 6), 'fair start', round(float(F[-1] / (F @ s.sum(1) / len(F))), 6), flush=True)
W = [3, 1, 3, 0, 3, 1, 3, 1]
for eps in (0.0, 0.001, 0.01, 0.1, 0.3):
    show('star, weak leaf %g' % eps, 4, [(0, 3), (1, 3), (2, 3)], [3.7625, 3.9717, eps], W, 1)
show('five', 5, [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)], [4.0, 1.637, 0.0811, 0.0171, 0.4345, 2.1846], [3,4,3,4,2,3,2,3], 3)
show('tree6', 6, [(0,2),(0,4),(0,5),(1,3),(3,5)], [0.706, 1.565, 0.873, 0.031, 1.156], [4,2,0,4,5,0,3,4,1,0], 0)
show('tree5', 6, [(0,5),(1,3),(1,5),(4,5)], [1.575, 2.5, 0.881, 0.715], [4,0,5,0,5,1,5,0,5,1,0,5], 5)
n = 5; s, flip = setup(n); J = mat(np.zeros((n, n)), [(0,1),(1,2),(1,3),(1,4)], [0.172, 1.163, 2.5, 0.181])
F, p = getF(J, [3,1,0,4,4,1,4,2,0,0], 1, s, flip); print('CHECK ghs star4', ghs(F, p, s, np.array([0.,5,5,5,0])), flush=True)


import sys
def aplus(F, p, s):
    # start law mu(.|A plus): half the influence of w against <F s_w>_mu, all A, w outside A
    N = len(p); n = s.shape[1]; c = (p * F) @ s; best = 0; arg = None; I = np.arange(N)
    for A in range(N):
        q = p * ((I & A) == A)
        for w in range(n):
            if (A >> w) & 1 or c[w] < 1e-9: continue
            u = q * (s[:, w] > 0); d = q * (s[:, w] < 0); a = u.sum(); b = d.sum()
            if a < 1e-12 or b < 1e-12: continue
            r = 0.5 * ((u * F).sum() / a - (d * F).sum() / b) / c[w]
            if r > best: best = r; arg = (A, w)
    return best, arg

def climb6(g, mode, tmax, lo, hi):
    n, ed = GR[g]; s, flip = setup(n); t0 = time.time(); cnt = 0; top = 0; firsts = []
    while time.time() - t0 < tmax:
        cnt += 1; x = np.exp(rng.uniform(math.log(lo), math.log(hi), len(ed))); v = int(rng.integers(n))
        r = np.exp(rng.normal(size=n)); t = float(rng.uniform(0.5, 6))
        seq = list(rng.permutation(n)) + list(rng.integers(0, n, rng.integers(0, 3 * n))); rng.shuffle(seq)
        def val(x, seq, r, t):
            J = mat(np.zeros((n, n)), ed, x)
            F, p = getF(J, seq, v, s, flip) if mode == 'word' else semi(J, r, t, v, s, flip)
            return aplus(F, p, s)
        cur, arg = val(x, seq, r, t); firsts.append(cur)
        for it in range(250):
            if time.time() - t0 > tmax: break
            x2, q2, r2, t2 = x.copy(), list(seq), r.copy(), t; k = rng.integers(3)
            if k <= 1: i = rng.integers(len(ed)); x2[i] = min(hi, max(lo, x2[i] * math.exp(0.6 * rng.normal())))
            elif mode == 'word':
                q2[rng.integers(len(q2))] = int(rng.integers(n))
                if len(set(q2)) < n: continue
            else:
                r2[rng.integers(n)] *= math.exp(0.8 * rng.normal()); r2 = np.clip(r2, 0.02, 50)
                t2 = min(10, max(0.3, t * math.exp(0.4 * rng.normal())))
            new, a2 = val(x2, q2, r2, t2)
            if new >= cur: x, seq, r, t, cur, arg = x2, q2, r2, t2, new, a2
        if cur > top:
            top = cur
            if cur > 0.99: print('c6', mode, g, round(cur, 9), 'J', x.round(5).tolist(), 'seq', [int(a) for a in seq] if mode == 'word' else (r.round(4).tolist(), round(t, 4)), 'v', v, 'A,w', arg, flush=True)
    print('END6', mode, g, 'starts', cnt, 'best', round(top, 9), 'typical', round(float(np.median(firsts)), 4), flush=True)

for g in ('star3', 'star4', 'K4', 'K23', 'spider'):
    for mode in ('word', 'semi'): climb6(g, mode, float(sys.argv[1]) if len(sys.argv) > 1 else 150, 0.15, 2.0)
