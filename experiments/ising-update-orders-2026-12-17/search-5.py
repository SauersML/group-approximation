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


import sys
def aplus(F, p, s):
    # start law mu(.|A plus): half the influence of w against <F s_w>_mu, all A, w outside A
    N = len(p); n = s.shape[1]; c = (p * F) @ s; best = 0; arg = None; I = np.arange(N)
    for A in range(1, N):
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


import mpmath as mp
mp.mp.dps = 60
def hp_all(g, x, r, t, v):
    # 60 digits; t = None: slowest odd function
    n, ed = GR[g]; N = 1 << n; S = [[1 if (a >> i) & 1 else -1 for i in range(n)] for a in range(N)]
    J = [[mp.mpf(0)] * n for _ in range(n)]
    for (a, b), y in zip(ed, x): J[a][b] = J[b][a] = mp.mpf(str(y))
    R = [mp.mpf(str(y)) for y in r]
    p = [mp.exp(sum(mp.mpf(str(y)) * S[a][i] * S[a][j] for (i, j), y in zip(ed, x))) for a in range(N)]
    Z = sum(p); p = [y / Z for y in p]
    fl = [[R[u] / (1 + mp.exp(2 * S[a][u] * sum(J[u][z] * S[a][z] for z in range(n)))) for u in range(n)] for a in range(N)]
    if t is not None:
        L = sum(R); T = L * mp.mpf(str(t)); w = mp.exp(-T); f = [mp.mpf(S[a][v]) for a in range(N)]; F = [w * y for y in f]; m = 0; tot = w
        while 1 - tot > mp.mpf(10) ** -50 and m < 6000:
            f = [f[a] + sum(fl[a][u] * (f[a ^ (1 << u)] - f[a]) for u in range(n)) / L for a in range(N)]
            m += 1; w = w * T / m; tot += w; F = [F[a] + w * f[a] for a in range(N)]
    else:
        H = [a for a in range(N) if S[a][n - 1] > 0]; ix = {a: q for q, a in enumerate(H)}; q = [mp.sqrt(p[a]) for a in H]
        M = mp.zeros(len(H))
        for a in H:
            M[ix[a], ix[a]] -= sum(fl[a])
            for u in range(n):
                b = a ^ (1 << u); sg = 1
                if b not in ix: b = N - 1 - b; sg = -1
                M[ix[a], ix[b]] += sg * fl[a][u] * mp.sqrt(p[a] / p[b])
        M = (M + M.T) / 2; E, Q = mp.eigsy(M); top = len(H) - 1; F = [mp.mpf(0)] * N
        for a in H: F[a] = Q[ix[a], top] / q[ix[a]]; F[N - 1 - a] = -F[a]
        sg = 1 if F[N - 1] > 0 else -1; F = [sg * y for y in F]
    c = [sum(p[a] * F[a] * S[a][w] for a in range(N)) for w in range(n)]
    infl = [max(S[a][w] * (F[a] - F[a ^ (1 << w)]) / 2 for a in range(N)) for w in range(n)]
    A = max(infl[w] / c[w] for w in range(n))
    print('HP', g, 't', t, 'A', mp.nstr(A, 12), 'B', mp.nstr(F[N - 1] / sum(c), 12), 'F(+)', mp.nstr(F[N - 1], 5), 'smallest corr', mp.nstr(min(c), 5), flush=True)

for a in [('star3', [0.15, 0.15, 0.2578], [30.771, 40.662, 11.949, 18.787], 9.435, 3),
 ('star3', [2.0, 0.15, 1.4376], [50.0, 4.644, 0.02, 0.034], 1.092, 2),
 ('star4', [1.4304, 2.0, 0.15, 0.1888], [50.0, 0.02, 6.181, 0.02, 0.02], 1.373, 3),
 ('star5', [0.15, 0.1686, 0.2288, 0.15, 0.15], [13.973, 7.47, 10.392, 50.0, 18.305, 6.272], 10, 4),
 ('K4', [0.15, 0.15, 0.1859, 0.1878, 0.15, 0.15], [6.105, 50.0, 50.0, 50.0], 10, 1),
 ('K4', [0.15, 0.15, 0.3374, 0.15, 0.1931, 0.15], [50.0, 10.859, 23.42, 40.821], 10, 2),
 ('K5', [2.0, 0.6086, 2.0, 1.4353, 2.0, 1.6409, 1.2661, 2.0, 0.7116, 1.169], [50.0, 0.024, 50.0, 27.533, 13.547], None, 3),
 ('K5', [2.0, 1.4415, 2.0, 1.3597, 2.0, 0.3266, 0.4328, 2.0, 2.0, 2.0], [17.161, 0.02, 50.0, 50.0, 13.952], None, 4),
 ('dstar', [0.9789, 0.15, 2.0, 2.0, 2.0], [5.502, 0.337, 0.02, 3.164, 0.951, 0.235], 3.874, 3),
 ('dstar', [0.9117, 2.0, 2.0, 0.15, 2.0], [0.098, 50.0, 0.588, 1.946, 0.02, 11.465], 0.817, 1)]: hp_all(*a)

def safeA(F, p, s, flip):
    c = (p * F) @ s
    if F[-1] < 1e-5 or c.min() < 1e-6: return 0
    return max((0.5 * (F - F[flip[:, w]]) * s[:, w]).max() / c[w] for w in range(s.shape[1]))

def climbA(g, tmax, lo, hi):
    n, ed = GR[g]; s, flip = setup(n); t0 = time.time(); cnt = 0; top = 0; firsts = []
    while time.time() - t0 < tmax:
        cnt += 1; x = np.exp(rng.uniform(math.log(lo), math.log(hi), len(ed))); v = int(rng.integers(n)); r = np.exp(rng.normal(size=n)); t = float(rng.uniform(0.3, 6))
        val = lambda x, r, t: safeA(semi(mat(np.zeros((n, n)), ed, x), r, t, v, s, flip)[0], model(mat(np.zeros((n, n)), ed, x), s)[0], s, flip)
        cur = val(x, r, t); firsts.append(cur)
        for it in range(300):
            if time.time() - t0 > tmax: break
            x2, r2, t2 = x.copy(), r.copy(), t; k = rng.integers(2)
            if k == 0: i = rng.integers(len(ed)); x2[i] = min(hi, max(lo, x2[i] * math.exp(0.6 * rng.normal())))
            else: r2[rng.integers(n)] *= math.exp(0.8 * rng.normal()); r2 = np.clip(r2, 0.02, 50); t2 = min(10, max(0.3, t * math.exp(0.4 * rng.normal())))
            new = val(x2, r2, t2)
            if new >= cur: x, r, t, cur = x2, r2, t2, new
        if cur > top:
            top = cur
            if cur > 1 - 1e-4: print('cA', g, round(cur, 9), 'J', x.round(5).tolist(), 'r', r.round(5).tolist(), 't', round(t, 5), 'v', v, flush=True)
    print('ENDA', g, 'starts', cnt, 'best', round(top, 9), 'typical', round(float(np.median(firsts)), 4), flush=True)


for g in ('star3', 'star4', 'dstar', 'spider', 'K23'): climbA(g, 150, 0.15, 2.0)
for g in ('star3', 'star4', 'K4', 'K23', 'dstar', 'spider'):
    for mode in ('word', 'semi'): climb6(g, mode, 130, 0.15, 2.0)
