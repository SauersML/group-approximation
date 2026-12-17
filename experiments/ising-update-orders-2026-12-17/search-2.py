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

def partitions(n):
    def rec(i, cur, m):
        if i == n: yield tuple(cur); return
        for c in range(m + 1):
            yield from rec(i + 1, cur + [c], max(m, c + 1))
    return list(rec(0, [], 0))

def qratio(F, s, parts):
    n = s.shape[1]; best = 0; arg = None
    for part in parts:
        m = max(part) + 1; E = np.array([[1 if (x >> i) & 1 else -1 for i in range(m)] for x in range(1 << m)])
        idx = sum(((E[:, part[i]] > 0).astype(int) << i) for i in range(n))
        f = F[idx]; r = f @ E.sum(1) / len(f)
        if r > 1e-11 and f[-1] / r > best: best = f[-1] / r; arg = part
    return best, arg

def climb3(n, L, kind, tmax, jmax):
    s, flip = setup(n); best = 0; t0 = time.time(); cnt = 0; parts = partitions(n)
    def val(J, seq, v):
        F, p = getF(J, seq, v, s, flip)
        if kind == 'NG': return ngratio(F, p, s)
        if kind == 'Q': return qratio(F, s, parts)[0]
        if kind == 'U': return qratio(F, s, [tuple(range(n))])[0]
    while time.time() - t0 < tmax:
        cnt += 1
        J = np.minimum(randJ(n), jmax); seq = list(rng.integers(0, n, rng.integers(1, L + 1))); v = int(rng.integers(n))
        cur = val(J, seq, v)
        for it in range(1000):
            if time.time() - t0 > tmax: break
            J2 = J.copy(); q2 = list(seq); k = rng.integers(4)
            if k <= 1:
                i, j = rng.choice(n, 2, replace=False)
                x = J2[i, j] * math.exp(0.5 * rng.normal()) if J2[i, j] > 0 else 0.3 * rng.exponential()
                if rng.random() < 0.15: x = 0
                J2[i, j] = J2[j, i] = min(x, jmax)
            elif k == 2: q2[rng.integers(len(q2))] = int(rng.integers(n))
            else:
                if rng.random() < 0.5 and len(q2) < L: q2.insert(rng.integers(len(q2) + 1), int(rng.integers(n)))
                elif len(q2) > 1: q2.pop(rng.integers(len(q2)))
            new = val(J2, q2, v)
            if new >= cur: J, seq, cur = J2, q2, new
        if cur > best + 1e-6:
            best = cur; F, p = getF(J, seq, v, s, flip)
            print('climb3', kind, 'n', n, 'L', L, 'starts', cnt, 'value', round(cur, 7), 'J', J.round(3).tolist(), 'seq', [int(a) for a in seq], 'v', v, qratio(F, s, parts)[1] if kind == 'Q' else '', flush=True)
    print('end', kind, n, L, 'starts', cnt, 'best', best, flush=True)

for kind in ('NG', 'Q', 'U'):
    for n, L in ((3, 6), (4, 8), (5, 10)):
        climb3(n, L, kind, 130, 2.5)
for kind in ('NG', 'U'): climb3(6, 12, kind, 150, 2.5)
