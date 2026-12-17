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

def climb2(n, L, kind, tmax, jmax):
    s, flip = setup(n); best = 0; t0 = time.time(); cnt = 0
    def val(J, seq, v, g):
        F, p = getF(J, seq, v, s, flip)
        if kind == 'plus': return plusratio(F, p, s, flip)
        if kind == 'ghs': return ghs(F, p, s, g)
        return ratios(F, p, s, flip)[1]
    while time.time() - t0 < tmax:
        cnt += 1
        J = np.minimum(randJ(n), jmax); seq = list(rng.integers(0, n, rng.integers(1, L + 1))); v = int(rng.integers(n))
        g = rng.exponential(size=n) * (rng.random(n) < 0.7)
        cur = val(J, seq, v, g)
        for it in range(500 if kind == 'plus' else 1500):
            if time.time() - t0 > tmax: break
            J2 = J.copy(); q2 = list(seq); g2 = g.copy(); k = rng.integers(5)
            if k <= 1:
                i, j = rng.choice(n, 2, replace=False)
                x = J2[i, j] * math.exp(0.5 * rng.normal()) if J2[i, j] > 0 else 0.3 * rng.exponential()
                if rng.random() < 0.15: x = 0
                J2[i, j] = J2[j, i] = min(x, jmax)
            elif k == 2: q2[rng.integers(len(q2))] = int(rng.integers(n))
            elif k == 3 and kind == 'ghs':
                i = rng.integers(n); g2[i] = min(5, g2[i] * math.exp(0.7 * rng.normal())) if g2[i] > 0 and rng.random() < .8 else rng.exponential() * (rng.random() < .5)
            else:
                if rng.random() < 0.5 and len(q2) < L: q2.insert(rng.integers(len(q2) + 1), int(rng.integers(n)))
                elif len(q2) > 1: q2.pop(rng.integers(len(q2)))
            new = val(J2, q2, v, g2)
            if new >= cur: J, seq, cur, g = J2, q2, new, g2
        if cur > best + 1e-6:
            best = cur
            print('climb2', kind, 'n', n, 'L', L, 'starts', cnt, 'value', round(cur, 7), 'J', J.round(3).tolist(), 'seq', [int(a) for a in seq], 'v', v, 'g', g.round(3).tolist() if kind == 'ghs' else '', flush=True)
    print('end', kind, n, L, 'starts', cnt, 'best', best, flush=True)

# the example in which one single flip counts for more than in equilibrium
def show(J, seq, v):
    J = np.array(J); n = len(J); s, flip = setup(n); F, p = getF(J, seq, v, s, flip)
    c = (p * F) @ s
    print('example', J.tolist(), seq, v, 'corr', c, 'F', dict((''.join('+' if a > 0 else '-' for a in s[x]), round(float(F[x]), 6)) for x in range(len(F))), flush=True)
show([[0, 0, 3.7625], [0, 0, 3.9717], [3.7625, 3.9717, 0]], [2, 1, 2, 0, 2, 1, 2, 1], 1)

def ct(n, trials):
    s, flip = setup(n); N = len(s); mA = mB = mP = 0
    for _ in range(trials):
        J = randJ(n); p, T = model(J, s)
        if p.min() < 1e-13: continue
        P = np.zeros((N, N)); I = np.arange(N)
        for v in range(n):
            up = 0.5 * (1 + T[:, v]); np.add.at(P, (I, I | (1 << v)), up / n); np.add.at(P, (I, I & ~(1 << v)), (1 - up) / n)
        r = np.sqrt(p); S = (r[:, None] * P) / r[None, :]; S = (S + S.T) / 2
        w, V = np.linalg.eigh(S)
        for tm in (0.3, 1, 3, 10, 30):
            Pt = (V * np.exp(-n * tm * (1 - w))) @ V.T; Pt = Pt * r[None, :] / r[:, None]
            for v in range(n):
                F = Pt @ s[:, v]
                if abs(F[-1]) < 1e-7: continue
                a, b = ratios(F, p, s, flip)
                if a > mA: mA = a; aj = (J.round(3).tolist(), tm, v)
                mB = max(mB, b)
                if n <= 4: mP = max(mP, plusratio(F, p, s, flip))
    print('continuous time n', n, 'max A', mA, aj, 'max B', mB, 'max plus', mP, flush=True)

for n in (3, 4, 5): ct(n, 600)
for kind in ('plus', 'ghs', 'B'):
    for n, L in ((3, 6), (4, 8), (5, 10)):
        climb2(n, L, kind, 130, 2.5)
climb2(7, 16, 'B', 200, 2.5)
