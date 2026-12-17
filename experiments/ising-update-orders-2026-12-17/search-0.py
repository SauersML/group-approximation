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

def climb(n, L, which, tmax):
    s, flip = setup(n)
    best = (0, None)
    t0 = time.time()
    while time.time() - t0 < tmax:
        J = randJ(n); seq = list(rng.integers(0, n, rng.integers(1, L + 1))); v = int(rng.integers(n))
        cur = run_seq(J, seq, v, s, flip)[which]
        for it in range(1500):
            J2 = J.copy(); q2 = list(seq); v2 = v
            k = rng.integers(4)
            if k <= 1:
                i, j = rng.choice(n, 2, replace=False)
                x = J2[i, j] * math.exp(0.5 * rng.normal()) if J2[i, j] > 0 else 0.3 * rng.exponential()
                if rng.random() < 0.15: x = 0
                J2[i, j] = J2[j, i] = min(x, 4.0)
            elif k == 2:
                q2[rng.integers(len(q2))] = int(rng.integers(n))
            else:
                if rng.random() < 0.5 and len(q2) < L: q2.insert(rng.integers(len(q2) + 1), int(rng.integers(n)))
                elif len(q2) > 1: q2.pop(rng.integers(len(q2)))
            new = run_seq(J2, q2, v2, s, flip)[which]
            if new >= cur: J, seq, cur = J2, q2, new
        if cur > best[0]:
            best = (cur, (J.round(4).tolist(), [int(a) for a in seq], v))
            print('climb n', n, 'L', L, 'which', 'AB'[which], cur, best[1], flush=True)
    return best

def eigen(n, trials):
    s, flip = setup(n); N = len(s); mx = [0, 0]; arg = [None, None]
    for _ in range(trials):
        J = randJ(n); p, T = model(J, s)
        P = np.zeros((N, N)); I = np.arange(N)
        for v in range(n):
            up = 0.5 * (1 + T[:, v]); up_state = I | (1 << v); dn = I & ~(1 << v)
            np.add.at(P, (I, up_state), up / n); np.add.at(P, (I, dn), (1 - up) / n)
        r = np.sqrt(p); S = (r[:, None] * P) / r[None, :]; S = (S + S.T) / 2
        w, V = np.linalg.eigh(S)
        phi = V[:, -2] / r
        if 1 - w[-2] < 1e-9 or p.min() < 1e-13: continue
        if phi[-1] < 0: phi = -phi
        if (p * phi) @ s.sum(1) < 1e-9: continue
        a = ratios(phi, p, s, flip)
        for k in range(2):
            if a[k] > mx[k]: mx[k] = a[k]; arg[k] = J.round(3).tolist()
    print('gap eigenfunction n', n, 'max A,B', mx, arg, flush=True)

def mfpt(Pm, src, dst):
    M = Pm.copy(); K = len(M); T = np.ones(K); alive = [i for i in range(K) if i not in (src, dst)]
    np.fill_diagonal(M, 0.0)
    rest = list(range(K))
    for k in alive:
        rest.remove(k); r = np.array(rest)
        S = M[k, r].sum()
        T[r] += M[r, k] * T[k] / S
        M[np.ix_(r, r)] += np.outer(M[r, k], M[k, r]) / S
        for i in r: M[i, i] = 0.0
    return T[src] / M[src, dst]

def lbin(m, q0, q1):   # binomial pmf with log-weights: P(minus)=q1, P(plus)=q0
    return np.array([math.comb(m, k) * q1 ** k * q0 ** (m - k) for k in range(m + 1)])

def kmm(m, beta):
    # a,b = numbers of minus spins on the left and right side
    f = lambda c: 1 / (1 + math.exp(2 * beta * (m - 2 * c)))   # P(minus | c minus on the other side)
    g = lambda c: 1 / (1 + math.exp(-2 * beta * (m - 2 * c)))
    B = np.array([lbin(m, g(c), f(c)) for c in range(m + 1)])
    scan = mfpt(B @ B, 0, m) * 2 * m
    K = (m + 1) ** 2; ix = lambda a, b: a * (m + 1) + b
    P = np.zeros((K, K)); n = 2 * m
    for a in range(m + 1):
        for b in range(m + 1):
            if a < m: P[ix(a, b), ix(a + 1, b)] = (m - a) / n * f(b)
            if a > 0: P[ix(a, b), ix(a - 1, b)] = a / n * g(b)
            if b < m: P[ix(a, b), ix(a, b + 1)] = (m - b) / n * f(a)
            if b > 0: P[ix(a, b), ix(a, b - 1)] = b / n * g(a)
    rnd = mfpt(P, ix(0, 0), ix(m, m))
    return scan / rnd

for m in list(range(1, 24)):
    for beta in (0.3, 1.0, 2.0) if m <= 16 else (0.3, 1.0):
        if beta * m * m > 650: continue
        r = kmm(m, beta); print('K_mm m', m, 'beta', beta, 'n*scan/random', r, 'over n', r / (2 * m), flush=True)
for n in (3, 4, 5, 6): eigen(n, 1500 if n < 6 else 400)
for n, L in ((3, 6), (4, 8), (5, 10), (6, 12)):
    for which in (0, 1): climb(n, L, which, 150)
