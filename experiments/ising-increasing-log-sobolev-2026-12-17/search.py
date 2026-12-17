"""Do increasing functions satisfy a log-Sobolev inequality with the spectral gap as constant,
for the Ising model without field?   Ent(g^2) <= (2/lam) E(g,g)  for increasing g >= 0 ?

Heat-bath dynamics, every vertex updated at rate 1.  mu ~ exp(sum J_e s_i s_j), J_e >= 0.
lam = spectral gap, E(g,g) = <g, sum_v (1-P_v) g>.

Three quantities, each >= 1 if the inequality holds:
 sets : 2 l1(U) / (lam log 1/mu(U)),  U up-set with mu(U) <= 1/2, l1(U) = smallest eigenvalue with
        killing outside U.  All up-sets, n <= 5.
 traj : E(f,log f) / (2 lam Ent f),  f = density at time t from all plus.
 even : (smallest nonzero eigenvalue on even functions) / (2 lam)
 four : 3 (E phi^2)^2 / E phi^4,  phi = eigenfunction of lam
 conv : 1 + smallest relative fall of the rate -d/dt log Ent(f_t) between neighbouring times
        (>= 1 if Ent is log-convex from all plus)
 func : 2 E(g,g) / (lam Ent g^2), minimised over increasing g >= 0 (SLSQP, n <= 4).
Control: the same with a field (the inequality must then fail on a path).
Usage: search.py MODE SEED MINUTES    (MODE "all": control, large, sets, traj, conv, even, four; numpy only)
"""
import sys, time, itertools, functools
import numpy as np

def spins(n):
    x = np.arange(2**n)
    return np.array([2*((x >> i) & 1) - 1 for i in range(n)])          # n x 2^n

def model(n, J, h=None):
    s = spins(n); H = np.zeros(2**n)
    for (i, j), b in J.items(): H += b*s[i]*s[j]
    if h is not None: H += np.asarray(h) @ s
    w = np.exp(H - H.max()); mu = w/w.sum()
    N = 2**n; A = np.zeros((N, N)); x = np.arange(N)                    # A = symmetrised sum_v (1-P_v)
    for v in range(n):
        y = x ^ (1 << v); p = mu[y]/(mu[x] + mu[y])                     # rate x -> y
        A[x, x] += p; A[x, y] -= np.sqrt(p*p[y])
    return mu, A

def upsets(n):
    if n == 0: return [0, 1]
    L = upsets(n-1); k = 2**(n-1)
    return [a | (b << k) for a in L for b in L if a & ~b == 0]

@functools.lru_cache(None)
def masks(n):
    N = 2**n
    return np.array([[(u >> x) & 1 for x in range(N)] for u in upsets(n)], bool)

def gap(A): return np.linalg.eigvalsh(A)[1]

def sets(mu, A, M):
    m = M @ mu; ok = (m <= .5 + 1e-12) & (m > 0); M = M[ok]; m = m[ok]
    B = A[None]*(M[:, :, None] & M[:, None, :]); N = len(mu); d = np.arange(N)
    B[:, d, d] += 1e3*(~M)
    l1 = np.linalg.eigvalsh(B)[:, 0]; lam = gap(A)
    r = 2*l1/(lam*np.log(1/m)); i = r.argmin()
    return r[i], M[i], m[i], lam

def traj(mu, A, T=40):
    e, Q = np.linalg.eigh(A); lam = e[1]; q = np.sqrt(mu); N = len(mu)
    c = Q[N-1]/q[N-1]; best = (9., 0.); rates = []
    for t in np.geomspace(.02, 6, T)/lam*1.0:
        f = (Q @ (c*np.exp(-e*t)))/q
        if f.min() <= 0: continue
        ent = mu @ (f*np.log(f)) - (mu @ f)*np.log(mu @ f)
        if ent < 1e-7: break
        g = q*np.log(f); z = q*f
        r = z @ (A @ g)/(2*lam*ent)
        rates.append(r)
        if r < best[0]: best = (r, t*lam)
    r = np.array(rates); cv = 1 + (r[:-1]/r[1:] - 1).min() if len(r) > 1 else 9.
    return best + (cv,)

def even(mu, A):
    N = len(mu); x = np.arange(N//2); y = N - 1 - x                     # y = x with all spins turned
    lam = np.linalg.eigvalsh(A[np.ix_(x, x)] - A[np.ix_(x, y)])[0]
    return np.linalg.eigvalsh(A[np.ix_(x, x)] + A[np.ix_(x, y)])[1]/(2*lam)

def four(mu, A):
    e, Q = np.linalg.eigh(A); phi = Q[:, 1]/np.sqrt(mu)
    if e[2] - e[1] < 1e-6*e[1]: return 9.
    return 3*(mu @ phi**2)**2/(mu @ phi**4)

def complete(n, b):
    """number of plus spins on the complete graph, coupling b per edge: (mu, A) of the projected chain"""
    from math import lgamma
    j = np.arange(n + 1); M = 2*j - n
    H = np.array([lgamma(n+1) - lgamma(k+1) - lgamma(n-k+1) for k in j]) + b*M**2/2
    mu = np.exp(H - H.max()); mu /= mu.sum()
    up = (n - j)*(1 + np.tanh(b*(M + 1)))/2; dn = j*(1 - np.tanh(b*(M - 1)))/2
    A = np.diag(up + dn); k = j[:-1]; o = -np.sqrt(up[k]*dn[k+1])
    A[k, k+1] = o; A[k+1, k] = o
    return mu, A

def func(mu, A, n, rng, tries=6):
    from scipy.optimize import minimize
    lam = gap(A); q = np.sqrt(mu); N = len(mu)
    D = A*q[:, None]*q[None]                                            # E(g,g) = g D g
    C = [(x, x | (1 << v)) for x in range(N) for v in range(n) if not x >> v & 1]
    G = np.zeros((len(C) + 1, N))
    for k, (a, b) in enumerate(C): G[k, b] = 1; G[k, a] = -1
    G[-1, 0] = 1
    def F(g):
        E = mu @ (g*g); l = np.log(np.maximum(g*g, 1e-300)/E); ent = mu @ (g*g*l)
        if ent < 1e-9: return 1., np.zeros(N)
        d = g @ D @ g; r = 2*d/(lam*ent)
        return r, 4*(D @ g)/(lam*ent) - r/ent*(2*mu*g*l)
    best = (9., None); s = spins(n)
    for k in range(tries):
        a = rng.exponential(1, n); g = np.exp(rng.uniform(.05, 1.5)*(a @ s))
        g = np.maximum(g, 1e-3); g /= np.sqrt(mu @ g**2)
        o = minimize(F, g, jac=True, method='SLSQP', options=dict(maxiter=300, ftol=1e-12),
                     constraints=[dict(type='ineq', fun=lambda g: G @ g, jac=lambda g: G),
                                  dict(type='eq', fun=lambda g: mu @ (g*g) - 1, jac=lambda g: 2*mu*g)])
        g = o.x
        if (G @ g).min() < -1e-7: continue
        E = mu @ (g*g); ent = mu @ (g*g*np.log(np.maximum(g*g, 1e-300)/E))
        if ent > 1e-6 and 2*(g @ D @ g)/(lam*ent) < best[0]: best = (2*(g @ D @ g)/(lam*ent), g)
    return best

def rand(n, rng):
    E = list(itertools.combinations(range(n), 2)); p = rng.choice([.4, .7, 1.])
    hi = rng.choice([.4, 1., 1.6])
    return {e: float(rng.uniform(.02, hi)) for e in E if rng.random() < p}

def show(J): return ' '.join('%d%d:%.6f' % (i, j, b) for (i, j), b in sorted(J.items()))

def climb(val, J, rng, end, steps):
    v = val(J)
    for k in range(steps):
        if time.time() > end: break
        K = {e: min(2.2, max(0., b*np.exp(rng.normal(0, .3)) if rng.random() < .6 else b)) for e, b in J.items()}
        w = val(K)
        if w < v: v, J = w, K
    return v, J

def main():
    mode, seed, end = sys.argv[1], int(sys.argv[2]), time.time() + 60*float(sys.argv[3])
    rng = np.random.default_rng(seed); out = lambda *a: print(*a, flush=True)
    if mode == 'control':
        M = masks(4)
        for h in (0, .1, .3, .6):
            J = {(0, 1): 1., (1, 2): 1., (2, 3): 1.}; mu, A = model(4, J, [-h]*4)
            out('path 4, field -%.1f: sets %.5f traj %.5f' % (h, sets(mu, A, M)[0], traj(mu, A)[0]))
        for n in (1, 2, 3, 4):
            mu, A = model(n, {}); out('no edges, n', n, 'even %.6f' % even(mu, A) if n > 1 else '', 'sets %.6f' % sets(mu, A, masks(n))[0], 'traj %.6f' % traj(mu, A)[0])
        return
    if mode == 'large':
        for n in (10, 20, 40):
            M = np.array([np.arange(n + 1) >= c for c in range(n//2, n + 1)])
            for c in (.3, .7, .9, 1., 1.1, 1.4):
                mu, A = complete(n, c/n); r = sets(mu, A, M); t = traj(mu, A)
                out('complete n %d beta*n %.1f gap %.6f sets %.5f (from %d plus) traj %.5f conv %.7f'
                    % (n, c, r[3], r[0], n + 1 - r[1].sum(), t[0], t[2]))
        return
    if mode == 'all':
        share = float(sys.argv[3])/5
        for m in ('control', 'large', 'sets', 'traj', 'conv', 'even', 'four'):
            sys.argv = [sys.argv[0], m, str(seed), str(share)]
            try: main()
            except Exception as e: out(m, 'stopped:', repr(e))
        return
    low = 9.; cnt = 0
    while time.time() < end:
        if mode == 'sets':
            n = int(rng.choice([3, 4, 4, 5])); M = masks(n); st = 25 if n == 5 else 300
            val = lambda J: sets(*model(n, J), M)[0]
        elif mode == 'traj':
            n = int(rng.choice([4, 5, 6, 7])); st = 120
            val = lambda J: traj(*model(n, J))[0]
        elif mode == 'conv':
            n = int(rng.choice([3, 4, 5, 6])); st = 120
            val = lambda J: traj(*model(n, J))[2]
        elif mode in ('even', 'four'):
            n = int(rng.choice([3, 4, 5, 6, 7])); st = 200; fn = even if mode == 'even' else four
            val = lambda J: fn(*model(n, J))
        else:
            n = int(rng.choice([2, 3, 3, 4])); st = 15
            val = lambda J: func(*model(n, J), n, np.random.default_rng(1), 4)[0]
        J = rand(n, rng)
        if not J: continue
        v, J = climb(val, J, rng, end, st); cnt += 1
        if v < low - 1e-6:
            low = v; mu, A = model(n, J); extra = ''
            if mode == 'sets':
                r, U, m, lam = sets(mu, A, M)
                mn = [x for x in np.flatnonzero(U) if not any(x >> i & 1 and U[x ^ (1 << i)] for i in range(n))]
                extra = 'mu(U) %.6f gap %.6f minimal elements %s' % (m, lam, [format(x, '0%db' % n)[::-1] for x in mn])
            elif mode == 'traj': extra = 'gap*t %.4f gap %.6f' % (traj(mu, A)[1], gap(A))
            elif mode != 'func': extra = 'gap %.6f' % gap(A)
            else: extra = 'g ' + ' '.join('%.5f' % x for x in func(mu, A, n, np.random.default_rng(1), 4)[1])
            out(mode, 'n', n, 'lowest %.7f' % v, show(J), extra)
    out('starts', cnt, 'lowest', '%.7f' % low)
main()
