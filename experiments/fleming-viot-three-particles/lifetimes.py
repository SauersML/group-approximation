"""Three Fleming-Viot particles in a wedge: explicit weights from the lifetimes of ONE particle, on fine grids.

Let W(x,z) with W(x,z) + W(z,x) = 1 and values in [0,1] be any weights for two survivors x and z of a death.  Just before the death let
  Q = W(x,z) log r_x + W(z,x) log r_z.
Each survivor is copied with chance 1/2.  gain(x,z) = (mean of Q just before the next death) - (Q now).
If gain >= 0 for all pairs in the infinite wedge, Q is a submartingale along the deaths, and three particles do not tend to the tip together.
Weights tried here, with independent lifetimes T_x, T_z of one particle each:
  half: W = 1/2;   step: W = P(T_x > T_z);   c: W = E[ s^c / (1 + s^c) ] with s = T_x / T_z.
gain is linear in W.  So for the mixtures of all these weights a linear program finds the largest number s with
  gain / q >= s * max(cos theta_x, cos theta_z)     for all pairs inside.
s > 0 on all grids, and not going to 0 when the grid gets finer, is what one hopes for.  Also printed: the interval of beta for which
(1 - beta) half + beta step has gain >= 0 for all pairs inside.
Same coordinates as wedge2d.py: U = log(r) / q, |theta|, clock exp(2 q U), a random walk on m x L places, reflected at both ends of U; "inside" = away from these ends.
The integrals over time are sums over equal steps of log t.  Control: the same sums for Q = 1 must give 1.  Floating point.  Tests on grids, not proofs.
Run: python3 lifetimes.py           (all cases)
"""
import time
import numpy as np
from scipy.optimize import linprog
from scipy.special import expit

STEP = 0.2                      # step of log t
POWERS = (1.0, 2.0, 4.0)


def chain(q, m, L, length):
    d, e, k = np.pi / (2 * m), length / L, m * L
    U = (np.arange(L) + 0.5) * e - length / 2
    v = np.exp(-2 * q * U)
    R, kill = np.zeros((k, k)), np.zeros(k)
    l = np.arange(L)
    for i in range(m):
        a = i * L + l
        if i:
            R[a, a - L] = v * 0.5 / d ** 2 * (2 if i == m - 1 else 1)
        else:
            kill[a] = v * 0.5 / d ** 2 * (2 if m == 1 else 1)
        if i < m - 1:
            R[a, a + L] = v * 0.5 / d ** 2
        R[a[1:], a[1:] - 1] = v[1:] * 0.5 / e ** 2
        R[a[:-1], a[:-1] + 1] = v[:-1] * 0.5 / e ** 2
    h = np.repeat(np.where(np.arange(m) == m - 1, 1.0, 2.0), L) * np.tile(1 / v, m)          # reversible for these weights
    s = np.sqrt(h)
    lam, O = np.linalg.eigh(np.diag(R.sum(1) + kill) - s[:, None] * R / s[None, :])
    return lam, O / s[:, None], O * s[:, None], np.tile(U, m), np.sin(np.repeat(np.arange(1, m + 1), L) * d), kill.max()


def run(degrees, m, L, length, cut):
    t0 = time.time()
    q = degrees / 180
    lam, phi, dual, U, cos, kill = chain(q, m, L, length)
    k = m * L
    c = dual.sum(0)
    lo, hi = np.log(1e-6 / kill), np.log(40 / lam[0])
    n = int(np.ceil((hi - lo) / STEP))
    t = np.exp(lo + STEP * np.arange(n + 1))
    f = phi @ ((c * lam)[:, None] * np.exp(-np.outer(lam, t)))                                  # density of the lifetime at the times t
    mass = np.maximum(f, 0) * t * STEP
    names, W = ['half'], [np.full((k, k), 0.5)]
    for p in POWERS:
        i = np.arange(n + 1)
        X = mass @ expit(p * STEP * (i[:, None] - i[None, :])) @ mass.T
        names.append('c=%g' % p)
        W.append(0.5 + (X - X.T) / 2)
    X = (phi * c) @ (1 / (lam[:, None] + lam[None, :])) @ (phi * (c * lam)).T
    names.append('step')
    W.append(0.5 + (X - X.T) / 2)
    r = q * U
    ins = np.flatnonzero(abs(U) < length / 2 - cut)
    Q = [w * r[:, None] + w.T * r[None, :] for w in W]
    C = [dual.T @ x @ dual for x in Q]
    low = phi[ins]
    G = [np.zeros((len(ins), len(ins))) for _ in Q]
    one = np.zeros((len(ins), len(ins)))
    for i in range(n + 1):
        fi = f[ins, i] * t[i] * STEP
        if abs(fi).max() < 1e-13:
            continue
        P = low * np.exp(-lam * t[i])
        S = P @ c
        two = fi[:, None] + fi[None, :]
        one += two * np.outer(S, S) + (np.outer(S ** 2, fi) + np.outer(fi, S ** 2)) / 2
        for g, x in zip(G, C):
            B = P @ x @ P.T
            b = B.diagonal()
            g += two * B + (np.outer(b, fi) + np.outer(fi, b)) / 2
    G = [(g - x[np.ix_(ins, ins)]) / q for g, x in zip(G, Q)]
    size = np.maximum(cos[ins][:, None], cos[ins][None, :])
    place = lambda a: '(%d,%.2f)' % (ins[a] // L + 1, U[ins[a]])
    print(f'opening {degrees} degrees, m={m} L={L} length {length}, {n + 1} times: control {abs(one - 1).max():.1e}, |lifetimes - 1| {abs(mass.sum(1) - 1).max():.1e}', flush=True)
    for name, g in zip(names, G):
        x = g / size
        p = np.unravel_index(x.argmin(), x.shape)
        print(f'   {name}: smallest gain / (q size) {x.min():.4f} at {place(p[0])} {place(p[1])}, wrong signs {(x < -1e-6).sum()} of {x.size}')
    a, b = G[0] / size, G[-1] / size
    slope = b - a
    up, down = slope > 1e-12, slope < -1e-12
    low_b = np.where(up, -a / np.where(up, slope, 1), -np.inf)
    high_b = np.where(down, -a / np.where(down, slope, 1), np.inf)
    i, j = np.unravel_index(low_b.argmax(), a.shape), np.unravel_index(high_b.argmin(), a.shape)
    print(f'   beta from {low_b.max():.4f} (pair {place(i[0])} {place(i[1])}) to {high_b.min():.4f} (pair {place(j[0])} {place(j[1])})')
    tri = np.triu_indices(len(ins))
    A = np.column_stack([-(g / size)[tri] for g in G] + [np.ones(len(tri[0]))])
    res = linprog([0] * len(G) + [-1], A_ub=A, b_ub=np.zeros(len(A)), A_eq=[[1] * len(G) + [0]], b_eq=[1], bounds=[(0, None)] * len(G) + [(None, None)])
    if res.status == 0:
        x = -A[:, :-1] @ res.x[:-1]
        p = int(x.argmin())
        print(f'   best mixture: s = {res.x[-1]:.4f} with ' + ', '.join(f'{name} {a:.3f}' for name, a in zip(names, res.x)) + f', tight at {place(tri[0][p])} {place(tri[1][p])}')
    else:
        print('   linear program:', res.message)
    print(f'   ({time.time() - t0:.0f} s)', flush=True)


OPENINGS = (20, 30, 36, 45, 60, 75, 90, 108, 120, 135, 180, 270, 360)
for m, per in ((6, 40), (10, 60), (15, 80)):
    for degrees in OPENINGS:
        length = 12.0 if degrees <= 90 else 8.0
        run(degrees, m, round(per * length / 12), length, length / 4)
for degrees in (30, 45, 60, 90, 135):
    length = 12.0 if degrees <= 90 else 8.0
    run(degrees, 20, round(110 * length / 12), length, length / 4)
