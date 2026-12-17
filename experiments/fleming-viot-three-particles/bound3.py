"""Three Fleming-Viot particles on an interval: how much room is there in an explicit inequality that would prove Sbar > 0?   (Sbar: see speed.py)

T_x = lifetime of one Brownian motion from x, S_x, f_x, F_x = 1 - S_x its survival function, density and distribution function.
V(z,y) = 2 (chance of z) - 1 when a third particle has just died; V = K V + v0, K u = int (f_y + f_z) P_t x P_t u dt, v0 = int (f_y - f_z) S_y S_z dt.
S (sum over l of d w_l / d b_l) is an affine function S[V] of V.  For any V~ with residual rho = v0 + K V~ - V~:  |V - V~| <= 3 sup |rho|  and
  S >= S[V~] - 9 c0 sup |V - V~|,   c0 = 2 phi(1) = 0.4839 (phi the normal density).
Under the stationary law the distances to the nearer wall dominate independent uniform numbers.  So Sbar > 0 follows from
  8 int over [0,1/2]^3 of (largest increasing function below S[V~])  >  27 c0 sup |rho|.
Here V~ = (1+a) V0, V0 = P(T_z > T_y) - P(T_z < T_y), a from 0 to 0.3; for a = 0 the residual is rho_0 = int (f_y S_z F_z - f_z S_y F_y) dt.
Printed: sup |rho_0| from the exact series (interval and half-line); on chains both sides of the inequality, the same with the true sup |V - V~|, and the true Sbar.
One particle on the chain: distance to the nearer wall, m equal steps, killed at the wall, reflected in the middle.
Floating point.  A first look at the margins, not a proof.
Run: python3 bound3.py
"""
import itertools
import time
import numpy as np
from scipy.special import erfc

C0 = 2 * np.exp(-0.5) / np.sqrt(2 * np.pi)


def lifetimes(x, t):
    """Survival function and density on (0,1), rows x, columns t."""
    x, t = x[:, None], t[None, :]
    S1, f1 = np.ones(np.broadcast(x, t).shape), np.zeros(np.broadcast(x, t).shape)
    for n in range(7):
        for a in (n + x, n + 1 - x):
            S1 -= (-1) ** n * erfc(a / np.sqrt(2 * t))
            f1 += (-1) ** n * a / np.sqrt(2 * np.pi * t ** 3) * np.exp(-a * a / (2 * t))
    S2, f2 = np.zeros_like(S1), np.zeros_like(S1)
    for k in range(1, 40, 2):
        e = np.sin(k * np.pi * x) * np.exp(-(k * np.pi) ** 2 * t / 2)
        S2 += 4 / (np.pi * k) * e
        f2 += 2 * np.pi * k * e
    return np.where(t < 0.3, S1, S2), np.where(t < 0.3, f1, f2)


def exact():
    for points in (40, 80):
        x = np.concatenate([np.geomspace(1e-4, 0.02, points // 2, endpoint=False), np.linspace(0.02, 0.5, points)])
        h = 0.02
        t = np.exp(np.arange(np.log(1e-11), np.log(12.0), h))
        S, f = lifetimes(x, t)
        w = f * t * h
        M = w @ (S * (1 - S)).T                                                       # M[y,z] = int f_y S_z F_z dt
        r = M - M.T
        i = np.unravel_index(abs(r).argmax(), r.shape)
        print(f'interval, exact series, {len(x)} points: sup |rho_0| = {abs(r).max():.6f} at distances {x[i[0]]:.4f}, {x[i[1]]:.4f}; |mass - 1| {abs(w.sum(1) - 1).max():.0e}')
    c = np.exp(np.arange(-12, 0.001, 0.01))
    t = np.exp(np.arange(-60, 60, 0.02))
    S = lambda a: 1 - erfc(a / np.sqrt(2 * t))
    f = lambda a: a / np.sqrt(2 * np.pi * t) * np.exp(-a * a / (2 * t)) * 0.02        # density times t times the step
    S1, f1 = S(1.0), f(1.0)
    r = np.array([(f(a) * S1 * (1 - S1) - f1 * S(a) * (1 - S(a))).sum() for a in c])
    print(f'half-line: sup |rho_0| = {abs(r).max():.6f} at the ratio {c[abs(r).argmax()]:.4f}, rho_0 from {r.min():.6f} to {r.max():.6f}', flush=True)


def law(m, up, down):
    """Stationary law of three particles, as an array over ordered places."""
    conf = list(itertools.combinations_with_replacement(range(m), 3))
    at = {s: i for i, s in enumerate(conf)}
    G = np.zeros((len(conf), len(conf)))
    for i, s in enumerate(conf):
        for p in range(3):
            rest = s[:p] + s[p + 1:]
            moves = [(s[p] + 1, up[s[p]])] if up[s[p]] else []
            moves += [(s[p] - 1, down[s[p]])] if s[p] else [(q, down[0] / 2) for q in rest]
            for q, rate in moves:
                G[i, at[tuple(sorted(rest + (q,)))]] += rate
                G[i, i] -= rate
    G[:, 0] = 1.0
    x = np.linalg.solve(G.T, np.eye(len(conf))[0])
    return conf, x


def chain(m, with_law):
    t0 = time.time()
    r = 0.5 * (2 * m) ** 2                                                            # steps 1/(2m) on (0,1)
    up, down = np.full(m, r), np.full(m, r)
    up[-1], down[-1] = 0, 2 * r
    size = np.ones(m)
    size[-1] = 0.5
    s = np.sqrt(size)
    G = np.diag(up + down) - np.diag(up[:-1], 1) - np.diag(down[1:], -1)
    lam, O = np.linalg.eigh(s[:, None] * G / s[None, :])
    phi, dual = O / s[:, None], O * s[:, None]
    c = dual.sum(0)
    den = lam[:, None, None] + lam[None, :, None] + lam[None, None, :]
    g, g2 = np.tensordot(phi * (c * lam), 1 / den, axes=(1, 0)), np.tensordot(phi * (c * lam), 1 / den ** 2, axes=(1, 0))
    modes = lambda H: dual.T @ H @ dual
    three = lambda G3, C: np.einsum('yjl,xj,zl,jl->yxz', G3, phi, phi, C, optimize=True)     # int (1 or t) f_y (..)(x,z) dt
    K = lambda H: np.einsum('yjl,yj,zl,jl->yz', g, phi, phi, modes(H), optimize=True) + np.einsum('zjl,yj,zl,jl->yz', g, phi, phi, modes(H), optimize=True)
    total = lambda X: X + X.transpose(1, 0, 2) + X.transpose(1, 2, 0)                 # sum over the dying one
    i = np.arange(m)

    def solve(source):
        H = source
        for it in range(200):
            H = source + K(H)
        return H
    lap = -lam
    SS = three(g, np.outer(c, c))                                                     # int f_y S_x S_z dt
    v0 = SS[i[None, :], i[:, None], i[None, :]] - SS[i[:, None], i[:, None], i[None, :]]     # v0[z,y] = int (f_y - f_z) S_y S_z dt
    V = solve(v0)
    W0 = (phi * c) @ (1 / (lam[:, None] + lam[None, :])) @ (phi * (c * lam)).T         # P(T_x > T_z)
    V0 = W0 - W0.T

    def S_of(V):
        """S[V] in all states: u = K u + g, then the sum over the dying one."""
        C = modes(V)
        a = three(g2, np.outer(c * lam, c))                                           # int t f_y f_x S_z dt
        b = three(g2, lap[:, None] * C)                                               # int t f_y L_x (P x P V)(x,z) dt
        d = three(g2, C * lap[None, :])                                               # int t f_y L_z (P x P V)(x,z) dt
        zz, yy = i[:, None], i[None, :]                                               # arrays over (z,y)
        source = a[yy, zz, yy] + a[zz, yy, zz] + d[zz, zz, yy] - b[yy, zz, yy]
        u = solve(source)
        first = a + a.transpose(0, 2, 1) - b + d
        return total(first) + 2 * total(three(g, modes(u))), u
    S, u = S_of(V)
    S0, u0 = S_of(V0)
    SN, _ = S_of(np.zeros((m, m)))
    J = three(g2, np.outer(c * lam, c * lam) / (lam[:, None] + lam[None, :]))
    g0 = 2 * (J[yy_(i), zz_(i), yy_(i)] + J[zz_(i), zz_(i), yy_(i)])
    again = 4 * total(J) + 2 * total(three(g, modes(solve(g0))))
    print(f'm={m}: controls: |V+V^T| {abs(V + V.T).max():.0e}, |u-u^T| {abs(u - u.T).max():.0e}, |S0 - explicit formula| {abs(S0 - again).max():.0e}; '
          f'smallest S {S.min():.4e}, smallest S0 {S0.min():.4e}, sup|V-V0| {abs(V - V0).max():.5f}')
    if with_law:
        conf, x = law(m, up, down)
        mean = lambda X: sum(p * X[s] for p, s in zip(x, conf))
        print(f'   true Sbar_3 = {mean(S):.5f}, mean of S0 {mean(S0):.5f}; mean of S under the uniform law {S.mean():.5f}')
    for a in np.arange(0, 0.31, 0.05):
        Va, Sa = (1 + a) * V0, (1 + a) * S0 - a * SN
        rho = abs(v0 + K(Va) - Va).max()
        low = Sa
        for axis in range(3):
            low = np.flip(np.minimum.accumulate(np.flip(low, axis), axis), axis)
        lower = low[:-1, :-1, :-1].sum() / m ** 3                                     # an increasing function is at least its value at the lower corner of each cell
        print(f'   a={a:.2f}: 8 int phi between {lower:.4f} and {low.mean():.4f}; sup|rho| {rho:.5f}, 27 c0 sup|rho| = {27 * C0 * rho:.4f}; '
              f'sup|V-V~| {abs(V - Va).max():.5f}, 9 c0 sup|V-V~| = {9 * C0 * abs(V - Va).max():.4f}; smallest S[V~] {Sa.min():.3e}')
    print(f'   ({time.time() - t0:.0f} s)', flush=True)


def yy_(i):
    return i[None, :]


def zz_(i):
    return i[:, None]


exact()
for m, with_law in ((2, True), (5, True), (10, True), (20, True), (28, True), (40, False), (60, False), (90, False)):
    chain(m, with_law)
