"""N Fleming-Viot particles on an interval with equal clocks: the number whose sign decides about narrow wedges.

w_l = chance that in the end all particles descend from particle l.  Let the clock of the family of l run at the rate exp(-2 b_l).  At b = 0 let
  S(state) = sum over l of d w_l / d b_l,     Sbar = mean of S over the stationary law of the N particles.
Sbar > 0 would mean: in a wedge with small enough opening the N particles do not all tend to the tip.  Sbar < 0 would point to the opposite.
One particle: |angle| as a chain on m sites (n = 2m-1 sites across the interval), equal steps, killed below site 1.
A state is given by the numbers of members (a_1..a_m) and of other particles (b_1..b_m) of one family at the sites.  Two sparse linear systems:
  L w = 0,  w = 1 if the family has everything, 0 if it is gone;     aging = (the part of L that moves the members) w;     L v = -aging,   d w / d b = -2 v.
Controls: the chances add up to 1; for N = 3, m = 2 the derivative at (1;2,2) is 0.5722 (outward.py); for N = 2, S = 4 int t f_x f_z dt.
Printed too: the smallest S over all states and the largest aging (a positive value: some family gains by getting older).
Floating point.  Tests on chains, not proofs.
Run: python3 speed.py
"""
import time
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import splu


def fillings(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in fillings(total - first, parts - 1):
            yield (first,) + rest


def run(N, m):
    t0 = time.time()
    r = 0.5 * (2 * m / np.pi) ** 2
    up, down = [r] * (m - 1) + [0.0], [r] * (m - 1) + [2 * r]
    states = list(fillings(N, 2 * m))
    pos = {s: i for i, s in enumerate(states)}
    entries = {0: ([], [], []), 1: ([], [], [])}                         # 0: moves of members, 1: moves of the others

    def add(kind, i, t, rate):
        rows, cols, vals = entries[kind]
        rows += [i, i]
        cols += [pos[t], i]
        vals += [rate, -rate]

    def shift(s, p, q):
        t = list(s)
        t[p] -= 1
        t[q] += 1
        return tuple(t)
    for i, s in enumerate(states):
        for p, count in enumerate(s):
            if not count:
                continue
            kind, site = divmod(p, m)
            if up[site]:
                add(kind, i, shift(s, p, p + 1), count * up[site])
            if site:
                add(kind, i, shift(s, p, p - 1), count * down[site])
            else:
                for q, there in enumerate(s):
                    if there and q != p:                                 # q = p: the copy lands where the dead one was, nothing changes
                        add(kind, i, shift(s, p, q), count * down[0] * there / (N - 1))
    k = len(states)
    member, other = (csr_matrix((v, (a, b)), shape=(k, k)) for a, b, v in (entries[0], entries[1]))
    L = (member + other).tocsr()
    size = np.array([sum(s[:m]) for s in states])
    free = np.flatnonzero((size > 0) & (size < N))
    w = (size == N).astype(float)
    lu = splu(L[free][:, free].tocsc())
    w[free] = lu.solve(-(L[free] @ w))
    aging = member @ w
    v = np.zeros(k)
    v[free] = lu.solve(-aging[free])
    # the configuration alone: stationary law, S, sum of the chances
    conf = list(fillings(N, m))
    at = {n: i for i, n in enumerate(conf)}
    G = np.zeros((len(conf), len(conf)))
    S, total = np.zeros(len(conf)), np.zeros(len(conf))
    for i, n in enumerate(conf):
        for p, count in enumerate(n):
            if not count:
                continue
            one = tuple(int(q == p) for q in range(m))
            j = pos[one + tuple(a - b for a, b in zip(n, one))]
            S[i] += count * -2 * v[j]
            total[i] += count * w[j]
            moves = [(p + 1, up[p])] if up[p] else []
            moves += [(p - 1, down[p])] if p else [(q, down[0] * there / (N - 1)) for q, there in enumerate(n) if there and q != p]
            for q, rate in moves:
                G[i, at[shift(n, p, q)]] += count * rate
                G[i, i] -= count * rate
    G[:, 0] = 1.0
    law = np.linalg.solve(G.T, np.eye(len(conf))[0])
    show = lambda n: '(' + ','.join(str(x) for x in n) + ')'
    worst = aging[free].argmax()
    text = f'N={N} m={m} (n={2 * m - 1}): Sbar = {law @ S:.6f}, smallest S {S.min():.4e} at numbers {show(conf[S.argmin()])}, largest S {S.max():.4f}, '
    text += f'largest aging {aging[free][worst]:.3e} at {show(states[free[worst]])}, |sum of chances - 1| {abs(total - 1).max():.0e}, smallest weight of the law {law.min():.1e}'
    print(text + f', {k} states ({time.time() - t0:.0f} s)', flush=True)
    if N == 3 and m == 2:
        print('   control: derivative at (1;2,2) =', -2 * v[pos[(1, 0, 0, 2)]], 'expected 0.5722')
    if N == 2:
        T = np.zeros((m, m))
        for i in range(m):
            T[i, i] = -(up[i] + down[i])
            if i < m - 1:
                T[i, i + 1] = up[i]
            if i:
                T[i, i - 1] = down[i]
        sym = np.ones(m)
        sym[-1] = 0.5
        root = np.sqrt(sym)
        lam, O = np.linalg.eigh(-root[:, None] * T / root[None, :])
        f = (O / root[:, None]) * ((O * root[:, None]).sum(0) * lam)
        exact = 4 * f @ (1 / (lam[:, None] + lam[None, :]) ** 2) @ f.T
        mine = np.array([[S[at[tuple(int(q == i) + int(q == j) for q in range(m))]] for j in range(m)] for i in range(m)])
        print(f'   control: |S - 4 int t f f| {abs(mine - exact).max():.0e}')


for N, sizes in ((2, (2, 5, 10, 20)), (3, (2, 3, 5, 8, 12, 16, 22)), (4, (2, 3, 4, 6, 8, 10)), (5, (2, 3, 4, 5, 6, 7)), (6, (2, 3, 4, 5, 6)), (7, (2, 3, 4, 5)), (8, (2, 3, 4)),
                 (10, (2, 3)), (12, (2, 3)), (16, (2,)), (20, (2,)), (30, (2,))):
    for m in sizes:
        run(N, m)
