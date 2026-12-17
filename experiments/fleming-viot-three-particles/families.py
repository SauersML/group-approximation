"""N Fleming-Viot particles on a birth-death chain 1..m that is killed only below site 1: does a family gain by getting older?

One particle: from site i up at rate u_i (u_m = 0), down at rate d_i; from site 1 down means death.  A dead particle is reborn at one of the other N-1.
w_S(state) = chance that in the end all particles descend from the set S.  Question, for every set S and every state:
  aging(S) = sum over i in S of L_i w_S <= 0 ?
Here L_i is the generator of particle i, and the value of w_S after a death of i is the mean over the place of rebirth.
The angle of a particle in a narrow wedge, folded at the middle, is such a chain with u = d (and twice the rate down at the last site, n = 2m-1).
Linear equations solved directly in floating point.  Random rates are drawn log-uniformly from [1/w, w].  A test, not a proof.
"""
import itertools
import sys
import numpy as np


def solve(N, u, d):
    m = len(u)
    M = m ** N
    st = np.array(list(itertools.product(range(m), repeat=N)))
    base = m ** np.arange(N - 1, -1, -1)
    idx = np.arange(M)
    Q = np.zeros((M, M))                               # equation Q w_1 = 0 with the winner states put in through the constant function
    rhs = np.zeros(M)
    for i in range(N):
        up, dn = u[st[:, i]], d[st[:, i]]
        Q[idx, idx] -= up + dn
        a = up > 0
        np.add.at(Q, (idx[a], idx[a] + base[i]), up[a])
        a = st[:, i] > 0
        np.add.at(Q, (idx[a], idx[a] - base[i]), dn[a])
        if i == 0:
            continue                                   # particle 1 dies: its line has lost, value 0
        dead = idx[st[:, i] == 0]
        for j in range(N):
            if j != i:
                to = dead + st[dead, j] * base[i]      # i was at site 1, that is index 0
                np.add.at(Q, (dead, to), dn[dead] / (N - 1) * (2 if j == 0 else 1))
    # w_1 + ... + w_N = 1 fixes the size; replace one equation by it
    sym = np.zeros(M)
    s0 = np.zeros(N, dtype=int)
    for l in range(N):
        t = s0.copy()
        t[0], t[l] = s0[l], s0[0]
        sym[(t * base).sum()] += 1
    Q[0], rhs[0] = sym, 1.0
    w1 = np.linalg.solve(Q, rhs).reshape((m,) * N)
    return w1


def aging(N, u, d, w1, s):
    """aging(S) for S = {1..s}, for all states."""
    m = len(u)
    W = [np.swapaxes(w1, 0, l) for l in range(N)]      # W[l] = chance of particle l+1
    wS = sum(W[:s])
    out = np.zeros_like(wS)
    st = np.indices(wS.shape)
    for i in range(s):
        x = st[i]
        up = np.where(x < m - 1, 1, 0)
        idx = [a for a in st]
        idx[i] = x + up
        hi = wS[tuple(idx)]
        idx[i] = np.maximum(x - 1, 0)
        lo = wS[tuple(idx)]
        after = 0
        for j in range(N):
            if j != i:
                idx = [a for a in st]
                idx[i] = st[j]
                v = wS[tuple(idx)]
                if j >= s:
                    v = v - W[i][tuple(idx)]           # i now belongs to the family of j
                after = after + v / (N - 1)
        lo = np.where(x == 0, after, lo)
        out += u[x] * (hi - wS) + d[x] * (lo - wS)
    return out, wS


def report(name, N, u, d, show=True):
    w1 = solve(N, u, d)
    total = sum(np.swapaxes(w1, 0, l) for l in range(N))
    res = []
    for s in range(1, N // 2 + 1):
        a, wS = aging(N, u, d, w1, s)
        i = np.unravel_index(a.argmax(), a.shape)
        res.append((a.max(), tuple(int(k) + 1 for k in i), a.min()))
    if show:
        print(f'{name} N={N} m={len(u)}  sum of chances - 1: {abs(total - 1).max():.1e}  '
              + '  '.join(f'family {s + 1}: largest {r[0]:.6f} at {r[1]}, smallest {r[2]:.4f}' for s, r in enumerate(res)), flush=True)
    return res, w1


def wedge(m):
    n = 2 * m - 1
    r = 0.5 * ((n + 1) / np.pi) ** 2
    u, d = np.full(m, r), np.full(m, r)
    u[-1], d[-1] = 0, 2 * r
    return u, d


u, d = wedge(2)
_, w = report('wedge', 3, u, d)
print('   check: 3 sites, w_1(1;1,2) =', w[0, 0, 1], 'expected', 11 / 39)
for N, ms in ((3, (4, 6, 8, 10, 12, 14)), (4, (3, 4, 5, 6, 7)), (5, (2, 3, 4, 5)), (6, (2, 3)), (7, (2, 3)), (8, (2,))):
    for m in ms:
        report('wedge', N, *wedge(m))
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
for N, m in ((3, 2), (3, 3), (3, 4), (3, 6), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 3)):
    for width in (3.0, 30.0, 1000.0):
        k = trials if m ** N < 300 else trials // 4
        worst, bad = (-np.inf,), 0
        for _ in range(k):
            u, d = width ** rng.uniform(-1, 1, m), width ** rng.uniform(-1, 1, m)
            u[-1] = 0
            res, _w = report('', N, u, d, False)
            for s, r in enumerate(res):
                rel = r[0] / -r[2]
                bad += rel > 1e-9
                if rel > worst[0]:
                    worst = (rel, s + 1, r[1], np.round(u, 4).tolist(), np.round(d, 4).tolist())
        print(f'random N={N} m={m} width={width}: {k} chains, wrong sign in {bad}; largest value / |smallest value| {worst[0]:.3e}, family of {worst[1]} at {worst[2]},'
              f' up {worst[3]} down {worst[4]}', flush=True)
