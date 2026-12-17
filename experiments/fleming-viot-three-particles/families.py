"""N Fleming-Viot particles on a birth-death chain 1..m that is killed only below site 1: does a family gain by getting older?

One particle: from site i up at rate u_i (u_m = 0), down at rate d_i; from site 1 down means death.  A dead particle is reborn at one of the other N-1.
w_S(state) = chance that in the end all particles descend from the set S.  Question, for every set S and every state:
  aging(S) = sum over i in S of L_i w_S <= 0 ?
Here L_i is the generator of particle i, and the value of w_S after a death of i is the mean over the place of rebirth.
The angle of a particle in a narrow wedge, folded at the middle, is such a chain with u = d (and twice the rate down at the last site, n = 2m-1).
The wedge chains are solved directly in floating point.  For chains with random rates the rates are exact fractions, drawn log-uniformly from
[1/w, w], and everything is solved and compared in exact fractions: a sign printed for such a chain is certain for that chain.
A test of single chains, not a proof for all of them.
"""
import itertools
import time
from fractions import Fraction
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


def exact(N, u, d):
    """Largest value of aging(S) / |smallest value|, over all S and all states, in fractions.  States up to exchange: (place of particle 1, sorted others)."""
    m = len(u)
    keys = [(x,) + r for x in range(m) for r in itertools.combinations_with_replacement(range(m), N - 1)]
    pos = {k: i for i, k in enumerate(keys)}
    key = lambda l, s: pos[(s[l],) + tuple(sorted(s[:l] + s[l + 1:]))]
    rows = []
    for k in keys:
        row = {}

        def add(l, s, v):
            q = key(l, s)
            row[q] = row.get(q, 0) + v
        for i in range(N):
            x = k[i]
            add(0, k, -(u[x] + d[x]))
            if u[x]:
                add(0, k[:i] + (x + 1,) + k[i + 1:], u[x])
            if x > 0:
                add(0, k[:i] + (x - 1,) + k[i + 1:], d[x])
            elif i > 0:
                for j in range(N):
                    if j != i:
                        add(0, k[:i] + (k[j],) + k[i + 1:], d[0] / (N - 1) * (2 if j == 0 else 1))
        rows.append(row)
    rows[0] = {0: Fraction(N), -1: Fraction(1)}            # all particles at site 1: each chance is 1/N; index -1 is the right side
    piv = {}
    for r in rows:                                         # elimination, one row after the other
        while True:
            c = next((q for q in sorted(r) if q >= 0 and r[q] != 0), None)
            if c is None:
                raise ArithmeticError('singular')
            if c not in piv:
                f = r[c]
                piv[c] = {q: v / f for q, v in r.items() if v != 0}
                break
            f = r[c]
            for q, v in piv[c].items():
                r[q] = r.get(q, 0) - f * v
    w = [Fraction(0)] * len(keys)
    for c in sorted(piv, reverse=True):
        w[c] = piv[c].get(-1, Fraction(0)) - sum(v * w[q] for q, v in piv[c].items() if q > c)
    val = lambda l, s: w[key(l, s)]
    worst = None
    for s in itertools.product(range(m), repeat=N):
        assert sum(val(l, s) for l in range(N)) == 1
        for size in range(1, N // 2 + 1):
            if list(s[:size]) != sorted(s[:size]) or list(s[size:]) != sorted(s[size:]):
                continue
            here = sum(val(l, s) for l in range(size))
            a = Fraction(0)
            for i in range(size):
                x = s[i]
                if u[x]:
                    b = s[:i] + (x + 1,) + s[i + 1:]
                    a += u[x] * (sum(val(l, b) for l in range(size)) - here)
                if x > 0:
                    b = s[:i] + (x - 1,) + s[i + 1:]
                    a += d[x] * (sum(val(l, b) for l in range(size)) - here)
                else:
                    e = Fraction(0)
                    for j in range(N):
                        if j != i:
                            b = s[:i] + (s[j],) + s[i + 1:]
                            e += sum(val(l, b) for l in range(size) if j < size or l != i)
                    a += d[0] * (e / (N - 1) - here)
            if worst is None or a > worst[0]:
                worst = (a, size, tuple(q + 1 for q in s))
    return worst


one = exact(3, [Fraction(1), Fraction(0)], [Fraction(1), Fraction(2)])
print('exact, 3 sites, largest aging:', one[0], 'at', one[2], ' floating point with the same rates:',
      report('', 3, np.array([1.0, 0.0]), np.array([1.0, 2.0]), False)[0][0][0], flush=True)
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 60
for N, m in ((3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 3)):
    for width in (3.0, 30.0, 1000.0):
        start, k, bad, worst = time.time(), 0, 0, None
        while time.time() - start < seconds:
            u, d = ([Fraction(max(1, round(1000 * width ** a)), 1000) for a in rng.uniform(-1, 1, m)] for _ in range(2))
            u[-1] = Fraction(0)
            a, size, s = exact(N, u, d)
            k += 1
            bad += a >= 0
            rel = float(a / d[0])
            if worst is None or rel > worst[0]:
                worst = (rel, size, s, [float(q) for q in u], [float(q) for q in d])
        print(f'random N={N} m={m} width={width}: {k} chains in exact fractions, wrong sign in {bad}; largest value / d_1 = {worst[0]:.3e}, family of {worst[1]} at {worst[2]},'
              f' up {worst[3]} down {worst[4]}', flush=True)
