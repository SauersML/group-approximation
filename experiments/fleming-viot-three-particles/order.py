"""N Fleming-Viot particles on an interval, equal clocks: is it always good for a family to have better places, and do twins have diminishing returns?

W(state) = chance that one family (the members) takes all N places.  L = M + O: the part that moves the members and the part that moves the others,
each with the deaths of its own particles.  L W = 0.  A(state) = -(M W): what the family loses when it alone gets older.  S = 2 sum over families E int A dt.
Since M W + O W = 0:  L A = -(O M - M O) W, and A = 0 when one family has everything.  So
      A = E int C dt,   C = (O M - M O) W,        and   C >= 0 at every mixed state   implies   A >= 0 and S >= 0 at every state.
C comes only from deaths replaced from the other family: two twins of one family at one place; in the continuum C is -d_x d_y W at the twins, x = y.
Printed for each N and m (smallest values; negative beyond rounding = the property fails there):
  C      the commutator at mixed states                      A      the loss by getting older
  up     W after a member steps inward, minus W before        dead   W with a member at the last site, minus the mean of W after its death
  twin   2 W(p,q) - W(p,p) - W(q,q), members, q next to p     cross  the same mixed difference for two members at any two pairs of neighbouring sites
  eig    smallest eigenvalue of (x,y) -> chance of a single particle i against competitors at x, y and the rest, over all i and rests
Sites: 0 = next to the wall, m-1 = middle (|angle| on n = 2m-1 sites).  Floating point, chains, no proof.   Run: python3 order.py
"""
import time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu


def lists(n, m, low=0):
    if n == 0:
        yield ()
        return
    for p in range(low, m):
        for rest in lists(n - 1, m, p):
            yield (p,) + rest


def key(a, b):
    return tuple(sorted(a)), tuple(sorted(b))


def study(N, m):
    t0 = time.time()
    states = [(a, b) for k in range(N + 1) for a in lists(k, m) for b in lists(N - k, m)]
    at = {s: i for i, s in enumerate(states)}
    rate = 0.5 * (2 * m / np.pi) ** 2

    def steps(p):
        return [(p - 1, 2 * rate if p == m - 1 else rate)] + ([(p + 1, rate)] if p < m - 1 else [])

    parts = []
    for side in (0, 1):
        r, c, v = [], [], []
        for i, s in enumerate(states):
            for j, p in enumerate(s[side]):
                rest = list(s)
                rest[side] = s[side][:j] + s[side][j + 1:]
                for q, speed in steps(p):
                    if q >= 0:
                        goals = [(key(*(rest[k] + ((q,) if k == side else ()) for k in (0, 1))), speed)]
                    else:
                        goals = [(key(*(rest[k] + ((x,) if k == other else ()) for k in (0, 1))), speed / (N - 1)) for other in (0, 1) for x in rest[other]]
                    for goal, w in goals:
                        r += [i, i]
                        c += [at[goal], i]
                        v += [w, -w]
        parts.append(coo_matrix((v, (r, c)), shape=(len(states),) * 2).tocsr())
    M, O = parts
    L = (M + O).tocsr()
    mixed = np.array([i for i, (a, b) in enumerate(states) if a and b])
    W = np.array([1.0 if not b else 0.0 for a, b in states])
    lu = splu(L[mixed][:, mixed].tocsc())
    W[mixed] = lu.solve(-(L[mixed] @ W))
    A = -(M @ W)
    C = O @ (M @ W) - M @ (O @ W)
    back = np.zeros(len(states))
    back[mixed] = lu.solve(-C[mixed])
    least = {}

    def note(name, value, where):
        if name not in least or value < least[name][0]:
            least[name] = (value, where)
    for i in mixed:
        note('C', C[i], states[i])
        note('A', A[i], states[i])
    for i in mixed:
        a, b = states[i]
        for j, p in enumerate(a):
            rest = a[:j] + a[j + 1:]
            if p < m - 1:
                note('up', W[at[key(rest + (p + 1,), b)]] - W[i], (states[i], p))
            if p == 0:
                after = [W[at[key(rest + (x,), b)]] for x in rest] + [W[at[key(rest, b + (x,))]] for x in b]
                note('dead', W[i] - np.mean(after), states[i])
    for k in range(2, N):
        for rest in lists(k - 2, m):
            for b in lists(N - k, m):
                T = np.array([[W[at[key(rest + (x, y), b)]] for y in range(m)] for x in range(m)])
                if m > 1:
                    D = T[1:, :-1] + T[:-1, 1:] - T[1:, 1:] - T[:-1, :-1]
                    p = np.unravel_index(D.argmin(), D.shape)
                    note('cross', D[p], (rest, b, tuple(map(int, p))))
                    p = int(np.diag(D).argmin())
                    note('twin', D[p, p], (rest, b, p))
    if N >= 3:
        for i in range(m):
            for rest in lists(N - 3, m):
                K = np.array([[W[at[key((i,), rest + (x, y))]] for y in range(m)] for x in range(m)])
                note('eig', np.linalg.eigvalsh(K)[0], (i, rest))
    print(f'N={N} m={m}, {len(states)} states, largest |A - E int C| {abs(back - A).max():.0e}, {time.time() - t0:.0f} s')
    for name, (value, where) in least.items():
        print(f'    {name:6s}{value: .4e}  at {where}')
    if (N, m) == (3, 2):
        print('    control: derivative at (1;2,2) =', 2 * lu.solve(-A[mixed])[list(mixed).index(at[((0,), (1, 1))])], 'expected 0.5722')
    print(flush=True)


for N, sizes in ((2, (2, 6, 12)), (3, (2, 3, 5, 8, 12, 16)), (4, (2, 3, 4, 6, 8, 10)), (5, (2, 3, 4, 5, 6)), (6, (2, 3, 4, 5)), (7, (2, 3, 4)), (8, (2, 3, 4)), (10, (2, 3)), (14, (2,)), (20, (2,)), (30, (2,))):
    for m in sizes:
        study(N, m)
