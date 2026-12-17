"""Three Fleming-Viot particles: a killed Markov chain on which a family of one GAINS by getting older.  Exact fractions.

For N = 3 the random search in anychain.py found no such chain with 2 to 4 states.  This program builds one with 8 states from a failure in posdef.py.
Start: a chain on 1,2,3, killed only at 1, and a state z for which K_z(x,y) = 1 - V(x,z) - V(y,z) + w_3(x,y;z) is not positive definite: g' K_z g < 0.
New states, never entered again once they are left, each much faster than the next one:
  e  dies at rate r^4                                      (the third particle, which dies first)
  s  becomes a or b, chance 1/2 each, at rate r^3
  a  draws one of 1,2,3 with chances g^+ / c, else d, at rate r^2;   b the same with g^- / c
  d  dies at rate r                                        (stands for "at the wall")
For r -> infinity: 2 w(a,b;z) - w(a,a;z) - w(b,b;z) -> g' K_z g / c^2 < 0, and the chance of a particle at s, when the third has just died, is smaller than the
mean of the chances at a and b by 1/8 of that.  So getting older helps the particle at s: aging at (s; e, z) is about - r^3 g' K_z g / (8 c^2) > 0.
The program checks this for finite r, where the sign is exact.
"""
import sys
from fractions import Fraction as F
from anychain import table
from posdef import solve


def direction(K):
    """g with g' K g < 0, from the first pivot that is not positive, or None."""
    n = len(K)
    L = [[F(int(i == j)) for j in range(n)] for i in range(n)]      # rows of L K stay a reduced matrix; L[i] K L[i]' = pivot i
    A = [r[:] for r in K]
    for i in range(n):
        if A[i][i] < 0:
            return L[i], A[i][i]
        if A[i][i] == 0:
            return None
        for j in range(i + 1, n):
            f = A[j][i] / A[i][i]
            A[j] = [p - f * q for p, q in zip(A[j], A[i])]
            L[j] = [p - f * q for p, q in zip(L[j], L[i])]
    return None


def build(u, d, r):
    m = len(u)
    g, V = solve(u, d)
    best = None
    for z in range(m):
        K = [[1 - V[x, z] - V[y, z] + g(x, y, z) for y in range(m)] for x in range(m)]
        got = direction(K)
        if got:
            v, _ = got
            c = max(sum(q for q in v if q > 0), -sum(q for q in v if q < 0))
            value = sum(v[i] * K[i][j] * v[j] for i in range(m) for j in range(m)) / c ** 2
            if best is None or value < best[0]:
                best = (value, z, [q / c for q in v])
    if best is None:
        return None
    value, z, v = best
    n = m + 5
    dd, a, b, s, e = range(m, n)
    R = [[F(0)] * n for _ in range(n)]
    k = [F(0)] * n
    for x in range(m):
        if x < m - 1:
            R[x][x + 1] = u[x]
        if x:
            R[x][x - 1] = d[x]
    k[0], k[dd], k[e] = d[0], F(r), F(r) ** 4
    R[s][a] = R[s][b] = F(r) ** 3 / 2
    for where, sign in ((a, 1), (b, -1)):
        rest = F(1)
        for x in range(m):
            q = max(sign * v[x], F(0))
            R[where][x] = F(r) ** 2 * q
            rest -= q
        R[where][dd] = F(r) ** 2 * rest
    return value, z, v, R, k


if __name__ == '__main__':
    chains = [([F(433, 1000), F(2938, 1000), F(0)], [F(2479, 1000), F(1673, 1000), F(884, 1000)]),
              ([F(1), F(3), F(0)], [F(3), F(2), F(1)]), ([F(1, 25), F(1, 25), F(0)], [F(16), F(24), F(1, 5)])]
    for u, d in chains:
        print('chain up', [float(q) for q in u], 'down', [float(q) for q in d], flush=True)
        for r in [int(q) for q in sys.argv[1:]] or [100, 1000, 10000]:
            got = build(u, d, r)
            if got is None:
                print('   K_z is positive definite for every z')
                break
            value, z, v, R, k = got
            v = [q.limit_denominator(1000) for q in v]
            w, key = table(3, R, k)
            dd, a, b, s, e = range(len(u), len(u) + 5)
            one = lambda x, y, q: w[key(0, (x, y, q))]
            two = lambda x, y, q: 1 - one(q, x, y)
            aging = sum(R[s][y] * (one(y, e, z) - one(s, e, z)) for y in range(len(k)))
            pair = 2 * two(a, b, z) - two(a, a, z) - two(b, b, z)
            D = sum(R[s][y] * (2 * two(s, y, z) - two(s, s, z) - two(y, y, z)) for y in range(len(k)))
            print(f'   r={r} z={z + 1} g/c={[float(q) for q in v]}: limit of pair {float(value):.4e}, pair {float(pair):.4e}, twins at s / r^3 {float(D / F(r) ** 3):.4e},'
                  f' aging at (s; e, z) / r^3 = {float(aging / F(r) ** 3):.4e}, expected {float(-value / 8):.4e}; sign exact: {"GAINS" if aging > 0 else "does not gain"}', flush=True)
