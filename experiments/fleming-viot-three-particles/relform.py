"""Three Fleming-Viot particles in a narrow wedge (chain of n = 2m-1 sites, folded at the middle): how far is K_z from losing positivity?

K_z(x,y) = 1 - V(x,z) - V(y,z) + w_3(x,y;z) as in posdef.py; K0_z(x,y) = P(x and y both outlive z), the same without rebirth, which is positive definite.
For each z: smallest and largest value of g' K_z g / g' K0_z g over all vectors g.  A smallest value that stays above some c > 0 when m grows
would make a proof by comparison possible; one that goes to 0 or below shows where it fails.
K_z is solved in exact fractions; K0_z and the quotients are calculated with 120 digits.  A test on chains, not a proof for the interval.
Run: python3 relform.py LARGEST_M
"""
import sys
import time
from fractions import Fraction as F
from mpmath import mp, mpf
from posdef import solve

mp.dps = 120


def without_rebirth(u, d):
    """K0[z][x][y] = int S_x S_y f_z dt from the eigenvectors of the killed chain, made symmetric."""
    m = len(u)
    h = [mpf(1)]                                                 # symmetrising weights: h_x u_x = h_(x+1) d_(x+1)
    for x in range(m - 1):
        h.append(h[x] * mpf(u[x].numerator) / u[x].denominator * d[x + 1].denominator / d[x + 1].numerator)
    q = lambda a: mpf(a.numerator) / a.denominator
    L = mp.zeros(m)
    for x in range(m):
        L[x, x] = q(u[x]) + q(d[x])
        if x < m - 1:
            L[x, x + 1] = L[x + 1, x] = -q(u[x]) * mp.sqrt(h[x] / h[x + 1])
    lam, U = mp.eigsy(L)
    phi = [[U[x, j] / mp.sqrt(h[x]) for j in range(m)] for x in range(m)]
    c = [sum(U[x, j] * mp.sqrt(h[x]) for x in range(m)) for j in range(m)]
    s = [[c[j] * phi[x][j] for j in range(m)] for x in range(m)]  # S_x(t) = sum_j s[x][j] exp(-lam_j t)
    return [[[sum(s[x][i] * s[y][j] * s[z][l] * lam[l] / (lam[i] + lam[j] + lam[l]) for i in range(m) for j in range(m) for l in range(m))
              for y in range(m)] for x in range(m)] for z in range(m)]


top = int(sys.argv[1]) if len(sys.argv) > 1 else 4
for m in range(2, top + 1):
    t = time.time()
    u, d = [F(1)] * (m - 1) + [F(0)], [F(1)] * (m - 1) + [F(2)]
    g, V = solve(u, d)
    K0 = without_rebirth(u, d)
    low, high, where = [], [], None
    for z in range(m):
        K = mp.matrix(m)
        B = mp.matrix(m)
        for x in range(m):
            for y in range(m):
                a = 1 - V[x, z] - V[y, z] + g(x, y, z)
                K[x, y] = mpf(a.numerator) / a.denominator
                B[x, y] = K0[z][x][y]
        C = mp.cholesky(B)
        I = C ** -1
        S = I * K * I.T
        S = (S + S.T) / 2
        e, Q = mp.eigsy(S)
        low.append(min(e))
        high.append(max(e))
        if min(e) == min(low):
            v = I.T * Q[:, list(e).index(min(e))]
            where = [float(v[x] / max(abs(q) for q in v)) for x in range(m)]
    print(f'm={m} n={2 * m - 1}: smallest ratio {float(min(low)):.5f} at z={low.index(min(low)) + 1}, largest {float(max(high)):.4f} at z={high.index(max(high)) + 1};'
          f' smallest for each z: {[round(float(q), 4) for q in low]}; worst g: {[round(q, 3) for q in where]}  ({time.time() - t:.0f} s)', flush=True)
