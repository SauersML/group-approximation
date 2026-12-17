"""Three Fleming-Viot particles in a wedge of FIXED opening: does a family of one ever gain by getting older?

One particle is Brownian motion in a wedge with opening pi q.  In the coordinates U = log(r) / q and theta in (-pi/2, pi/2) it is Brownian motion in a strip with the
clock exp(2 q U).  Here: a random walk on m x L points, m for |theta| (n = 2m-1 across the strip), L along U with reflection at both ends, killed at the walls.
In a wedge, moving a family outwards by a factor is the same as slowing its clock by a constant.  So if getting older never helps, three particles drift away
from the tip in a wedge of this opening, from every state.
Printed: the largest L_x A(x,z) and the smallest twins D(x;z) and pair Q(x,y;z), each relative to the size of its terms, with the places (|theta|, U).
  A(x,z) = chance of x when a third particle has just died,  Q = 2 w(x,y;z) - w(x,x;z) - w(y,y;z),  D(x;z) = sum over y of rate(x,y) Q(x,y;z), the wall included.
A positive L_x A at a place far from both ends of U, which stays on finer grids, refutes the statement for this opening.
Floating point.  Control: for L = 1 it is the chain of concavity.py (n = 3: A(1,2) = 21/52).  A test on grids, not a proof.
Run: python3 wedge2d.py           (all cases)
"""
import time
import numpy as np


def run(q, m, L, length, table=False):
    t0 = time.time()
    n = 2 * m - 1
    d = np.pi / (n + 1)
    e = length / L
    k = m * L
    at = lambda i, l: i * L + l
    R, kill = np.zeros((k, k)), np.zeros(k)
    U = (np.arange(L) + 0.5) * e - length / 2
    for i in range(m):
        for l in range(L):
            v = np.exp(-2 * q * U[l])
            a = at(i, l)
            if i:
                R[a, at(i - 1, l)] = v * 0.5 / d ** 2 * (2 if i == m - 1 else 1)
            else:
                kill[a] = v * 0.5 / d ** 2 * (2 if m == 1 else 1)
            if i < m - 1:
                R[a, at(i + 1, l)] = v * 0.5 / d ** 2
            if l:
                R[a, at(i, l - 1)] = v * 0.5 / e ** 2
            if l < L - 1:
                R[a, at(i, l + 1)] = v * 0.5 / e ** 2
    out = R.sum(1) + kill
    h = np.repeat(np.where(np.arange(m) == m - 1, 1.0, 2.0), L) * np.tile(np.exp(2 * q * U), m)     # the walk is reversible for these weights
    assert abs(h[:, None] * R - (h[:, None] * R).T).max() < 1e-9 * (h[:, None] * R).max()
    s = np.sqrt(h)
    lam, O = np.linalg.eigh(np.diag(out) - s[:, None] * R / s[None, :])
    phi, dual = O / s[:, None], O * s[:, None]                                                       # P_t = phi exp(-lam t) dual'
    c = dual.sum(0)
    three = 1 / (lam[:, None, None] + lam[None, :, None] + lam[None, None, :])
    g = np.tensordot(phi * (c * lam), three, axes=(1, 0))                                             # g[x,j,l] = int f_x exp(-(lam_j+lam_l) t) dt

    def first(H):
        """int f_x(t) (P_t x P_t H)(x,z) dt."""
        C = dual.T @ H @ dual
        return np.einsum('xjl,xj,jl->xl', g, phi, C, optimize=True) @ phi.T
    half = 0.5 - first(np.ones((k, k)))
    A = np.full((k, k), 0.5)
    for it in range(400):
        new = half + first(A) + first(A.T).T
        err = abs(new - A).max()
        A = new
        if err < 1e-14:
            break
    LA = R @ A - out[:, None] * A
    size = R @ A + out[:, None] * A
    ends = np.tile((U > U[0] + length / 5) & (U < U[-1] - length / 5), m)
    place = lambda a: '(%d,%.2f)' % (a // L + 1, U[a % L])
    C = dual.T @ (1 - A) @ dual
    two = np.empty((k, k, k))                                                                        # two[x,y,z] = w(x,y;z)
    for a in range(k):
        two[a] = phi @ (g[a] * C) @ phi.T
    two = 1 - two - two.transpose(1, 0, 2)
    tw = two[np.arange(k), np.arange(k)]                                                             # w(x,x;z)
    M = 2 * A - tw                                                                                   # w_1(x;z,z)
    Q = 2 * two - tw[:, None, :] - tw[None, :, :]
    D = np.einsum('xy,xyz->xz', R, Q, optimize=True) + kill[:, None] * M
    Dsize = np.einsum('xy,xyz->xz', R, 2 * two + tw[:, None, :] + tw[None, :, :], optimize=True) + kill[:, None] * M
    rel, drel = LA / size, D / Dsize
    i = np.unravel_index(rel.argmax(), rel.shape)
    j = np.unravel_index(drel.argmin(), drel.shape)
    p = np.unravel_index(Q.argmin(), Q.shape)
    inner = rel[np.ix_(ends, ends)] if ends.any() else rel
    Qi = Q[np.ix_(ends, ends, ends)] if ends.any() else Q
    print(f'q={q} opening {180 * q:.0f} degrees, m={m} L={L} length {length}: error {err:.0e}, |A+A^T-1| {abs(A + A.T - 1).max():.0e}'
          f' | largest L_xA / size {rel.max():.3e} at x={place(i[0])} z={place(i[1])}, wrong signs {(rel > 1e-11).sum()} of {k * k}, away from the ends {inner.max():.3e}'
          f' | smallest D / size {drel.min():.3e} at x={place(j[0])} z={place(j[1])}, wrong {(drel < -1e-11).sum()}'
          f' | smallest pair {Q.min():.3e} at {place(p[0])} {place(p[1])} z={place(p[2])}, wrong {(Q < -1e-11).sum() // 2}, away from the ends {Qi.min():.3e}'
          f' ({time.time() - t0:.0f} s)', flush=True)
    if m == 2 and L == 1:
        print('   control: A(1,2) =', A[0, 1], 'expected', 21 / 52)


run(0.0, 2, 1, 1.0)
run(0.0, 11, 1, 1.0)
for q in (0.0, 0.1, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0):
    for m, L, length in ((3, 12, 4.0), (5, 16, 4.0), (5, 24, 8.0), (8, 20, 4.0), (10, 22, 3.0)):
        run(q, m, L, length)
