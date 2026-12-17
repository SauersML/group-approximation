"""Three Fleming-Viot particles in a wedge of FIXED opening: does a particle win less often after it is moved outwards?

Same grid as wedge2d.py: Brownian motion in a wedge with opening pi q, in the coordinates U = log(r) / q and |theta|, clock exp(2 q U), reflection at both ends of U.
In the infinite wedge, moving particle l outwards is the same as slowing the clock of its family.  Here the derivative in the clock is taken, exactly on the grid:
  u(x,z)    = -2 d/dc A(x,z), where the family of x runs with clock c (at c = 1) and a third particle has just died;
  u3(x;y,z) = the same for the chance of x among three particles at x, y, z.
Part 1 prints the smallest u3 over all states, and the smallest value of the weighted sum
  S = sum over l of r_l^(-2) u3(l; the other two)     (relative to the sum of the absolute values).
S is the drift between deaths of sum_l (chance of l) log r_l.  S >= 0 in every state would be enough: then three particles do not tend to the tip.
Part 2: the same question with explicit weights from lifetimes only.  Of three independent lifetimes the shortest gets weight 0, the middle one (1 - beta)/2, the longest
(1 + beta)/2.  Printed: the smallest mean gain of sum_l (weight of l) log r_l from just before one death to just before the next, over all pairs of survivors, divided by q.
For comparison beta = true: the weights are the true chances, nothing is gained at a death, and the number is the mean of the drift alone.
Values near the ends of U are distorted by the reflection, so the numbers "inside" are the ones to look at.
Controls: u is symmetric; u(x,z) = (u3(z;x,x) + u3(x;z,z)) / 2; A(1,2) = 21/52 for the smallest chain.  Floating point.  Tests on grids, not proofs.
Run: python3 outward.py           (all cases)
"""
import time
import numpy as np


class Wedge:
    def __init__(self, q, m, L, length):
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
        h = np.repeat(np.where(np.arange(m) == m - 1, 1.0, 2.0), L) * np.tile(np.exp(2 * q * U), m)
        s = np.sqrt(h)
        lam, O = np.linalg.eigh(np.diag(out) - s[:, None] * R / s[None, :])
        self.q, self.k, self.L, self.U, self.lam = q, k, L, U, lam
        self.where = np.tile(U, m)
        self.phi, self.dual = O / s[:, None], O * s[:, None]
        self.c = self.dual.sum(0)
        total = lam[:, None, None] + lam[None, :, None] + lam[None, None, :]
        self.g = np.tensordot(self.phi * (self.c * lam), 1 / total, axes=(1, 0))            # int f_x exp(-(lam_j+lam_l) t) dt
        self.g2 = np.tensordot(self.phi * (self.c * lam), 1 / total ** 2, axes=(1, 0))      # the same with the factor t
        half = 0.5 - self.F(self.modes(np.ones((k, k))))
        self.A = self.solve(half)

    def modes(self, H):
        return self.dual.T @ H @ self.dual

    def F(self, C, g=None):
        """int f_x(t) (P_t x P_t H)(x,z) dt for H with modes C; with g2 the factor t is included."""
        return np.einsum('xjl,xj,jl->xl', self.g if g is None else g, self.phi, C, optimize=True) @ self.phi.T

    def solve(self, source):
        """H = source + int (f_x + f_z) P_t x P_t H dt."""
        H = source
        for it in range(500):
            new = source + self.F(self.modes(H)) + self.F(self.modes(H.T)).T
            err = abs(new - H).max()
            H = new
            if err < 1e-14 * max(1, abs(H).max()):
                break
        return H

    def place(self, a):
        return '(%d,%.2f)' % (a // self.L + 1, self.U[a % self.L])

    def inside(self, cut):
        return np.flatnonzero(abs(self.where) < self.U[-1] - cut)


def outward(q, m, L, length, cut):
    t0 = time.time()
    w = Wedge(q, m, L, length)
    lam, c, phi, A = w.lam, w.c, w.phi, w.A
    CA = w.modes(A)
    u = w.solve(2 * w.F(w.modes(A.T) * lam, w.g2).T - 2 * w.F(CA * lam, w.g2) + 2 * w.F(np.outer(c, c * lam), w.g2))
    Cu = w.modes(u)
    B = np.empty((w.k,) * 3)                                                                # B[y,x,z]: y dies first
    for y in range(w.k):
        B[y] = phi @ (w.g[y] * Cu + 2 * lam[:, None] * w.g2[y] * CA) @ phi.T
    u3 = B.transpose(1, 0, 2) + B.transpose(1, 2, 0)                                        # u3[x,y,z], the family of x
    i = np.arange(w.k)
    twin = u3[:, i, i]
    bad = max(abs(u - u.T).max(), abs(u - (twin + twin.T) / 2).max())
    v = np.exp(-2 * q * w.where)
    a, b, d = v[:, None, None] * u3, (v[:, None, None] * u3).transpose(1, 0, 2), (v[:, None, None] * u3).transpose(1, 2, 0)
    S = (a + b + d) / (abs(a) + abs(b) + abs(d))
    tol = max(1e-10, 100 * bad)
    ins = w.inside(cut) if L > 1 else i
    text = f'q={q:.3f} opening {180 * q:.0f} degrees, m={m} L={L} length {length}: controls {bad:.0e}, |A+A^T-1| {abs(A + A.T - 1).max():.0e}'
    for name, X in (('u3', u3), ('S', S)):
        p = np.unravel_index(X.argmin(), X.shape)
        text += f' | smallest {name} {X.min():.3e} at ' + ' '.join(w.place(j) for j in p) + f', wrong signs {(X < -tol).sum()} of {X.size}'
        if len(ins):
            Y = X[np.ix_(ins, ins, ins)]
            text += f', inside {Y.min():.3e} with {(Y < -tol).sum()} wrong of {Y.size}'
    print(text + f' ({time.time() - t0:.0f} s)', flush=True)
    if m == 2 and L == 1:
        print('   control: A(1,2) =', A[0, 1], 'expected', 21 / 52)


def lifetimes(q, m, L, length, cut):
    w = Wedge(q, m, L, length)
    lam, c, phi = w.lam, w.c, w.phi
    W0 = (phi * c) @ (1 / (lam[:, None] + lam[None, :])) @ (phi * (c * lam)).T              # P(T_x > T_z)
    r = q * w.where
    ins = w.inside(cut)
    for beta in ('true', 0.0, 0.5, 0.8, 1.0):
        W = w.A if beta == 'true' else (1 - beta) / 2 + beta * W0
        Q = W * r[:, None] + W.T * r[None, :]                                               # just before a death, survivors x and z
        C = w.modes(Q)
        E = np.array([((phi @ (w.g[y] * C)) * phi).sum(1) for y in range(w.k)])             # E[y,x] = int f_y (P_t x P_t Q)(x,x) dt
        X = w.F(C)
        gain = (X + X.T + (E + E.T) / 2 - Q)[np.ix_(ins, ins)] / q
        p = np.unravel_index(gain.argmin(), gain.shape)
        print(f'lifetimes q={q:.3f} opening {180 * q:.0f} degrees, m={m} L={L} length {length}, beta={beta}: smallest gain / q inside {gain.min():.3e} at '
              f'{w.place(ins[p[0]])} {w.place(ins[p[1]])}, wrong {(gain < -1e-9).sum()} of {gain.size}, largest {gain.max():.3e}, |W0+W0^T-1| {abs(W0 + W0.T - 1).max():.0e}', flush=True)


outward(0.0, 2, 1, 1.0, 0)
outward(0.0, 11, 1, 1.0, 0)
outward(0.0, 41, 1, 1.0, 0)
for q in (1 / 6, 1 / 4, 1 / 3, 1 / 2):
    for m, L in ((4, 30), (6, 40)):
        lifetimes(q, m, L, 12.0, 3.0)
for q in (0.1, 1 / 6, 0.25, 1 / 3, 0.5, 0.75, 1.0, 1.5, 2.0):
    for m, L, length, cut in ((3, 12, 4.0, 1.0), (5, 16, 4.0, 1.0), (5, 24, 8.0, 2.0), (8, 20, 4.0, 1.0)):
        outward(q, m, L, length, cut)
