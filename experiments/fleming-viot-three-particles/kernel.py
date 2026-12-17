"""Three Fleming-Viot particles with equal clocks on a chain of n sites (n odd) between two walls: a sufficient condition for D >= 0.

Notation: L f(x) = r (f(x+1) + f(x-1) - 2 f(x)), G(f,g)(x) = r sum over both neighbours of (f(x+-1)-f(x)) (g(x+-1)-g(x)),
S = survival, f = density of the time of death, P = killed semigroup.  Exact equation on the chain:
  D(x;z) = D0(x;z) + int G(S_x, P_t x P_t (D - D^T))(x,z) dt,   D0(x;z) = int G(S_x, S_x) f_z dt > 0.
So D = D0 + sum over (a,b) of A(x,z;a,b) D(a,b) with a kernel A that is known explicitly.
Let up = max of (sum A^+ D0)/D0 and down = max of (sum A^- D0)/D0.  If up + down <= 1, the set 0 <= D <= D0/(1-up) is mapped into itself,
and if the iteration converges its limit D lies in that set.  The program measures up, down and D/D0.  It proves nothing for the strip.
Check: W = p + (1/2) int P_t x P_t (D - D^T) dt must give W(1,2) = 21/52 for n = 3.
"""
import sys
import numpy as np


def kernel(n):
    d = np.pi / (n + 1)
    r = 0.5 / d ** 2
    j = np.arange(1, n + 1, 2)                       # modes that are even around the middle; all functions here are even
    m = len(j)                                       # sites 1..m are one half of the chain, site m is the middle
    s = np.arange(0, m + 2)
    full = np.sqrt(2 / (n + 1)) * np.sin(np.outer(s, j) * np.pi / (n + 1))
    ph = full[1:m + 1]
    lam = 2 * r * (1 - np.cos(j * np.pi / (n + 1)))
    w = np.full(m, 2.0)
    w[-1] = 1.0                                      # a site and its mirror image count together
    c = w @ ph
    three = 1 / (lam[:, None, None] + lam[None, :, None] + lam[None, None, :])
    right, left = full[2:] - ph, full[:-2] - ph
    D0 = r * sum(np.einsum('xj,xk,zl,j,k,l,jkl->xz', e, e, ph, c, c, c * lam, three, optimize=True) for e in (right, left))
    A = np.empty((m, m, m, m))
    for x in range(m):
        M = r * sum(e[x][:, None] * np.einsum('j,jkl->kl', c * e[x], three) for e in (right, left))
        K = np.einsum('zl,bl,al->zab', ph, ph, ph @ M, optimize=True)
        A[x] = (K - K.transpose(0, 2, 1)) * w[None, :, None] * w[None, None, :]
    return A.reshape(m * m, m * m), D0, ph, lam, c, w


def run(n, table):
    A, D0, ph, lam, c, w = kernel(n)
    m = len(w)
    d0 = D0.reshape(-1)
    up = (np.maximum(A, 0) @ d0 / d0).reshape(m, m)
    down = (np.maximum(-A, 0) @ d0 / d0).reshape(m, m)
    D = d0.copy()
    for it in range(5000):
        new = d0 + A @ D
        e = abs(new / D - 1).max()
        D = new
        if e < 1e-13:
            break
    v = np.ones(m * m)
    B = abs(A)
    for _ in range(300):
        u = B @ v
        rho = u.max()
        v = u / rho
    q = (D / d0).reshape(m, m)
    at = lambda T, i: '%d,%d' % tuple(k + 1 for k in np.unravel_index(i, T.shape))
    print(f'n={n} steps={it} rest={e:.1e}  up={up.max():.4f} at {at(up, up.argmax())}  down={down.max():.4f} at {at(down, down.argmax())}'
          f'  up+down={up.max() + down.max():.4f}  largest sum at one place={(up + down).max():.4f}'
          f'  D/D0 between {q.min():.4f} at {at(q, q.argmin())} and {q.max():.4f} at {at(q, q.argmax())}  radius of |A|={rho:.4f}', flush=True)
    F = D.reshape(m, m)
    p = np.einsum('xj,zl,j,l,jl->xz', ph, ph, c, c * lam, 1 / (lam[:, None] + lam[None, :]), optimize=True)
    h = (ph * w[:, None]).T @ (F - F.T) @ (ph * w[:, None])
    W = p + 0.5 * ph @ (h / (lam[:, None] + lam[None, :])) @ ph.T
    print(f'   W+W^T-1={abs(W + W.T - 1).max():.1e}  W(1,2)={W[0, 1]:.12f}' + (f' expected {21 / 52:.12f}' if n == 3 else ''), flush=True)
    if table:
        k = sorted({0, 1, 2, 4, 8, 16, 32, m // 2, m - 1} & set(range(m)))
        for name, T in (('up', up), ('down', down), ('D/D0', q)):
            print(f'   {name}: rows x, columns z, sites', [i + 1 for i in k])
            for i in k:
                print('     ' + ' '.join(f'{T[i, l]:8.4f}' for l in k), flush=True)


if __name__ == '__main__':
    ns = [int(a) for a in sys.argv[1:]] or [3, 5]
    for n in ns:
        if n % 2 == 0:
            raise SystemExit('n must be odd')
        run(n, n == max(ns))
