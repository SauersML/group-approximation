"""Three Fleming-Viot particles with equal clocks on a chain of n sites between two walls.

W(x,z) = chance that the family of A wins when the third particle has just died and the survivors are A at x and B at z.
Exact equation for the chain (f = density of the time of death, S = survival, P = killed semigroup):
  W(x,z) = 1/2 int S_x^2 f_z dt + int (f_x + f_z) (P_t x P_t W)(x,z) dt
Questions: is W concave in x (largest L_xW at most 0)?  Is kappa(z) = slope at the wall of w_1(x; z,z) convex?
Checks: n = 3 must give W(1,2) = 21/52, solved by hand; W(x,z) + W(z,x) = 1.
"""
import sys
import numpy as np


def run(n):
    d = np.pi / (n + 1)
    r = 0.5 / d ** 2
    j = np.arange(1, n + 1)
    phi = np.sqrt(2 / (n + 1)) * np.sin(np.outer(j, j) * np.pi / (n + 1))   # phi[site, mode], symmetric
    lam = 2 * r * (1 - np.cos(j * np.pi / (n + 1)))
    c = phi.sum(0)
    three = 1 / (lam[:, None, None] + lam[None, :, None] + lam[None, None, :])
    g = np.einsum('xj,j,jkl->xkl', phi, c * lam, three, optimize=True)      # int f_x e^{-(lam_k+lam_l)t} dt
    first = 0.5 * np.einsum('xj,xk,zl,j,k,l,jkl->xz', phi, phi, phi, c, c, c * lam, three, optimize=True)

    def parts(W):
        h = phi.T @ W @ phi
        a = np.einsum('xkl,xk,kl->xl', g, phi, h, optimize=True) @ phi.T    # int f_x PPW
        b = phi @ np.einsum('zkl,zl,kl->kz', g, phi, h, optimize=True)      # int f_z PPW = w_1(x;z,z)/2
        return a, b
    W = np.full((n, n), 0.5)
    for it in range(20000):
        a, b = parts(W)
        new = first + a + b
        e = abs(new - W).max()
        W = new
        if e < 1e-14:
            break
    a, b = parts(W)
    big = np.zeros((n + 2, n))
    big[1:-1] = W                                                           # W = 0 at both walls in x
    lap = r * (big[2:] - 2 * big[1:-1] + big[:-2])
    i = np.unravel_index(lap.argmax(), lap.shape)
    k = 2 * b[0] / d                                                        # kappa(z), up to the grid
    kk = (k[2:] - 2 * k[1:-1] + k[:-2]) / d ** 2
    print(f'n={n} steps={it} rest={e:.1e} sum-1={abs(W + W.T - 1).max():.1e} largest L_xW={lap.max():.5f} at sites {i[0]+1},{i[1]+1}'
          f' middle={lap[n//2, n//2]:.5f} smallest kappa\'\'={kk.min():.5f} at {kk.argmin()+2}', flush=True)
    # W = B + R(G): p = P(T_x > T_z), G = W - p, R(G) = int (f_x + f_z) PPG dt, B = first + R(p)
    p = np.einsum('xj,zl,j,l,jl->xz', phi, phi, c, c * lam, 1 / (lam[:, None] + lam[None, :]), optimize=True)

    def second(V):
        v = np.zeros((n + 2, n))
        v[1:-1] = V
        return r * (v[2:] - 2 * v[1:-1] + v[:-2])
    q = sum(parts(W - p))
    main, corr = second(W - q), second(q)
    ratio = corr / -main
    m = np.unravel_index(ratio.argmax(), ratio.shape)
    print(f'   main part of L_xW: largest {main.max():.5f}; correction / |main part|: largest {ratio.max():.4f} at sites {m[0]+1},{m[1]+1};'
          f' max |W-p|={abs(W - p).max():.5f}', flush=True)
    # D(x;z) = d_1 d_2 w_3 at (x,x;z), w_3 = chance of the one at z against rivals at a and b; central differences.
    # A rival at the wall is reborn at once: w_3(wall,b;z) = V(b,z) = 1 - W(b,z), and w_3(wall,wall;z) = 1.
    def diagonal(V):
        h3 = phi.T @ V @ phi
        k3 = np.einsum('akl,kl,zl->akz', g, h3, phi, optimize=True)
        half = np.einsum('akz,bk->abz', k3, phi, optimize=True)
        w3 = np.ones((n + 2, n + 2, n))
        w3[1:-1, 1:-1] = half + half.transpose(1, 0, 2)
        for e0 in (0, n + 1):
            w3[e0, 1:-1] = V
            w3[1:-1, e0] = V
        i3 = np.arange(1, n + 1)
        return (w3[i3 + 1, i3 + 1] - w3[i3 + 1, i3 - 1] - w3[i3 - 1, i3 + 1] + w3[i3 - 1, i3 - 1]) / (4 * d ** 2)
    B = W - q
    for la in (0.25, 0.5, 0.75, 1.0):
        U = B.copy()
        for _ in range(20000):
            new = B + la * sum(parts(U - p))
            e = abs(new - U).max()
            U = new
            if e < 1e-14:
                break
        D, lu = diagonal(1 - U), second(U)
        i0 = np.unravel_index(D.argmin(), D.shape)
        far = D[1:-1, 1:-1] if n > 4 else D
        j0 = np.unravel_index(lu.argmax(), lu.shape)
        print(f'   lambda={la}: smallest D={D.min():.6f} at sites {i0[0]+1},{i0[1]+1}; not next to a wall {far.min():.6f};'
              f' number of negative D {int((D < -1e-9).sum())} of {n*n}; largest L_xW_lambda={lu.max():.5f} at {j0[0]+1},{j0[1]+1}', flush=True)
    print(f'   check: |W_1 - W|={abs(U - W).max():.1e}', flush=True)
    if n == 3:
        print('   W(1,2) =', W[0, 1], 'expected', 21 / 52)


for n in [int(s) for s in sys.argv[1:]] or [3, 5, 9, 15, 21, 29, 37, 51, 75, 101]:
    run(n)
