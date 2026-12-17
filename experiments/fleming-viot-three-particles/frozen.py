"""Three Fleming-Viot particles on an interval: how strictly does a slower family win at least as often?

The clock of family i runs at the rate exp(-2 b_i).  w_l = chance that family l wins.  At b = 0, for all states of three particles:
  first  = sum over i of d w_i / d b_i,
  second = the largest | d^2 w_l / d b_i^2 | over all i and l,
  ratio  = first / second.
If the ratio stays away from 0, also next to the walls, then narrow wedges are within reach: the first number is the drift of sum_l w_l log r_l at equal radii
(first order in the differences of log r), the second one measures what differences of log r can spoil.
One particle: |angle| as a chain on m sites, killed at one end, reflected at the other; the sites may get denser towards the wall.  Each w is solved exactly for
clocks at b = -h, 0, h (h = 0.02), and the derivatives are differences.
Controls: for 2 equal steps the smallest d w_1 / d b_1 is 0.5722 at (1;2,2), as in outward.py; the chances add up to 1.
Floating point.  Tests on grids, not proofs.
Run: python3 frozen.py
"""
import time
import numpy as np

H = 0.02


def chain(x):
    """x = distances of the sites from the wall, the last one is the middle (pi/2)."""
    m = len(x)
    lower = np.diff(np.concatenate([[0.0], x]))
    upper = np.append(lower[1:], lower[-1])
    down, up = 1 / (lower * (lower + upper)), 1 / (upper * (lower + upper))
    down[-1], up[-1] = 1 / lower[-1] ** 2, 0.0
    size = (lower + upper) / 2
    size[-1] = lower[-1] / 2                                                          # reversible for these weights
    s = np.sqrt(size)
    G = np.diag(down + up)
    for i in range(m - 1):
        G[i, i + 1] = -s[i] * up[i] / s[i + 1]
        G[i + 1, i] = -s[i + 1] * down[i + 1] / s[i]
    assert abs(G - G.T).max() < 1e-9 * abs(G).max()
    lam, O = np.linalg.eigh((G + G.T) / 2)
    return lam, O / s[:, None], O * s[:, None]


def race(lam, phi, dual, q, first=None):
    """Family 1 has clock q, the others clock 1.  Returns (A, w_1, w_2): A(x,z) = chance of x (clock q) against z after a death; w[x,y,z] with family 1 at x."""
    c = dual.sum(0)
    l1, l2, l3 = lam[:, None, None], lam[None, :, None], lam[None, None, :]
    over = lambda rate, den: np.tensordot(phi * (c * rate), 1 / den, axes=(1, 0))
    gx = over(q * lam, q * l1 + q * l2 + l3)                                          # x dies, survivors: x (clock q), z
    gz = over(lam, l1 + q * l2 + l3)                                                  # a particle of clock 1 dies, survivors: x (clock q), another one
    gs = over(lam, l1 + q * l2 + q * l3)                                              # z dies, survivors: x, x
    gy = over(q * lam, q * l1 + l2 + l3)                                              # the only x dies, survivors of clock 1
    pc = phi * c
    A = src = 0.5 * np.einsum('zjl,xj,xl->xz', gs, pc, pc, optimize=True)
    for it in range(300):
        C = dual.T @ A @ dual
        new = src + np.einsum('xjl,xj,zl,jl->xz', gx, phi, phi, C, optimize=True) + np.einsum('zjl,xj,zl,jl->xz', gz, phi, phi, C, optimize=True)
        err = abs(new - A).max()
        A = new
        if err < 2e-16:
            break
    base = A if first is None else first
    move = lambda g, F: np.einsum('djl,aj,bl,jl->dab', g, phi, phi, dual.T @ F @ dual, optimize=True)
    B1, B2, B3 = move(gz, A), move(gz, 1 - A), move(gy, base)
    w1 = B1.transpose(1, 0, 2) + B1.transpose(1, 2, 0)                                # y dies or z dies
    w2 = B3 + B2.transpose(1, 2, 0)                                                   # x dies: y against z; z dies: y against x
    return A, w1, w2


def run(name, x):
    t0 = time.time()
    lam, phi, dual = chain(x)
    A0, a0, b0 = race(lam, phi, dual, 1.0)
    _, ap, bp = race(lam, phi, dual, np.exp(-2 * H), A0)
    _, am, bm = race(lam, phi, dual, np.exp(2 * H), A0)
    turn = lambda X: (X, X.transpose(1, 0, 2), X.transpose(1, 2, 0))                  # the moved family at x, at y, at z
    total = sum(turn(a0))
    one = (ap - am) / (2 * H)
    s1, s2 = (ap - 2 * a0 + am) / H ** 2, (bp - 2 * b0 + bm) / H ** 2
    two = np.maximum(np.maximum(abs(s1), abs(s2)), abs(s1 + s2))
    first, second = sum(turn(one)), np.maximum.reduce(turn(two))
    ratio = first / second
    m = len(x)
    y = x / np.pi
    print(f'{name}, {m} sites, first site at {y[0]:.2e} of the width: |A+A^T-1| {abs(A0 + A0.T - 1).max():.0e}, |sum of chances - 1| {abs(total - 1).max():.0e}, '
          f'|w_1+w_2+w_3-1| {abs(ap + bp + bp.transpose(0, 2, 1) - 1).max():.0e}')
    at = lambda X, how: tuple(float('%.3g' % y[i]) for i in np.unravel_index(getattr(X, how)(), X.shape))
    print(f'   smallest d w_1/d b_1 {one.min():.4e} at {at(one, "argmin")}; smallest first {first.min():.4e} at {at(first, "argmin")}; '
          f'largest second {second.max():.4e}; smallest ratio {ratio.min():.4f} at {at(ratio, "argmin")}')
    near, mid = np.flatnonzero(y < 0.02), np.flatnonzero(y > 0.1)
    if len(near) and len(mid):
        for text, sets in (('all three within 0.02 of the wall', (near, near, near)), ('two within 0.02, one beyond 0.1', (near, near, mid)), ('one within 0.02, two beyond 0.1', (near, mid, mid)),
                           ('all beyond 0.1', (mid, mid, mid))):
            i = np.ix_(*sets)
            print(f'   {text}: first {first[i].min():.3e} to {first[i].max():.3e}, second {second[i].min():.3e} to {second[i].max():.3e}, smallest ratio {ratio[i].min():.4f}')
        for text, i in (('x = first site, y = z = middle', (0, m - 1, m - 1)), ('x = y = first site, z = middle', (0, 0, m - 1)), ('all at the first site', (0, 0, 0)), ('all in the middle', (m - 1, m - 1, m - 1))):
            print(f'   {text}: first {first[i]:.4e}, second {second[i]:.4e}, ratio {ratio[i]:.4f}')
    print(f'   ({time.time() - t0:.0f} s)', flush=True)


for m in (2, 5, 11, 21, 41):
    run('equal steps', np.arange(1, m + 1) * np.pi / (2 * m))
for m, a in ((20, 4.0), (40, 4.0), (40, 7.0), (80, 7.0), (80, 10.0), (120, 10.0)):
    run(f'steps growing by the factor {np.exp(a / m):.3f}', np.pi / 2 * np.expm1(a * np.arange(1, m + 1) / m) / np.expm1(a))
