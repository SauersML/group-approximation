"""Looks for an explicit upper bound for D (see kernel.py), on the chain and on the half-line.

D = D0 + A D.  If a function phi and a number c in [0,1) satisfy at every place
  (1) D0 + A^+ phi - c A^- D0 <= phi      and      (2) A^- phi - c A^+ D0 <= (1 - c) D0,
then the set c D0 <= D <= phi is mapped into itself, so D >= c D0 >= 0 as soon as the iteration converges to D.
Tried here: phi = a D0 + b psi.  With x, z = distance from the nearer wall, psi = sin z / (sin x (sin^2 x + sin^2 z)) on the chain, times cos^2 x in
the second variant, and psi = z / (x (x^2 + z^2)) on the half-line.  Printed for each: the largest left side / right side of (1) and (2).
First, without any guess: phi* = solution of phi = D0 + A^+ phi, and the largest A^- phi* / D0; below 1 means that some phi exists for c = 0.
"""
import sys
import numpy as np
from kernel import kernel

CS = (0.0, 0.3, 0.5, 0.6)
AB = [(a, b) for a in (0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5) for b in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0, 1.3)]


def scan(name, d0, psi, pd, md, pp, mp, where):
    """pd = A^+ D0, md = A^- D0, pp = A^+ psi, mp = A^- psi, all as flat arrays."""
    best = []
    for c in CS:
        for a, b in AB:
            phi = a * d0 + b * psi
            one = (d0 + a * pd + b * pp - c * md) / phi
            two = (a * md + b * mp - c * pd) / ((1 - c) * d0)
            best.append((max(one.max(), two.max()), c, a, b, one.max(), where(one.argmax()), two.max(), where(two.argmax())))
    best.sort()
    for v, c, a, b, o, wo, t, wt in best[:4]:
        print(f'   {name}: worst {v:.4f} for c={c} a={a} b={b}: (1) {o:.4f} at {wo}, (2) {t:.4f} at {wt}', flush=True)


def chain(n):
    A, D0, ph, lam, c, w = kernel(n)
    m = len(w)
    d0 = D0.reshape(-1)
    plus, minus = np.maximum(A, 0), np.maximum(-A, 0)
    phi = d0.copy()
    for it in range(5000):
        new = d0 + plus @ phi
        e = abs(new / phi - 1).max()
        phi = new
        if e < 1e-12 or not np.isfinite(e):
            break
    q = minus @ phi / d0
    where = lambda i: '%d,%d' % (i // m + 1, i % m + 1)
    print(f'n={n} steps={it} rest={e:.1e} largest A^- phi* / D0 = {q.max():.4f} at {where(q.argmax())}; phi*/D0 up to {(phi / d0).max():.3f}', flush=True)
    s = np.sin(np.arange(1, m + 1) * np.pi / (n + 1))
    psi = s[None, :] / (s[:, None] * (s[:, None] ** 2 + s[None, :] ** 2))
    for name, f in (('psi', psi), ('psi cos^2', psi * (1 - s[:, None] ** 2 + 1e-9))):
        f = f.reshape(-1)
        scan(name, d0, f, plus @ d0, minus @ d0, plus @ f, minus @ f, where)
    ratio = (phi / d0).reshape(m, m)
    k = sorted({0, 1, 3, 7, 15, m // 2, m - 1} & set(range(m)))
    print('   phi*/psi: rows x, columns z, sites', [i + 1 for i in k])
    for i in k:
        print('     ' + ' '.join(f'{ratio[i, l] * D0[i, l] / psi[i, l]:8.4f}' for l in k), flush=True)


def d0(x, z):
    return 2 * z / (np.pi * (2 * x * x + z * z) ** 1.5)


def psi(x, z):
    return z / (x * (x * x + z * z))


def k(x, z, a, b):
    t = 0
    for e in (1, -1):
        for s in (1, -1):
            t = t + s * (a - e * x) * (x * x + (x - e * a) ** 2 + (z - s * b) ** 2) ** -1.5
    return t / np.pi


def half(m):
    u = (np.arange(m) + 0.5) / m
    R = (u / (1 - u))[:, None]
    g = (u * np.pi / 2)[None, :]
    a, b = R * np.cos(g), R * np.sin(g)
    area = R / (1 - u[:, None]) ** 2 / m * (np.pi / 2 / m)
    fd, fp = d0(a, b) * area, psi(a, b) * area
    degs = [2, 3, 5, 8, 12, 16, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 84, 87, 89, 89.8]
    rows = []
    for deg in degs:
        x, z = np.cos(np.radians(deg)), np.sin(np.radians(deg))
        v = k(x, z, a, b) - k(x, z, b, a)
        p, q = np.maximum(v, 0), np.maximum(-v, 0)
        rows.append((d0(x, z), psi(x, z), (p * fd).sum(), (q * fd).sum(), (p * fp).sum(), (q * fp).sum()))
        r = rows[-1]
        print(f'half-line grid {m} angle {deg:5.1f} x/z={x / z:8.3f}  A+D0/D0={r[2] / r[0]:.4f} A-D0/D0={r[3] / r[0]:.4f} A+psi/psi={r[4] / r[1]:.4f} A-psi/D0={r[5] / r[0]:.4f}'
              f' D0/psi={r[0] / r[1]:.4f}', flush=True)
    r = np.array(rows).T
    scan(f'half-line grid {m}', r[0], r[1], r[2], r[3], r[4], r[5], lambda i: f'angle {degs[i]}')


for m in (1500, 3000):
    half(m)
for n in [int(a) for a in sys.argv[1:]] or [3, 5, 9]:
    chain(n)
