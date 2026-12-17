"""Three Fleming-Viot particles in a narrow wedge: the smallest rho with T' Phi <= rho Phi for a given positive function Phi.

T' H(x,z) = int [ f_z(t) (P_t x P_t H)(x,z) + f_x(t) (P_t x P_t H)(z,x) ] dt is the positive operator in H = T' H - D/2, H = L_x A.
If D >= 0, T' Phi <= rho Phi with rho < 1 and H^+ <= C Phi, then H <= 0.  All functions Phi tried here are symmetric in x and z.
1. Chain of n sites between two walls, x and z = angles, cos = 0 at the walls:  Phi = (cos^2 x + cos^2 z)^(-p),  p = 0, 1/2, 1, 5/4, 3/2.
2. Half-line, x and z = distances from the wall, Phi = (x^2 + z^2)^(-p), from the closed kernel
     int f_x(t) p_t(x,a) p_t(z,b) dt = (x / 2 pi) sum over e, s = +-1 of e s (x^2 + (x - e a)^2 + (z - s b)^2)^(-3/2),
   midpoint rule in polar coordinates on two grids; the ratio depends only on x/z and is symmetric.
Floating point.  Numbers for a proof, not a proof.   Run: python3 supersolution.py 9 21 41 61 81 101
"""
import sys
import numpy as np

POWERS = (0.0, 0.5, 1.0, 1.25, 1.5)


def chain(n):
    d = np.pi / (n + 1)
    r = 0.5 / d ** 2
    j = np.arange(1, n + 1)
    phi = np.sqrt(2 / (n + 1)) * np.sin(np.outer(j, j) * np.pi / (n + 1))
    lam = 2 * r * (1 - np.cos(j * np.pi / (n + 1)))
    c = phi.sum(0)
    three = 1 / (lam[:, None, None] + lam[None, :, None] + lam[None, None, :])
    g = np.einsum('xj,j,jkl->xkl', phi, c * lam, three, optimize=True)                    # int f_x exp(-(lam_k + lam_l) t) dt
    s = np.sin(j * d)                                                                      # cos of the angle
    for p in POWERS:
        F = (s[:, None] ** 2 + s[None, :] ** 2) ** -p
        h = phi.T @ F @ phi
        a = np.einsum('xkl,xk,kl->xl', g, phi, h, optimize=True) @ phi.T                   # int f_x P_t x P_t F (x,z) dt
        q = (a + a.T) / F
        i = np.unravel_index(q.argmax(), q.shape)
        print(f'n={n} p={p}: rho = {q.max():.5f} at sites {i[0] + 1},{i[1] + 1}; middle {q[n // 2, n // 2]:.5f}, corner {q[0, 0]:.5f}, (1,middle) {q[0, n // 2]:.5f}', flush=True)


def half(m):
    u = (np.arange(m) + 0.5) / m
    R = (u / (1 - u))[:, None]
    g = (u * np.pi / 2)[None, :]
    a, b = R * np.cos(g), R * np.sin(g)
    area = R / (1 - u[:, None]) ** 2 / m * (np.pi / 2 / m)

    def k(x, z, a, b):
        return x / (2 * np.pi) * sum(e * s * (x * x + (x - e * a) ** 2 + (z - s * b) ** 2) ** -1.5 for e in (1, -1) for s in (1, -1))
    for p in POWERS:
        out = []
        for deg in (45, 40, 35, 30, 25, 20, 15, 10, 6, 3, 1.5):
            x, z = np.cos(np.radians(deg)), np.sin(np.radians(deg))
            v = (k(x, z, a, b) + k(z, x, b, a)) * (a * a + b * b) ** -p * area
            out.append((deg, v.sum() * (x * x + z * z) ** p))
        print(f'half-line grid {m} p={p}: ' + '  '.join(f'{deg}:{v:.5f}' for deg, v in out), flush=True)


for m in (1500, 3000):
    half(m)
for n in [int(q) for q in sys.argv[1:]] or [9, 21]:
    chain(n)
