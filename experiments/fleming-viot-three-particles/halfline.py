"""Three Fleming-Viot particles on the half-line: the true chance A_h, and the only weight function phi that can be right next to a wall.

A_h(c) = chance that the line at x wins when a third particle has just died and the survivors are at x and z, c = x/z.  It solves
  A_h(c) = source(c) + int_0^(pi/2) k(c,t) A_h(t) dt,   A_h(t) = A_h(c') with c' = cot t,
  source(c) = (1/pi) arctan( c^2 / sqrt(2 c^2 + 1) ),
  k(c,t) = sum over signs s, s' of (s s' / 2 pi) [ 1 / (sqrt(c^2+2) - a) + c / (sqrt(2c^2+1) - a) ],   a = s c cos t + s' sin t.
Wanted: phi with E phi(T_x / T_z) = A_h(x/z) for two independent lifetimes on the half-line.  This forces phi(y^2) = Re A_h(i y), and the equation
gives A_h(i y) from the real solution, since k and the source are explicit in c.
Questions: is phi increasing, with values in [0,1]?  Checks: A_h(c) + A_h(1/c) = 1; phi(s) + phi(1/s) = 1; the mean of phi gives A_h back; two step sizes.
Floating point.  A calculation, not a proof.
Run: python3 halfline.py
"""
import numpy as np


def kernel(c, u):
    """k(c,t) dt/du for t = arctan(exp(-u)); c real or complex, one row for each c."""
    co, si = 1 / np.sqrt(1 + np.exp(-2 * u)), 1 / np.sqrt(1 + np.exp(2 * u))
    c = c[:, None]
    b1, b2 = np.sqrt(c * c + 2), np.sqrt(2 * c * c + 1)
    out = 0
    for s in (1, -1):
        for s2 in (1, -1):
            a = s * c * co + s2 * si
            gap = (s * c * si - s2 * co) ** 2                                                     # b1^2 - a^2 = gap + 1, b2^2 - a^2 = gap + c^2
            out = out + s * s2 * (inverse(b1, a, gap + 1) + c * inverse(b2, a, gap + c * c))
    return out / (2 * np.pi) / (2 * np.cosh(u))


def inverse(b, a, square):
    """1/(b-a), written as (b+a)/(b^2-a^2) where b and a are nearly equal, so that no digits are lost."""
    return np.where((np.conj(b) * a).real > 0, (b + a) / square, 1 / np.where((np.conj(b) * a).real > 0, 1, b - a))


def source(c):
    return np.arctan(c * c / np.sqrt(2 * c * c + 1)) / np.pi


def solve(step, end=24.0):
    n = int(round(end / step))
    u = step * np.arange(-n, n + 1)
    c = np.exp(u)
    A = np.linalg.solve(np.eye(len(u)) - step * kernel(c, u), source(c))
    y = np.exp(u) * np.exp(1j * (np.pi / 2 - 1e-10))
    phi = (source(y) + step * (kernel(y, u) @ A)).real
    phi[n] = 0.5                                                                                 # y = 1 is the only singular point; there phi = 1/2 by symmetry
    return u, A, phi


keep = {}
for step in (0.04, 0.02, 0.01):
    u, A, phi = solve(step)
    keep[step] = (u, A, phi)
    far = abs(u) > 0.1
    weight = step / np.pi / np.cosh(u)
    mid = np.flatnonzero(abs(u) < 8)
    n = len(u) // 2
    back = np.array([(weight * np.interp(u + u[i], u, phi, left=0.0, right=1.0)).sum() for i in mid])
    print(f'step {step}: |A(c)+A(1/c)-1| {abs(A + A[::-1] - 1).max():.1e}, |phi(s)+phi(1/s)-1| for |log s| > 0.2 {abs(phi + phi[::-1] - 1)[far].max():.1e}, '
          f'mean of phi against A: {abs(back - A[mid]).max():.1e}')
    d = np.diff(phi)
    use = far[1:] & far[:-1]
    print(f'   phi for |log s| > 0.2: smallest {phi[far].min():.6f}, largest {phi[far].max():.6f}, smallest increase per step {d[use].min():.2e} at log s = {2 * u[:-1][use][d[use].argmin()]:.2f}, '
          f'decreasing steps {(d[use] < -1e-10).sum()} of {use.sum()}')
u, A, phi = keep[0.01]
v = keep[0.02]
print('largest difference between steps 0.02 and 0.01: A %.1e, phi (|log s| > 0.2) %.1e' % (abs(A[::2] - v[1]).max(), abs(phi[::2] - v[2])[abs(v[0]) > 0.1].max()))
print('   c = x/z       A_h(c)     A_h/(c log(1/c))')
for x in (-10, -8, -6, -4, -3, -2, -1.5, -1, -0.5, -0.2, 0):
    i = int(round((x + 24) / 0.01))
    print(f'   {np.exp(x):.3e}  {A[i]:.8f}  {A[i] / (np.exp(x) * max(-x, 1e-9)):.5f}')
print('   s = ratio of lifetimes   phi(s)     phi/sqrt(s)')
for x in (-10, -8, -6, -4, -3, -2, -1.5, -1, -0.7, -0.5, -0.35, -0.3, -0.25, -0.2, -0.15, -0.1, -0.05, -0.02, 0, 0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 1, 2):
    i = int(round((x + 24) / 0.01))
    print(f'   {np.exp(2 * x):.3e}  {phi[i]:.8f}  {phi[i] / np.exp(x):.5f}')
