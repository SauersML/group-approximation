"""Finite check used in the proof of op-squarepeg-odd-spiral-has-no-square.

mu = 1+5i/12, nu = (-4+3i)/5, E_k = [mu^k, mu^(k+1)].  The script goes through all ways to place the four corners of a
square on the edges E_k, nu E_k with -M <= k <= 0, at least one of them on an edge of index 0, in ANY order along the curve,
and reports the squares found.  Pure integer arithmetic, nothing is rounded.
Same method as spiral_germ_exact.py, part A1.  Usage: python3 spiral_all_orders.py [M]   (default 56, about ten seconds)
"""
import sys, itertools
M = int(sys.argv[1]) if len(sys.argv) > 1 else 56

tried = 0

def mul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def sub(a, b): return (a[0]-b[0], a[1]-b[1])
def cr(a, b): return a[0]*b[1]-a[1]*b[0]
def dot(a, b): return a[0]*b[0]+a[1]*b[1]
def div(w, n):
    assert w[0] % n == 0 and w[1] % n == 0
    return (w[0]//n, w[1]//n)
def five(z): return (5*z[0], 5*z[1])           # 5*z
def nu5(z): return mul(z, (-4, 3))             # 5*nu*z

def inward():
    """S and v[k] = S*mu^(-k) for k = -1..M;  1/mu = 12(12-5i)/169"""
    S = 12*169**M; v = {0: (S, 0)}
    for k in range(1, M+1): v[k] = div(mul(v[k-1], (144, -60)), 169)
    v[-1] = div(mul(v[0], (12, 5)), 12)
    return S, v

def squares(E, tuples):
    """E: edges (P, D), points P+tD, 0<=t<=1, in the order of the curve.  Returns all squares z0 z1 z2 z3 in this order
    round the square with z_j on E[tuple[j]], in any order along the curve, as (tuple, orientation, parameters as fractions
    num/den); parameters None if the linear system is degenerate.  Solutions with z0 = z2 (one point) are left out."""
    out = []
    global tried
    for I in tuples:
        tried += 2
        (P0, a), (P1, c), (P2, b), (P3, d) = (E[i] for i in I)
        for o in (1, -1):
            f = lambda z: (z[0]-o*z[1], z[1]+o*z[0])        # (1+oi)z
            h = lambda z: (z[0]+o*z[1], z[1]-o*z[0])        # (1-oi)z
            # 2 z1 = (1+oi) z0 + (1-oi) z2 = K + 2 P1 + A t0 + B t2,   2 z3 = (1-oi) z0 + (1+oi) z2 = L + 2 P3 + C t0 + D t2
            A, B, p, q = f(a), h(b), f(P0), h(P2); K = (p[0]+q[0]-2*P1[0], p[1]+q[1]-2*P1[1])
            m11, m12, r1 = cr(c, A), cr(c, B), -cr(c, K)
            if r1 < min(0, m11)+min(0, m12) or r1 > max(0, m11)+max(0, m12): continue
            C, D, p, q = h(a), f(b), h(P0), f(P2); L = (p[0]+q[0]-2*P3[0], p[1]+q[1]-2*P3[1])
            m21, m22, r2 = cr(d, C), cr(d, D), -cr(d, L)
            if r2 < min(0, m21)+min(0, m22) or r2 > max(0, m21)+max(0, m22): continue
            det = m11*m22-m12*m21; t0 = r1*m22-m12*r2; t2 = m11*r2-r1*m21
            if det == 0:
                if t0 == 0 and t2 == 0: out.append((I, o, None))
                continue
            if det < 0: det, t0, t2 = -det, -t0, -t2
            if not (0 <= t0 <= det and 0 <= t2 <= det): continue
            t1 = dot((K[0]*det+A[0]*t0+B[0]*t2, K[1]*det+A[1]*t0+B[1]*t2), c); n1 = 2*det*dot(c, c)
            t3 = dot((L[0]*det+C[0]*t0+D[0]*t2, L[1]*det+C[1]*t0+D[1]*t2), d); n3 = 2*det*dot(d, d)
            if not (0 <= t1 <= n1 and 0 <= t3 <= n3): continue
            T = [(t0, det), (t1, n1), (t2, det), (t3, n3)]
            if P0[0]*det+a[0]*t0 == P2[0]*det+b[0]*t2 and P0[1]*det+a[1]*t0 == P2[1]*det+b[1]*t2: continue      # z0 = z2
            out.append((I, o, T))
    return out

S, v = inward()
E = [(five(v[k]), sub(five(v[k+1]), five(v[k]))) for k in range(-1, M)]             # E_0, E_-1, ..., E_-M inwards
E += [(nu5(v[k+1]), sub(nu5(v[k]), nu5(v[k+1]))) for k in range(M-1, -2, -1)]        # nu E_-M, ..., nu E_0 outwards
n = len(E)
def outer():
    for t in itertools.combinations_with_replacement(range(n), 3): yield (0,)+t
    for t in itertools.combinations_with_replacement(range(1, n), 3): yield t+(n-1,)
def matchings():
    for i, j, k, l in outer():
        if i == k or j == l: continue                    # three corners of a square are not on one line
        yield (i, j, k, l)                               # opposite to the first: the third, the second, the fourth
        yield (i, k, j, l)
        yield (i, j, l, k)
A1 = squares(E, matchings())
print('edges', n, ' placements times orientations', tried, ' squares found', len(A1))
assert not A1
print('check passed')
