"""Referee's own finite check (rev13), written from the statement only.
Method: turn the square counterclockwise and start at a corner on an index-0 edge.  z0 = A+u(A'-A), z1 = B+v(B'-B), (u,v) in the
unit box; z2 = z1+i(z1-z0), z3 = z0+i(z1-z0).  "z2 on edge g" / "z3 on edge h" are four exact half planes in (u,v) each.
The box is clipped by them with exact fractions (Sutherland-Hodgman, closed half planes, so points and segments survive).
No determinant, no early rejection, no special treatment of equal edges.  O(n^2) clips instead of O(n^3) systems."""
import sys
from fractions import Fraction as F

def cmul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def spiral(M, mu, nu):
    """edges as (P,Q,label), exact fractions scaled to integers"""
    im = (mu[0]/(mu[0]**2+mu[1]**2), -mu[1]/(mu[0]**2+mu[1]**2))
    p = {0: (F(1), F(0)), 1: mu}
    for k in range(0, -M-1, -1): p[k-1] = cmul(p[k], im)
    E = [(p[k], p[k+1], ('E', k)) for k in range(0, -M-1, -1)]
    E += [(cmul(nu, p[k]), cmul(nu, p[k+1]), ('N', k)) for k in range(-M, 1)]
    return E

def scale(E):
    from math import lcm
    den = 1
    for P, Q, _ in E:
        for x in P+Q: den = lcm(den, F(x).denominator)
    I = lambda P: (int(P[0]*den), int(P[1]*den))
    return den, [(I(P), I(Q), l) for P, Q, l in E]

def clip(poly, h):
    """poly: list of (u,v); keep a*u+b*v+c >= 0"""
    a, b, c = h
    val = [a*u+b*v+c for u, v in poly]
    if all(x >= 0 for x in val): return poly
    if all(x < 0 for x in val): return []
    out = []
    n = len(poly)
    for i in range(n):
        p, q, x, y = poly[i-1], poly[i], val[i-1], val[i]
        if (x < 0 < y) or (y < 0 < x):
            t = F(x, 1)/(x-y)
            out.append((p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1])))
        if y >= 0: out.append(q)
    res = []
    for p in out:
        if p not in res: res.append(p)
    return res

def halfplanes(z, seg):
    """z = (const, du, dv) affine complex; conditions z in closed segment seg"""
    (P, Q, _) = seg; dx, dy = Q[0]-P[0], Q[1]-P[1]
    c, a, b = z; cx, cy = c[0]-P[0], c[1]-P[1]
    cro = (dx*a[1]-dy*a[0], dx*b[1]-dy*b[0], dx*cy-dy*cx)
    do = (dx*a[0]+dy*a[1], dx*b[0]+dy*b[1], dx*cx+dy*cy)
    n = dx*dx+dy*dy
    return [cro, tuple(-x for x in cro), do, (-do[0], -do[1], n-do[2])]

def run(E, first, want=None):
    """all squares, counterclockwise, with z0 on an edge whose position is in `first`"""
    BOX = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    found = []; stats = dict(pairs=0, clips=0, z2sets=0, z3sets=0, joint=0, trivial=0)
    for i in first:
        A, A1, _ = E[i]; a = (A1[0]-A[0], A1[1]-A[1])
        for j in range(len(E)):
            stats['pairs'] += 1
            B, B1, _ = E[j]; b = (B1[0]-B[0], B1[1]-B[1])
            # w = z1-z0 = (B-A) - u a + v b ;  i*w
            W = ((B[0]-A[0], B[1]-A[1]), (-a[0], -a[1]), b)
            iW = tuple((-y, x) for x, y in W)
            z2 = ((B[0]+iW[0][0], B[1]+iW[0][1]), iW[1], (b[0]+iW[2][0], b[1]+iW[2][1]))
            z3 = ((A[0]+iW[0][0], A[1]+iW[0][1]), (a[0]+iW[1][0], a[1]+iW[1][1]), iW[2])
            S2, S3 = [], []
            for g in range(len(E)):
                for z, S in ((z2, S2), (z3, S3)):
                    stats['clips'] += 1
                    H = halfplanes(z, E[g]); p = BOX
                    for h in H:
                        p = clip(p, h)
                        if not p: break
                    if p: S.append((g, p, H))
            stats['z2sets'] += len(S2); stats['z3sets'] += len(S3)
            for g, p, _ in S2:
                for l, _, H in S3:
                    r = p
                    for h in H:
                        r = clip(r, h)
                        if not r: break
                    if not r: continue
                    stats['joint'] += 1
                    ev = lambda z, u, v: (z[0][0]+z[1][0]*u+z[2][0]*v, z[0][1]+z[1][1]*u+z[2][1]*v)
                    real = [(u, v) for u, v in r if ev(W, u, v) != (0, 0)]
                    if not real: stats['trivial'] += 1; continue
                    for u, v in real:
                        z0 = (A[0]+u*a[0], A[1]+u*a[1]); z1 = (B[0]+v*b[0], B[1]+v*b[1])
                        found.append(((i, j, g, l), len(r), (z0, z1, ev(z2, u, v), ev(z3, u, v))))
    return found, stats

if __name__ == '__main__':
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 56
    mu, nu = (F(1), F(5, 12)), (F(-4, 5), F(3, 5))
    if len(sys.argv) > 2: nu = (F(sys.argv[2]), F(sys.argv[3]))
    den, E = scale(spiral(M, mu, nu))
    n = len(E); first = [i for i in range(n) if E[i][2][1] == 0]
    assert len(first) == 2 and n == 2*(M+1)
    found, st = run(E, first)
    print('M', M, 'edges', n, 'start edges', [E[i][2] for i in first], st, 'SQUARES', len(found))
    for idx, k, z in found[:12]:
        print([E[q][2] for q in idx], k, [(round(float(F(x, 1)/den), 6), round(float(F(y, 1)/den), 6)) for x, y in z])
