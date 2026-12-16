"""Finite check for cube-max-bias-edge-isoperimetry-quarter: conditions (M), (F), (P), (Q), (R)
for the table U(i,j), 1 <= i <= 16, 0 <= j <= i, in max_bias_quarter_table.txt (integers, unit 1/E).

Grid coordinates: x = 32*density, y = 32*imbalance/2^n.  Phi(x) = x log2(32/x).
U is linear on the triangles cut out by the lines x, y, x-y in Z, and U(x,y) = x-y for 0 <= x <= 1.
(M) U is nonincreasing in y.              (F) U(x,y) >= x-y for 4 <= x <= 8.
(P) U(x,y) <= 2 U(x/2,y/2), 8 <= x <= 16.    (Q) U(x,y) <= U(2x,2y)/2, 1 <= x <= 4.
(R) for 4 <= x <= 16, 0 <= y <= x, S >= 2y, with L(x,y) = Phi(x)+U(x,y) for x <= 16, L(x,y) = L(32-x,y) for x >= 16:
    S - y + L(x-y, min(S,x-y))/2 + L(x+y, min(S,x+y,32-x-y))/2 >= L(x,y).
(R) is tested at the vertices of a division into cells on which the difference of the two sides is concave
(for x+y >= 16 after replacing Phi(x) by its tangent at a point t(i) of the interval [i,i+1]).
Coordinates of all vertices are multiples of 1/12.  Differences above 10^-6 are decided in double precision
(rounding error below 10^-10); all others exactly, with logarithms of primes and log2 e as symbols.
Usage: python3 max_bias_quarter_check.py [table [E]]"""
import os, sys
from fractions import Fraction as Fr
from itertools import combinations
from math import log2, log
D = 12
here = os.path.dirname(os.path.abspath(__file__))
name = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'max_bias_quarter_table.txt')
E = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
V = {1 + r: list(map(int, l.split())) for r, l in enumerate(open(name))}
assert sorted(V) == list(range(1, 17)) and all(len(V[i]) == i + 1 for i in V)
assert V[1] == [E, 0]

def U12(X, Y):
    """12 E U(X/12, Y/12), an integer; 0 <= Y <= X <= 192."""
    if X <= D: return (X - Y) * E
    i, u = divmod(X, D); j, v = divmod(Y, D)
    if u == 0 and v == 0: return D * V[i][j]
    if u >= v:
        z = (D - u) * V[i][j]
        if u > v: z += (u - v) * V[i + 1][j]
        if v: z += v * V[i + 1][j + 1]
    else:
        z = (D - v) * V[i][j] + (v - u) * V[i][j + 1]
        if u: z += u * V[i + 1][j + 1]
    return z

for i in V:
    for j in range(1, i + 1): assert V[i][j] <= V[i][j - 1], ('M', i, j)
for i in range(4, 9):
    for j in range(i + 1): assert V[i][j] >= (i - j) * E, ('F', i, j)
for i in range(8, 17):
    for j in range(i + 1): assert U12(i * D, j * D) <= 2 * U12(i * D // 2, j * D // 2), ('P', i, j)
for x in range(2, 9):  # half-integer points
    for y in range(x + 1): assert 2 * U12(x * D // 2, y * D // 2) <= U12(x * D, y * D), ('Q', x / 2, y / 2)

normals = [(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(1,1,0),(1,-1,-1),(1,1,-1),(1,1,1),(0,-2,1)]
planes = []
for n in normals:
    lo, hi = sum(min(c, 0) for c in n), sum(max(c, 0) for c in n)
    planes += [(n, o) for o in range(lo, hi + 1)]
def det(a, b, c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
verts = set()
for p in combinations(planes, 3):
    d = det(*[q[0] for q in p])
    if not d: continue
    pt = []
    for t in range(3):
        m = [list(q[0]) for q in p]
        for r in range(3): m[r][t] = p[r][1]
        c = Fr(D * det(*m), d); assert c.denominator == 1; pt.append(int(c))
    if all(0 <= c <= D for c in pt): verts.add(tuple(pt))
verts = sorted(verts)

PH = [0.0] + [X / D * (log2(384) - log2(X)) for X in range(1, 193)]
LE = 1 / log(2)
def fac(n):
    f, p = {}, 2
    while n > 1:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    return f
def addlog(acc, n, c):
    for p, k in fac(n).items(): acc[p] = acc.get(p, 0) + k * c
def addphi(acc, X, c):
    if X: addlog(acc, 384, c * Fr(X, D)); addlog(acc, X, -c * Fr(X, D))
def exact(X, r1, q2, z, T):
    """rational value of the difference if all logarithms cancel, else None"""
    acc = {}
    addphi(acc, r1, Fr(1, 2)); addphi(acc, q2, Fr(1, 2)); e = Fr(0)
    if T is None: addphi(acc, X, Fr(-1))
    else:
        e = Fr(X - T, D); addphi(acc, T, Fr(-1)); addlog(acc, 384, -e); addlog(acc, T, e)
    r = Fr(z) + acc.pop(2, 0)
    return None if e or any(acc.values()) else r
def tangent(i): return 16 * D if i == 15 else 8 * D if i in (7, 8) else i * D + D // 2
count = ties = 0; least = 9.0
for i in range(4, 16):
    for j in range(i + 1):
        for s in range(2 * j, 33):
            if s > 16 and s > 2 * j + 2: break
            for (u, v, w) in verts:
                X, Y, S = i * D + u, j * D + v, s * D + w
                if X > 192 or Y > X or S < 2 * Y or (S > 192 and S > 2 * Y): continue
                r1, r2 = X - Y, X + Y; q2 = min(r2, 384 - r2)
                z = Fr(U12(r1, min(S, r1)) + U12(q2, min(S, q2)) - 2 * U12(X, Y), 2 * D * E) + Fr(S - Y, D)
                f = float(z) + (PH[r1] + PH[q2]) / 2
                cases = []
                if r2 <= 192: cases.append((f - PH[X], None))
                if r2 >= 192:
                    T = tangent(i); cases.append((f - PH[T] - (X - T) / D * (log2(384 / T) - LE), T))
                for val, T in cases:
                    count += 1
                    if val > 1e-6: least = min(least, val); continue
                    e = exact(X, r1, q2, z, T)
                    assert e is not None and e >= 0, ('R', X / D, Y / D, S / D, val, T)
                    ties += 1
print('all conditions hold;', sum(map(len, V.values())), 'table values,', len(verts), 'vertices per unit cube,', count, 'tests of (R),',
      ties, 'decided exactly, least other difference %.6f' % least)
