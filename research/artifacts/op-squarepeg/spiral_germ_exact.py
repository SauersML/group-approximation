"""Finite check used in the proof of op-squarepeg-spiral-loses-odd-count.

mu = 1+5i/12, nu = (-4+3i)/5, E_k = [mu^k, mu^(k+1)].
G  = union of E_k (k in Z), 0, and nu*E_k;  G' = chord [1,nu] together with E_k, nu*E_k for k >= 0.

A1  no four points on the edges E_k, nu E_k with -M <= k <= 0, one of them on an edge of index 0, are the corners of a
    square in cyclic order along G.
A2  no square has one corner w in the box |Re w|,|Im w| <= |mu|^(-M) and the other three, in cyclic order, on
    those edges, one of them on an edge of index 0.
B   the squares in cyclic order along G' with a corner on the chord and the others on the chord or edges 0 <= k <= M.

Points are pairs of Python integers after multiplication by a common denominator; nothing is rounded except the
box half-width in A2, which is rounded up.  Usage: python3 spiral_germ_exact.py [M]    (default 56, a few seconds)
"""
import sys, itertools
from math import isqrt
M = int(sys.argv[1]) if len(sys.argv) > 1 else 56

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
def outward():
    """v[k] = S*mu^k for k = 0..M+1"""
    S = 12**(M+1); v = {0: (S, 0)}
    for k in range(1, M+2): v[k] = div(mul(v[k-1], (12, 5)), 12)
    return v

def squares(E, tuples):
    """E: edges (P, D), points P+tD, 0<=t<=1, in the order of the curve.  Returns all squares z0 z1 z2 z3 in this order
    with z_j on E[tuple[j]], as (tuple, orientation, parameters as fractions num/den); parameters None if degenerate."""
    out = []
    for I in tuples:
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
            if any(I[j] == I[j+1] and T[j][0]*T[j+1][1] >= T[j+1][0]*T[j][1] for j in range(3)): continue
            out.append((I, o, T))
    return out
def ordered(n):
    """weakly increasing 4-tuples without three equal entries (three corners of a square are not on a line)"""
    for t in itertools.combinations_with_replacement(range(n), 4):
        if t[0] != t[2] and t[1] != t[3]: yield t

# ---------------- A1
S, v = inward()
E = [(five(v[k]), sub(five(v[k+1]), five(v[k]))) for k in range(-1, M)]             # E_0, E_-1, ..., E_-M inwards
L0 = len(E)
E += [(nu5(v[k+1]), sub(nu5(v[k]), nu5(v[k+1]))) for k in range(M-1, -2, -1)]        # nu E_-M, ..., nu E_0 outwards
n = len(E)
def outer():
    for t in itertools.combinations_with_replacement(range(n), 3): yield (0,)+t
    for t in itertools.combinations_with_replacement(range(1, n), 3): yield t+(n-1,)
A1 = squares(E, (t for t in outer() if t[0] != t[2] and t[1] != t[3]))
print('A1: edges', n, ' squares found', len(A1))

# ---------------- A2
R = isqrt((5*S)**2*12**(2*M)//13**(2*M))+1                                           # >= 5 S (12/13)^M
cases = undecided = 0
for trip in itertools.combinations_with_replacement(range(n), 3):
    if trip[0] != 0 and trip[2] != n-1: continue
    if trip[0] == trip[2]: continue
    j = sum(1 for e in trip if e < L0)                                               # corners before w in the order of G
    (P1, D1), (P2, D2), (P3, D3) = (E[e] for e in trip[j:]+trip[:j])
    for o in (1, -1):
        cases += 1
        # z1 = w+p, z3 = w+oi p, z2 = w+(1+oi)p;  cr(D1,p) = cr(D1,P1-w),  cr(D3,oi p) = o D3.p = cr(D3,P3-w)
        m11, m12, m21, m22 = -D1[1], D1[0], o*D3[0], o*D3[1]
        det = m11*m22-m12*m21
        if det == 0: undecided += 1; continue
        r1 = (cr(D1, P1), D1[1], -D1[0]); r2 = (cr(D3, P3), D3[1], -D3[0])           # (constant, coeff of Re w, of Im w)
        px = [r1[i]*m22-m12*r2[i] for i in range(3)]; py = [m11*r2[i]-r1[i]*m21 for i in range(3)]      # det * p
        def rel(X, Y, P):                                                            # det * (w + (X,Y)/det - P)
            return [X[0]-P[0]*det, X[1]+det, X[2]], [Y[0]-P[1]*det, Y[1], Y[2]+det]
        z1 = rel(px, py, P1); z3 = rel([-o*c for c in py], [o*c for c in px], P3)
        z2 = rel([px[i]-o*py[i] for i in range(3)], [py[i]+o*px[i] for i in range(3)], P2)
        q = [D2[0]*z2[1][i]-D2[1]*z2[0][i] for i in range(3)]
        if abs(q[0]) > R*(abs(q[1])+abs(q[2])): continue                             # z2 never on the line of e2
        sg = 1 if det > 0 else -1; out = False
        for D, (X, Y) in ((D1, z1), (D3, z3), (D2, z2)):                             # parameter = t / (|det| D.D)
            t = [sg*(X[i]*D[0]+Y[i]*D[1]) for i in range(3)]; w = R*(abs(t[1])+abs(t[2]))
            if t[0]+w < 0 or t[0]-w > abs(det)*dot(D, D): out = True; break
        if not out: undecided += 1
print('A2: cases', cases, ' not excluded', undecided, ' box half-width %.5f' % ((12/13)**M))

# ---------------- B
v = outward()
E = [(five(v[k+1]), sub(five(v[k]), five(v[k+1]))) for k in range(M, -1, -1)]; ip = len(E)
E += [(five(v[0]), sub(nu5(v[0]), five(v[0])))]
E += [(nu5(v[k]), sub(nu5(v[k+1]), nu5(v[k]))) for k in range(0, M+1)]
name = lambda i: 'chord' if i == ip else ('E_%d' % (ip-1-i) if i < ip else 'nu E_%d' % (i-ip-1))
B = squares(E, (t for t in ordered(len(E)) if ip in t))
print('B: squares with a corner on the chord', len(B))
for I, o, T in B:
    print('  ', ', '.join(map(name, I)), ' orientation', o, ' parameters', T and ['%.6f' % (a/b) for a, b in T],
          ' interior and transverse:', bool(T) and all(0 < a < b for a, b in T))
if M == 56:
    assert not A1 and not undecided and len(B) == 3 and all(T and all(0 < a < b for a, b in T) for _, _, T in B)
    print('all checks passed')
