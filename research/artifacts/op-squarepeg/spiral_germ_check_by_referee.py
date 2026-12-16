"""Referee's independent check (op-squarepeg-rev3) for op-squarepeg-spiral-loses-odd-count.
Does not import or copy the author's script.

Method.  Free parameters are (s,t) of two corners; the other two corners are affine functions of (s,t).  All conditions
"corner on edge" are relaxed by EPS and the convex polygon of admissible (s,t) in the relaxed unit square is computed by
half-plane clipping.  No determinant is divided by, so near-parallel systems need no special treatment.  Every edge tuple whose
relaxed polygon is non-empty is a candidate; candidates are then decided in exact rational arithmetic from the
definition (4x4 system, squares checked by side lengths and right angles, Jacobian of F of the lemma).

usage: python3 -S rev3_check.py  A1 [M [EPS]] | A2 [M [EPS]] | B [M [EPS]] | J k
"""
import sys, time
from fractions import Fraction as Fr
EPS = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-6      # relaxation

# ---------- exact Gaussian rationals as pairs
def mul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def sub(a, b): return (a[0]-b[0], a[1]-b[1])
def dt(a, b): return a[0]*b[0]+a[1]*b[1]
MU = (Fr(1), Fr(5, 12)); MUI = (Fr(144, 169), Fr(-60, 169)); NU = (Fr(-4, 5), Fr(3, 5)); ONE = (Fr(1), Fr(0))
assert mul(MU, MUI) == ONE and dt(NU, NU) == 1 and dt(MU, MU) == Fr(169, 144)
_pw = {0: ONE}
def mupow(k):
    if k not in _pw: _pw[k] = mul(mupow(k-1), MU) if k > 0 else mul(mupow(k+1), MUI)
    return _pw[k]
def alpha(k): return ('a%d' % k, mupow(k+1), mupow(k))                 # inwards
def beta(k): return ('b%d' % k, mul(NU, mupow(k)), mul(NU, mupow(k+1)))  # outwards

# ---------- clipping: polygon = list of (s,t); keep f = a s + b t + c >= 0
def clip(Q, a, b, c):
    if not Q: return Q
    out = []; ps, pt = Q[-1]; pf = a*ps+b*pt+c
    for s, t in Q:
        f = a*s+b*t+c
        if (f >= 0) != (pf >= 0):
            u = pf/(pf-f); out.append((ps+u*(s-ps), pt+u*(t-pt)))
        if f >= 0: out.append((s, t))
        ps, pt, pf = s, t, f
    return out
UNIT = [(-EPS, -EPS), (1+EPS, -EPS), (1+EPS, 1+EPS), (-EPS, 1+EPS)]

class Edge:
    __slots__ = 'P', 'D', 'u', 'L', 'x0', 'x1', 'y0', 'y1'
    def __init__(s, e):
        p = complex(float(e[1][0]), float(e[1][1])); q = complex(float(e[2][0]), float(e[2][1]))
        s.P = p; s.D = q-p; s.L = abs(q-p); s.u = (q-p)/s.L
        s.x0, s.x1 = min(p.real, q.real)-EPS, max(p.real, q.real)+EPS; s.y0, s.y1 = min(p.imag, q.imag)-EPS, max(p.imag, q.imag)+EPS

def on_edge(Q, e, A, B, C):
    """clip Q by: the point A s + B t + C lies within EPS of the line of e and within EPS of its extent"""
    u = e.u; c = C-e.P
    n = (-u.imag, u.real)
    a, b, k = A.real*n[0]+A.imag*n[1], B.real*n[0]+B.imag*n[1], c.real*n[0]+c.imag*n[1]
    lo = hi = a*Q[0][0]+b*Q[0][1]+k
    for s, t in Q[1:]:
        f = a*s+b*t+k
        if f < lo: lo = f
        elif f > hi: hi = f
    if lo > EPS or hi < -EPS: return None
    Q = clip(Q, a, b, k+EPS); Q = clip(Q, -a, -b, EPS-k)
    if not Q: return None
    a, b, k = A.real*u.real+A.imag*u.imag, B.real*u.real+B.imag*u.imag, c.real*u.real+c.imag*u.imag
    Q = clip(Q, a, b, k+EPS); Q = clip(Q, -a, -b, e.L+EPS-k)
    return Q or None
def bbox(Q, A, B, C):
    zs = [A*s+B*t+C for s, t in Q]
    return min(z.real for z in zs), max(z.real for z in zs), min(z.imag for z in zs), max(z.imag for z in zs)

def candidates(edges, want):
    """tuples (i0<=i1<=i2<=i3, o), no three equal, want(i0,i1,i2,i3) true, whose relaxed system is feasible.
    z0 on i0, z1 on i1 free; z3 = z0+o i(z1-z0), z2 = z1+o i(z1-z0)."""
    E = [Edge(e) for e in edges]; n = len(E); tested = 0
    for i0 in range(n):
        for i1 in range(i0, n):
            w01 = [(i2, i3) for i2 in range(i1, n) for i3 in range(i2, n) if i0 != i2 and i1 != i3 and want(i0, i1, i2, i3)]
            if not w01: continue
            by3 = {}
            for i2, i3 in w01: by3.setdefault(i3, []).append(i2)
            tested += 2*len(w01)
            e0, e1 = E[i0], E[i1]
            for o in (1j, -1j):
                A3, B3, C3 = e0.D*(1-o), e1.D*o, e0.P+o*(e1.P-e0.P)
                A2, B2, C2 = -o*e0.D, e1.D*(1+o), e1.P+o*(e1.P-e0.P)
                bb = bbox(UNIT, A3, B3, C3)
                for i3, l2 in by3.items():
                    e3 = E[i3]
                    if e3.x1 < bb[0] or e3.x0 > bb[1] or e3.y1 < bb[2] or e3.y0 > bb[3]: continue
                    Q = on_edge(UNIT, e3, A3, B3, C3)
                    if not Q: continue
                    b2 = bbox(Q, A2, B2, C2)
                    for i2 in l2:
                        e2 = E[i2]
                        if e2.x1 < b2[0] or e2.x0 > b2[1] or e2.y1 < b2[2] or e2.y0 > b2[3]: continue
                        if on_edge(Q, e2, A2, B2, C2): yield (i0, i1, i2, i3), (1 if o == 1j else -1)
    print('   tuples x orientations covered:', tested)

# ---------- exact decision
def solve(M, r):
    """Gauss-Jordan over Q; returns ('unique', x) , ('none',None) or ('many', None)"""
    n = len(r); A = [list(M[i])+[r[i]] for i in range(n)]; row = 0
    for c in range(n):
        p = next((i for i in range(row, n) if A[i][c] != 0), None)
        if p is None: continue
        A[row], A[p] = A[p], A[row]; iv = 1/A[row][c]; A[row] = [x*iv for x in A[row]]
        for i in range(n):
            if i != row and A[i][c] != 0:
                f = A[i][c]; A[i] = [x-f*y for x, y in zip(A[i], A[row])]
        row += 1
    if row == n: return 'unique', [A[i][n] for i in range(n)]
    return ('none' if any(A[i][n] != 0 for i in range(row, n)) else 'many'), None
def det(M):
    n = len(M); A = [list(r) for r in M]; d = Fr(1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: A[c], A[p] = A[p], A[c]; d = -d
        d *= A[c][c]
        for i in range(c+1, n):
            f = A[i][c]/A[c][c]; A[i] = [x-f*y for x, y in zip(A[i], A[c])]
    return d
def exact(edges, I, o):
    """equations z0-z1+z2-z3 = 0 and (z1-z3) = o*i*(z0-z2)... sign fixed so that z3 = z0+o i (z1-z0)"""
    P = [edges[i][1] for i in I]; D = [sub(edges[i][2], edges[i][1]) for i in I]
    J = lambda z: (-o*z[1], o*z[0])                              # multiplication by o*i
    # z3 - z0 - J(z1-z0) = 0 ;  z2 - z1 - J(z1-z0) = 0
    cols = [(sub(J(D[0]), D[0]), J(D[0])), ((-J(D[1])[0], -J(D[1])[1]), sub((0, 0), add(D[1], J(D[1])))), ((0, 0), D[2]), (D[3], (0, 0))]
    k1 = sub(sub(P[3], P[0]), J(sub(P[1], P[0]))); k2 = sub(sub(P[2], P[1]), J(sub(P[1], P[0])))
    M = [[c[0][0] for c in cols], [c[0][1] for c in cols], [c[1][0] for c in cols], [c[1][1] for c in cols]]
    kind, x = solve([[Fr(v) for v in r] for r in M], [-k1[0], -k1[1], -k2[0], -k2[1]])
    if kind != 'unique': return kind, None, None, None
    z = [add(P[j], (x[j]*D[j][0], x[j]*D[j][1])) for j in range(4)]
    d0, d1 = sub(z[0], z[2]), sub(z[1], z[3])
    F = (*sub(add(z[0], z[2]), add(z[1], z[3])), dt(d0, d0)-dt(d1, d1), dt(d0, d1)); assert F == (0, 0, 0, 0)
    sg = (1, -1, 1, -1); jac = []
    for j in range(4):                                            # dF along D_j
        w = D[j]; e = 1 if j < 2 else -1
        jac.append([sg[j]*w[0], sg[j]*w[1], 2*e*dt(d0, w) if j % 2 == 0 else -2*e*dt(d1, w), e*dt(w, d1) if j % 2 == 0 else e*dt(d0, w)])
    return kind, x, z, det(jac)
def decide(edges, cand):
    """cyclic squares (exact), and the list of discarded candidates with the reason"""
    good, bad = [], []
    for I, o in cand:
        kind, x, z, jd = exact(edges, I, o)
        nm = ','.join(edges[i][0] for i in I)
        if kind == 'none': bad.append((nm, 'inconsistent')); continue
        if kind == 'many': bad.append((nm, 'DEGENERATE')); continue
        if not all(0 <= a <= 1 for a in x): bad.append((nm, 'outside [0,1] by %.2e' % max(max(-a, a-1) for a in map(float, x)))); continue
        if z[0] == z[2]: bad.append((nm, 'size 0')); continue
        if any(I[j] == I[j+1] and not x[j] < x[j+1] for j in range(3)): bad.append((nm, 'wrong order on an edge')); continue
        s = [sub(z[(j+1) % 4], z[j]) for j in range(4)]
        assert dt(s[0], s[0]) == dt(s[1], s[1]) == dt(s[2], s[2]) == dt(s[3], s[3]) > 0 and dt(s[0], s[1]) == dt(s[1], s[2]) == dt(s[2], s[3]) == dt(s[3], s[0]) == 0
        good.append((nm, o, x, z, jd))
    return good, bad
def show(good, bad):
    for nm, o, x, z, jd in good:
        size = float(dt(sub(z[0], z[2]), sub(z[0], z[2])))**.5
        print('  SQUARE', nm, 'orientation', o, 'par', ['%.6f' % float(a) for a in x], 'interior', all(0 < a < 1 for a in x), 'size %.6f' % size, 'dF det non-zero', jd != 0)
    print('   discarded candidates:', len(bad)); [print('     ', *b) for b in bad[:12]]

mode = sys.argv[1]; T0 = time.time()
if mode == 'A1':
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 56
    edges = [alpha(k) for k in range(0, -M-1, -1)]+[beta(k) for k in range(-M, 1)]; n = len(edges)
    assert all(edges[i][2] == edges[i+1][1] for i in range(n-1) if i != M)    # in the order of the curve, gap at the disc D
    good, bad = decide(edges, candidates(edges, lambda a, b, c, d: a == 0 or d == n-1))
    print('A1 M=%d edges %d squares %d' % (M, n, len(good))); show(good, bad)
elif mode == 'A2':
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 56
    A = [alpha(k) for k in range(0, -M-1, -1)]; B_ = [beta(k) for k in range(-M, 1)]
    r = float(Fr(12, 13)**M)+EPS; cases = 0; left = []
    order = A+B_; E = [Edge(e) for e in order]; n = len(E); na = len(A)
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                if not (i == 0 or k == n-1) or i == k: continue
                T = (i, j, k); c = sum(x < na for x in T)      # w sits after the alpha corners: cyclic order w, T[c:], T[:c]
                a, b, d = T[c:]+T[:c]; e1, e2, e3 = E[a], E[b], E[d]
                for o in (1j, -1j):
                    cases += 1
                    # w and z2 are the ends of the diagonal opposite to z1 z3: w, z2 = (z1+z3)/2 +- o (z1-z3)/2
                    Aw, Bw, Cw = e1.D*(1+o)/2, e3.D*(1-o)/2, (e1.P*(1+o)+e3.P*(1-o))/2
                    Q = UNIT
                    for q, m in ((1, 1), (-1, 1), (1j, 1), (-1j, 1)):
                        g = lambda z: (z*q).real
                        Q = clip(Q, g(Aw), g(Bw), g(Cw)+r)
                        if not Q: break
                    if not Q: continue
                    if on_edge(Q, e2, e1.D*(1-o)/2, e3.D*(1+o)/2, (e1.P*(1-o)+e3.P*(1+o))/2): left.append((order[a][0], order[b][0], order[d][0], o))
    print('A2 M=%d d=%.5f cases %d  feasible after relaxation: %d' % (M, r-EPS, cases, len(left)), left[:10])
elif mode == 'B':
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 56
    edges = [alpha(k) for k in range(M, -1, -1)]+[('chord', ONE, NU)]+[beta(k) for k in range(0, M+1)]; c = M+1
    assert all(edges[i][2] == edges[i+1][1] for i in range(len(edges)-1))     # listed in the order of the curve
    good, bad = decide(edges, candidates(edges, lambda *t: c in t))
    print('B M=%d edges %d squares %d' % (M, len(edges), len(good))); show(good, bad)
elif mode == 'J':                                                # a full closed polygon J_k of item 3: all cyclic squares
    k = int(sys.argv[2]); q = lambda x, y: (Fr(x), Fr(y))
    path = [NU, q('-2', '3/2'), q('-23/10', '-21/10'), q('19/10', '-12/5'), q('27/10', '1/10'), ONE]
    edges = [alpha(j) for j in range(-1, -k-1, -1)]+[('chord', mupow(-k), mul(NU, mupow(-k)))]+[beta(j) for j in range(-k, 0)]
    edges += [('p%d' % i, path[i], path[i+1]) for i in range(5)]
    assert all(edges[i][2] == edges[(i+1) % len(edges)][1] for i in range(len(edges)))
    good, bad = decide(edges, candidates(edges, lambda *t: True))
    ch = [g for g in good if 'chord' in g[0]]
    print('J_%d edges %d cyclic squares %d, with a corner on the chord %d, others %d' % (k, len(edges), len(good), len(ch), len(good)-len(ch))); show(good, bad)
print('   time %.1fs' % (time.time()-T0))
