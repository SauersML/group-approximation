"""Exact numerators for the dual series of the online spanning tree (needs sympy).

For sets U = {a}, {a,b}, {a,b,c} of real sizes, s_l(U) is a rational function of l and the sizes.
We write it over its natural denominator and ask whether numerators have only positive coefficients:
  P   s_l(U)                              (l real)
  D   l d/dl s_l(U)                       (l real)
  M   l d/dl [ s_l(U) (1+m/l)^2 ]         (l real, m = smallest size, the others written as m + p, m + p + q)
  N   Im s_l(U)          at l = i y       (the quarter-plane property)
  E1  Im (l d/dl + 1) s_l(U)  at l = i y  (y Im s increases in y)
  E3  Im (3 - l d/dl) s_l(U)  at l = i y  (Im s / y^3 decreases in y)
Usage: numerators.py [largest size of U, 1 to 3]"""
import sys, time
from fractions import Fraction as F
from sympy import ZZ
from sympy.polys.fields import field
from sympy.polys.rings import ring
import ray

T0 = time.time()
def say(*x): print('[%5.0f s]' % (time.time() - T0), *x, flush=True)

K, a, b, c = field('a,b,c', ZZ)
one = K.one                                    # l = 1; homogeneity gives l back

def psi2(i, j): return 2*i*j/(3*(i + j)**2)
def psi3(i, j, k):
    S = i + j + k
    def t3(x, y, t):
        z = x + y
        return t*((z*z - x*y)/S**2 - (x**4/(x + t)**2 + y**4/(y + t)**2)/z**2)
    return 4*(t3(i, j, k) + t3(j, k, i) + t3(i, k, j))/15
def conv(A, B):
    R = []
    for m in range(len(A)):
        t, x = K.zero, m
        while True:
            t = t + A[x]*B[m ^ x]
            if x == 0: break
            x = (x - 1) & m
        R.append(t)
    return R
def sfr(r):                                    # s = 1 - 1/rho
    s = [K.zero]
    for m in range(1, len(r)):
        t = r[m]; x = (m - 1) & m
        while x: t = t - r[x]*s[m ^ x]; x = (x - 1) & m
        s.append(t)
    return s
def ser(i, U):                                 # rho_i as a function of subsets of U
    out = [one]
    for V in range(1, 1 << len(U)):
        W = [U[t] for t in range(len(U)) if V >> t & 1]
        out.append(i*psi([i] + W)/2)
    return out
def pair(i, j, U):                             # coefficient of all of U in F_ij
    k = i + j; al, be = i/k, j/k; ab = al*be
    ri, rj, rk = ser(i, U), ser(j, U), ser(k, U); si, sj, sk = sfr(ri), sfr(rj), sfr(rk)
    P = conv(ri, [x - y for x, y in zip(sk, si)]); Q = conv(rj, [x - y for x, y in zip(sk, sj)])
    PQ = conv(P, Q); rr = conv(ri, rj)
    A = [(2*al - ab)*p + (2*be - ab)*q + ab*w for p, q, w in zip(P, Q, PQ)]; A[0] = A[0] + ab
    return sum((rr[x]*A[len(A) - 1 - x] for x in range(len(A))), K.zero)
def psi(T):
    if len(T) == 2: return psi2(*T)
    if len(T) == 3: return psi3(*T)
    tot = K.zero
    for i in range(4):
        for j in range(i):
            tot = tot + pair(T[i], T[j], [T[t] for t in range(4) if t not in (i, j)]); say('pair', j, i)
    return 2*tot/7

R, l, A, B, C = ring('l,a,b,c', ZZ)            # after l is put back; also used with l in the role of y
def homog(p, d):                               # p in Z[a,b,c]
    return R.from_dict({(d - sum(m),) + tuple(m): v for m, v in p.terms()})
def ldl(p): return R.from_dict({m: m[0]*v for m, v in p.terms() if m[0]})
def split(p):                                  # p(i y) = real + i imaginary
    re, im = {}, {}
    for m, v in p.terms():
        s = -v if m[0] % 4 in (2, 3) else v
        (im if m[0] % 2 else re)[m] = s
    return R.from_dict(re), R.from_dict(im)
def imag(N, D):                                # numerator of Im N/D over |D|^2 at l = i y
    n, m = split(N); d, e = split(D)
    return m*d - n*e
def report(name, p, show=False):
    neg = [(m, v) for m, v in p.terms() if v < 0]
    say('  %-3s terms %d, negative %d' % (name, len(p), len(neg)), neg[:12] if neg else '')
    if show:
        for e in sorted({m[0] for m in p}):
            row = sorted(((m[1:], v) for m, v in p.terms() if m[0] == e and m[1] >= m[2] >= m[3]), reverse=True)
            print('     y^%d:' % e, ' '.join('%+d*%s' % (v, ''.join(map(str, m)) if max(m) < 10 else m) for m, v in row), flush=True)
def value(p, pt):
    t = F(0)
    for m, v in p.terms():
        w = F(int(v))
        for x, e in zip(pt, m): w *= F(x)**e
        t += w
    return t

for n in range(1, (int(sys.argv[1]) if len(sys.argv) > 1 else 3) + 1):
    U = [a, b, c][:n]; G = [A, B, C][:n]
    say('U =', U)
    s = sfr(ser(one, U))[-1]
    num, den = s.numer, s.denom
    if den.LC < 0: num, den = -num, -den
    d = max(sum(m) for m, v in den.terms()); N, D = homog(num, d), homog(den, d)
    # factors l + (sum of a subset)
    Cx, L, rest = R.one, R.one, D
    for V in range(1, 1 << n):
        f = l + sum((G[t] for t in range(n) if V >> t & 1), R.zero); e = 0
        while True:
            q, r = divmod(rest, f)
            if r: break
            rest = q; e += 1
        if e: Cx = Cx*f**e; L = L*f; say('  factor', f, 'power', e)
    assert all(m[0] == 0 for m in rest), 'other factors with l'
    say('  factor without l:', rest.factor_list() if n < 3 else rest)
    # l d/dl (N/Cx) = (L l N' - N L l Cx'/Cx)/(Cx L)
    q, r = divmod(ldl(Cx)*L, Cx); assert not r
    dN = L*ldl(N) - N*q
    report('P', N); report('D', dN)
    # l d/dl [s (l+m)^2/l^2] = (l+m)/l^2 * [ (l+m) l s' + 2 l s - 2 (l+m) s ] = (l+m)/l^2 * [ (l+m) l s' - 2 m s ]
    mm = (l + A)*dN - 2*A*N*L
    if n > 1: mm = mm.compose([(B, A + B)] + ([(C, A + B + C)] if n > 2 else []))
    report('M', mm)
    im = imag(N, Cx); report('N', im, n < 3)
    report('E1', imag(dN + N*L, Cx*L)); report('E3', imag(3*N*L - dN, Cx*L))
    pt = (2, 3, 5, 7); re, ie = split(Cx)
    v = value(im, pt)/(value(rest, pt)*(value(re, pt)**2 + value(ie, pt)**2))
    say('  same as the recursion at one point:', v == ray.sl(ray.C(0, 2), [ray.C(x) for x in pt[1:n + 1]]).i)
    if n == 3: report('N', im, True)
