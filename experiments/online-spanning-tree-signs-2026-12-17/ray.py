"""Exact test: along a ray Z = t (A_1 at size a_1, A_2 at size a_2, ...), are the coefficients
c_n of s_l(tA) = sum_n c_n t^n (dual series) moments of a positive measure on [0, infinity)?
All Hankel determinants of (c_1, c_2, ...) and of (c_2, c_3, ...) must be positive.
Also for l = i y: the same for Im s_l.   Usage: ray.py degree trials seed"""
import sys, random
from fractions import Fraction as F
from itertools import combinations
from math import factorial
class C:                                   # Gaussian rationals
    __slots__ = ('r', 'i')
    def __init__(s, r, i=0): s.r, s.i = F(r), F(i)
    def __add__(s, o): return C(s.r + o.r, s.i + o.i)
    def __sub__(s, o): return C(s.r - o.r, s.i - o.i)
    def __mul__(s, o): return C(s.r*o.r - s.i*o.i, s.r*o.i + s.i*o.r)
    def inv(s): d = s.r*s.r + s.i*s.i; return C(s.r/d, -s.i/d)
    def key(s): return (s.r, s.i)
zero, one = C(0), C(1)
def conv(A, B):
    R = []
    for m in range(len(A)):
        t, x = zero, m
        while True:
            t = t + A[x]*B[m ^ x]
            if x == 0: break
            x = (x - 1) & m
        R.append(t)
    return R
def sfr(r):
    s = [zero]
    for m in range(1, len(r)):
        t = r[m]; x = (m - 1) & m
        while x: t = t - r[x]*s[m ^ x]; x = (x - 1) & m
        s.append(t)
    return s
memo = {}
def Psi(st):
    k = tuple(sorted(x.key() for x in st))
    if k in memo: return memo[k]
    tot = zero; n = len(st); seen = {}
    for i, j in combinations(range(n), 2):
        pk = tuple(sorted((st[i].key(), st[j].key())))
        if pk in seen: tot = tot + seen[pk]; continue
        U = [st[t] for t in range(n) if t not in (i, j)]; a, b = st[i], st[j]; c = a + b
        ri, rj, rk = ser(a, U), ser(b, U), ser(c, U); si, sj, sk = sfr(ri), sfr(rj), sfr(rk)
        ic = c.inv(); al, be = a*ic, b*ic; ab = al*be; c1, c2 = al + al - ab, be + be - ab
        P = conv(ri, [x - y for x, y in zip(sk, si)]); Q = conv(rj, [x - y for x, y in zip(sk, sj)])
        PQ = conv(P, Q); rr = conv(ri, rj); A = [c1*p + c2*q + ab*w for p, q, w in zip(P, Q, PQ)]; A[0] = A[0] + ab
        t = zero; N = len(A)
        for x in range(N): t = t + rr[x]*A[N - 1 - x]
        t = t + t; seen[pk] = t; tot = tot + t
    r = tot*C(F(1, 2*n - 1)); memo[k] = r; return r
def ser(b, U):
    h = b*C(F(1, 2))
    return [one if V == 0 else h*Psi([b] + [U[i] for i in range(len(U)) if V >> i & 1]) for V in range(1 << len(U))]
def sl(l, U): return sfr(ser(l, U))[-1]
def det(M):
    M = [r[:] for r in M]; d = F(1); n = len(M)
    for i in range(n):
        if M[i][i] == 0: return F(0)
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i]/M[i][i]; M[r] = [x - f*y for x, y in zip(M[r], M[i])]
    return d
def splits(n, k):
    if k == 1: yield (n,); return
    for i in range(n + 1):
        for r in splits(n - i, k - 1): yield (i,) + r
def hank(c):
    out = []
    for s in (0, 1):
        for n in range(1, 9):
            if s + 2*n - 2 < len(c): out.append(det([[c[i + j + s] for j in range(n)] for i in range(n)]))
    return out
def main():
    D, T = int(sys.argv[1]), int(sys.argv[2]); random.seed(int(sys.argv[3])); bad = [0, 0]
    for t in range(T):
        memo.clear(); k = random.choice((1, 2, 2, 3)); top = random.choice((3, 10, 40))
        sizes = [F(random.randint(1, top)) for _ in range(k)]; A = [F(random.randint(1, 9), random.choice((1, 5, 25))) for _ in range(k)]
        l = F(random.randint(1, top))
        for w, L in ((0, C(l)), (1, C(0, l))):
            c = []
            for n in range(1, D + 1):
                q = F(0)
                for sp in splits(n, k):
                    U = [C(a) for a, m in zip(sizes, sp) for _ in range(m)]; v = sl(L, U); v = v.i if w else v.r
                    for a, m in zip(A, sp): v = v*a**m/factorial(m)
                    q += v
                c.append(q)
            h = hank(c); ok = all(x > 0 for x in h)
            if not ok: bad[w] += 1; print('FAIL', 'l=iy' if w else 'l real', l, 'sizes', *sizes, 'A', *A, ['%.1e' % float(x) for x in h])
    print('degree', D, 'trials', T, 'failures: l real', bad[0], ', l = iy', bad[1])
if __name__ == '__main__': main()
