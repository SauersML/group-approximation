"""Moment test on the line of single blocks. Reads the output of dual_series.cpp (704 bits).
For each sequence (c_0, c_1, ...) all pivots of the Hankel matrices (c_(i+j)) and (c_(i+j+1))
must be positive if c_n = integral of w^n dmu(w) with mu >= 0 on [0, infinity).
With (c_(i+j) - r c_(i+j+1)) for r = 1/w_max the same test gives the end of the support."""
import sys
from fractions import Fraction as F
psi, s1 = {}, {}
for line in open(sys.argv[1]):
    t = line.split()
    if len(t) == 4 and t[0] in ('Psi', 's1'): (psi if t[0] == 'Psi' else s1)[int(t[1])] = F(int(t[2], 16), 2**704)
W = max(psi)
def pivots(m, s):
    n = (len(m) - s + 1)//2; M = [[m[i + j + s] for j in range(n)] for i in range(n)]; out = []
    for i in range(n):
        p = M[i][i]; out.append(p)
        if p <= 0: break
        for r in range(i + 1, n):
            f = M[r][i]/p; f = F(round(f*2**900), 2**900)
            M[r] = [F(round((x - f*y)*2**900), 2**900) for x, y in zip(M[r], M[i])]
    return out
def test(name, m):
    for s in (0, 1):
        p = pivots(m, s); ok = all(x > 0 for x in p)
        print('%-28s shift %d  size %2d  %s  last pivot %.2e' % (name, s, len(p), 'ALL POSITIVE' if ok else 'NEGATIVE PIVOT', float(p[-1])))
phi = [psi[n]/4**n for n in range(2, W + 1)]
test('Phi from X^2', phi)
test('s_1 from Z^1', [s1[n] for n in range(1, W)])
# first series: X = Z/4... Phi(X) = X/2 + sum phi_n X^n, x = X Phi'^2, G = 2 X Phi' - Phi
N = W; P = [F(0), F(1, 2)] + phi; D = [n*P[n] for n in range(1, N + 1)] + [F(0)]
def rd(x): return F(round(x*2**900), 2**900)
def mul(a, b): return [rd(sum(a[i]*b[n - i] for i in range(n + 1))) for n in range(N + 1)]
x = [F(0)] + mul(D, D)[:N]; G = [2*a - b for a, b in zip([F(0)] + D[:N], P)]
g, pw, rest = [], x[:], G[:]
for n in range(1, N + 1):
    c = rest[n]/pw[n]; g.append(rd(c)); rest = [rd(a - c*b) for a, b in zip(rest, pw)]; pw = mul(pw, x)
print('G:', [float(c) for c in g[:6]], ' sum of all', float(sum(g)))
a = [-c for c in g[1:]]
test('a_n = -G_n from x^2', a)
test('end of support 1: a_n-a_(n+1)', [a[i] - a[i + 1] for i in range(len(a) - 1)])
print('ratios s_1:', ['%.6f' % float(s1[n + 1]/s1[n]) for n in range(max(1, W - 6), W - 1)])
print('n^4 a_n   :', ['%.5f' % float(n**4*a[n - 2]) for n in range(max(2, W - 5), W + 1)])
