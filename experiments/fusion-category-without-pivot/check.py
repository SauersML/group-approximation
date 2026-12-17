"""Independent numerical check of the numbers used in Lin-Wang-Zheng (arXiv:2612.20813),
Theorem 2.1.  B = W(sp6, level 4), long roots of square length 2, h^vee = 4, k + h^vee = 8.
Labels a>=b>=c with a<=4, shifted by rho = (3,2,1).  Orthonormal basis scaled so that
(e_i, e_i) = 1/2; then (x, alpha) = (x_i +- x_j)/2 for short roots, x_i for long roots.
Galois conjugation: zeta_32 -> zeta_32^g with g = 3 mod 16 (g = 3 or 19).
"""
import cmath
import math

pi = math.pi


def dim(lam, g):
    # product of sin(g*pi*(lam+rho,alpha)/8)/sin(g*pi*(rho,alpha)/8), all arguments in pi/16
    r = (3, 2, 1)
    x = [lam[i] + r[i] for i in range(3)]
    out = 1.0
    for v, s in ((x, 1), (r, -1)):
        for i in range(3):
            out *= math.sin(g * pi * 2 * v[i] / 16) ** s
            for j in range(i + 1, 3):
                out *= math.sin(g * pi * (v[i] - v[j]) / 16) ** s
                out *= math.sin(g * pi * (v[i] + v[j]) / 16) ** s
    return out


def h32(l):
    a, b, c = l
    return a * (a + 6) + b * (b + 4) + c * (c + 2)


L = [(a, b, c) for a in range(5) for b in range(a + 1) for c in range(b + 1)]
J = {l: (4 - l[2], 4 - l[1], 4 - l[0]) for l in L}
print('simples of B:', len(L), ' h(J) =', h32((4, 4, 4)) / 32)
d1 = {l: dim(l, 1) for l in L}
print('smallest positive dims:', sorted(round(v, 6) for v in d1.values())[:8])
print('dims of J-fixed simples:', sorted((round(d1[l], 6), l) for l in L if J[l] == l))
print('invertibles:', [l for l in L if abs(d1[l] - 1) < 1e-9])
z = cmath.exp(2j * pi / 16)


def power(xi):
    return (cmath.phase(xi) / (2 * pi) * 16) % 16


for g in (1, 3, 19):
    d = {l: dim(l, g) for l in L}
    D2 = sum(v * v for v in d.values())
    tau = sum(d[l] ** 2 * cmath.exp(2j * pi * g * h32(l) / 32) for l in L)
    xi = tau / math.sqrt(D2)
    # local modules for T = 1 + J: only monodromy-free labels, i.e. h(JX) - h(X) integral
    loc = [l for l in L if (h32(J[l]) - h32(l)) % 32 == 0]
    tE = sum(d[l] ** 2 * cmath.exp(2j * pi * g * h32(l) / 32) for l in loc) / 2
    dE = D2 / 4
    print(f'g={g}: dim B={D2:.6f} dim J={d[(4,4,4)]:.4f} |xi(B)|={abs(xi):.9f}'
          f' xi(B)=zeta16^{power(xi):.6f} | |xi(E)|={abs(tE)/math.sqrt(dE):.9f}'
          f' xi(E)=zeta16^{power(tE):.6f}')
print('xi(D) with exponents 15,15,15,-5:', z ** (15 * 3 - 5))
# Lin-Zheng algebra: K = 1 + X310 + X431 + J, and sigma -> X321
K = [(0, 0, 0), (3, 1, 0), (4, 3, 1), (4, 4, 4)]
print('integral weights:', [l for l in L if h32(l) % 32 == 0])
for g in (1, 3, 19):
    k = sum(dim(l, g) for l in K)
    s = 2 * dim((3, 2, 1), g)
    D2 = sum(dim(l, g) ** 2 for l in L)
    print(f'g={g}: d(K)={k:.6f}  sqrt(dim B)/2={math.sqrt(D2)/2:.6f}  2*d(321)/d(K)={s/k:.6f}')
