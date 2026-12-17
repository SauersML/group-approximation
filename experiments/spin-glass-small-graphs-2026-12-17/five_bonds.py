"""five_bonds.py : exact counterexamples (fractions) to 'fair below planted' when the signs are uniform on a subgroup.

Points 0, x, y.  Bond t joins 0 and x, bond l joins 0 and y, k parallel bonds of strength u join y and x.
Signs: all sign patterns with  sign(t) sign(l) prod(signs of the k bonds) = +1.  For odd k they form a subgroup that contains
all flips at single points.  By such flips sign(l) = +1, so sign(t) = prod of the k signs, and these k signs are fair.
Z = 1 + ..., N as on the page (mean over the spins); g = N/Z = <s_0 s_x>.
 (A)  k bonds alone: mean of (prod of signs) <s_y s_x>  against  u^k   (signed statement, whole group)
 (B)  mean of g^2  against  (mean of Z g^2)/(mean of Z)               (squares, subgroup)
"""
from fractions import Fraction as F
from itertools import product


def pieces(k, u):
    out = []
    for e in product((1, -1), repeat=k):
        p = m = F(1)
        sign = 1
        for s in e:
            p *= 1 + s * u
            m *= 1 - s * u
            sign *= s
        out.append((sign, (p + m) / 2, (p - m) / 2))          # sign, Z, N of the k bonds
    return out


for k in (1, 3, 5, 7):
    for u in (F(1, 10), F(1, 4), F(1, 2), F(3, 4)):
        L = pieces(k, u)
        n = len(L)
        A = sum(s * N / Z for s, Z, N in L) / n
        line = "k %d u %-4s (A) mean %+.3e  u^k %.3e %-8s" % (k, u, A, u**k, "VIOLATED" if A > u**k else "holds")
        worst = None
        for t in (F(1, 2), F(9, 10)):
            for l in (F(1, 100), F(1, 10), F(1, 2)):
                fair = pl = z = F(0)
                for s, Z, N in L:
                    ZZ, NN = Z + t * s * l * N, t * s * Z + l * N
                    fair += (NN / ZZ) ** 2 / n
                    pl += NN**2 / ZZ / n
                    z += ZZ / n
                d = pl / z - fair
                if worst is None or d < worst[0]:
                    worst = (d, t, l, fair, pl / z)
        d, t, l, f, p = worst
        print(line, "(B) t %s l %s: fair %.8f planted %.8f difference %+.3e %s" % (t, l, f, p, d, "VIOLATED" if d < 0 else "holds"))
