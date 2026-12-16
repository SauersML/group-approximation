"""Exact numbers for the tree of wheels G and its square G^2.

G: a tree in which every vertex has one parent and d children, and the d
children of each vertex are joined by a k-regular vertex-transitive graph K.
beta = (expected degree of the free uniform spanning forest)/2 - 1.
The formulas are those of the proof page.  Numbers a + b*sqrt(D) are exact.
"""
from fractions import Fraction as F
from math import cos, pi, sqrt


class Q:
    """a + b*sqrt(D), D fixed."""
    D = 3

    def __init__(s, a, b=0):
        s.a, s.b = F(a), F(b)

    def __add__(s, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(s.a + o.a, s.b + o.b)
    __radd__ = __add__

    def __neg__(s):
        return Q(-s.a, -s.b)

    def __sub__(s, o):
        return s + (-o)

    def __rsub__(s, o):
        return (-s) + o

    def __mul__(s, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(s.a*o.a + Q.D*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__

    def inv(s):
        n = s.a**2 - Q.D*s.b**2
        return Q(s.a/n, -s.b/n)

    def __truediv__(s, o):
        return s * (o.inv() if isinstance(o, Q) else Q(F(1)/F(o)))

    def __rtruediv__(s, o):
        return s.inv()*o

    def __float__(s):
        return float(s.a) + float(s.b)*sqrt(Q.D)

    def __repr__(s):
        return "(%s) + (%s)*sqrt(%d)" % (s.a, s.b, Q.D)


def beta_G(d, eig):
    """eig: all Laplacian eigenvalues of K, the first one 0."""
    p = sum(1/(1 + F(x) if isinstance(x, int) else 1 + x) for x in eig)/d
    return (d - 1)*p/2


def beta_G2(d, k, eig, s):
    A = s + k*d + d
    B = s + k*d + d + k + 2
    C = [s + d*(k - x) for x in eig]
    q = [None] + [B - c*c/A for c in C[1:]]
    Q1 = sum(1/x for x in q[1:])
    # total conductance between a vertex and the set of its children
    t = 1 + sum((A + B - 2*c)/x for c, x in zip(C[1:], q[1:]))
    sigma = d*(A*A - d*d)/(A*t)
    q[0] = sigma/d
    B0 = q[0] + C[0]*C[0]/A
    par = 1/sigma + Q1/d
    grand = Q1/d + B0/(A*sigma) + B*Q1/(d*A)
    unc = k*Q1/d
    for x, c, y in zip(eig, C, q):
        b = B0 if y is q[0] else B
        unc = unc + (k/y + k*b/(A*y) - 2*(k - x)*c/(A*y))/d
    deg = (1 + d)*par + 2*Q1 + (1 + d*d)*grand + (1 + d)*unc
    return deg/2 - 1, dict(par=par, sibs=2*Q1, grand=grand, uncles=unc,
                           sigma=sigma)


def s_float(d, k):
    return (d*(d - k) + sqrt(d*d*(d - k)**2 + 4*d*d*(1 + k + k*d)))/2


if __name__ == "__main__":
    s = Q(4, 8)
    print("s equation", s*s - 8*s - 176)
    b, r = beta_G2(4, 2, [0, 2, 2, 4], s)
    print("G  ", beta_G(4, [0, 2, 2, 4]))
    print("G^2", b, float(b))
    for x in r:
        print("  ", x, r[x], float(r[x]))
    for d in (4, 5, 6, 8, 12, 20, 50, 200, 1000):
        e = [2 - 2*cos(2*pi*j/d) for j in range(d)]
        g, h = beta_G(d, e), beta_G2(d, 2, e, s_float(d, 2))[0]
        print("rim cycle", d, "%.10f %.10f %.6f" % (g, h, h - g))
    for d in (4, 7):
        print("no rim  ", d, beta_G2(d, 0, [0.0]*d, s_float(d, 0))[0])
        print("complete", d, beta_G2(d, d-1, [0.0] + [float(d)]*(d-1),
                                     s_float(d, d-1))[0], (d-1)/(d+1))
