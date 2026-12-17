"""Signs along characteristics.  c_i = lim e^{2t} x_i(t) is used as coordinate.

2E x_l = l x_l b_l + l x_l sum_j j x_j (b_j - b_{l+j}) - 1/2 sum_{i+j=l} ij x_i x_j th_ij
2E b_k = b_k - 1/2 k b_k^2 - 1/2 k sum_j j x_j Q_kj,   E = degree in c.
Prints how many coefficients of many expressions are > 0 and < 0.
"""
import sys
from collections import defaultdict
from fractions import Fraction as F

W = int(sys.argv[1])
Z = (0,) * W
WT = {}


def unit(i):
    return tuple(1 if j == i - 1 else 0 for j in range(W))


def add(a, b):
    return tuple(p + q for p, q in zip(a, b))


def wt(a):
    if a not in WT:
        WT[a] = sum((i + 1) * k for i, k in enumerate(a))
    return WT[a]


def mul(p, q, cap):
    r = defaultdict(F)
    q = sorted(((wt(b), b, d) for b, d in q.items() if d), key=lambda t: t[0])
    for a, c in p.items():
        if not c:
            continue
        wa = wt(a)
        for w, b, d in q:
            if wa + w > cap:
                break
            r[add(a, b)] += c * d
    return r


def lin(*t):
    r = defaultdict(F)
    for c, p in t:
        for a, v in p.items():
            r[a] += c * v
    return r


def deg(p, d):
    return {a: v for a, v in p.items() if sum(a) == d and v}


R = range(1, W + 1)
x = {l: {unit(l): F(1)} for l in R}
b = {k: {Z: F(2, k)} for k in R}


def rx(l):
    cap = W
    out = [(F(l), mul(x[l], b[l], cap))]
    for j in range(1, W - l + 1):
        out.append((F(l * j), mul(mul(x[l], x[j], cap), lin((1, b[j]), (-1, b[l + j])), cap)))
    for i in range(1, l):
        j = l - i
        th = lin((1, b[i]), (1, b[j]), (-1, b[l]))
        out.append((F(-i * j, 2), mul(mul(x[i], x[j], cap), th, cap)))
    return lin(*out)


def Q(k, j, cap):
    th = lin((1, b[k]), (1, b[j]), (-1, b[k + j]))
    return lin((1, mul(th, th, cap)), (-1, mul(b[k], b[k], cap)), (-1, mul(b[j], b[j], cap)))


def rb(k):
    cap = W - k
    out = [(F(1), b[k]), (F(-k, 2), mul(b[k], b[k], cap))]
    for j in range(1, W - k + 1):
        out.append((F(-k * j, 2), mul(x[j], Q(k, j, cap), cap)))
    return lin(*out)


for d in range(1, W + 1):
    if d > 1:
        new = {}
        for l in R:
            new[l] = {a: v / (2 * d - 2) for a, v in deg(rx(l), d).items()}
        for l in R:
            x[l].update(new[l])
    new = {}
    for k in R:
        # rhs of degree d without b^(d): b - k b^2/2 contributes b^(d)(1-2)
        new[k] = {a: v / (2 * d + 1) for a, v in deg(rb(k), d).items()}
    for k in R:
        b[k].update(new[k])


def inv(p, cap):
    c0 = p[Z]
    e = {a: -v / c0 for a, v in p.items() if a != Z}
    r, t = {Z: F(1)}, {Z: F(1)}
    for _ in range(cap):
        t = mul(t, e, cap)
        for a, v in t.items():
            r[a] = r.get(a, F(0)) + v
    return {a: v / c0 for a, v in r.items()}


def show(name, p, cap):
    v = [(wt(a), a, c) for a, c in p.items() if a != Z and wt(a) <= cap and c]
    f = lambda t: "-" if t is None else str({i + 1: k for i, k in enumerate(t[1]) if k}) + " " + str(t[2])
    print("%-24s const %-7s +%d -%d first+ %s first- %s" % (
        name, p.get(Z, 0), sum(1 for t in v if t[2] > 0), sum(1 for t in v if t[2] < 0),
        f(min([t for t in v if t[2] > 0], default=None)), f(min([t for t in v if t[2] < 0], default=None))))


def shift(p, l):  # p / c_l where possible
    u = unit(l)
    return {tuple(s - t for s, t in zip(a, u)): v for a, v in p.items() if a[l - 1]}


for l in range(1, 6):
    show("x_%d" % l, x[l], W)
    show("tail sum_{i>=%d} y_i" % l, lin(*[(i, x[i]) for i in R if i >= l]), W)
    show("sum_{i<=%d} y_i" % l, lin(*[(i, x[i]) for i in R if i <= l]), W)
    show("b_%d" % l, b[l], W - l)
    show("r_%d" % l, inv(b[l], W - l), W - l)
    show("m_%d = l x b" % l, mul(x[l], b[l], W), W)
    show("x_%d b^2" % l, mul(mul(x[l], b[l], W), b[l], W), W)
show("sum y/i^2", lin(*[(F(1, i), x[i]) for i in R]), W)
show("sum y/i", lin(*[(F(1), x[i]) for i in R]), W)
for i in range(1, 4):
    for j in range(i, 4):
        k = i + j
        cap = W - k
        th = lin((1, b[i]), (1, b[j]), (-1, b[k]))
        ri, rj, rk = inv(b[i], cap), inv(b[j], cap), inv(b[k], cap)
        show("theta %d %d" % (i, j), th, cap)
        show("Q %d %d" % (i, j), Q(i, j, cap), cap)
        show("Q r_i r_j %d %d" % (i, j), mul(mul(Q(i, j, cap), ri, cap), rj, cap), cap)
        show("sigma %d %d" % (i, j), lin((1, rk), (-1, ri), (-1, rj)), cap)
        show("b_k/b_i %d %d" % (k, i), mul(b[k], ri, cap), cap)
        show("b_i-b_k %d %d" % (i, k), lin((1, b[i]), (-1, b[k])), cap)
# inverse map c(x) by iteration
c = {l: {unit(l): F(1)} for l in R}


def subst(p):
    out = defaultdict(F)
    for a, v in p.items():
        t = {Z: v}
        for i, k in enumerate(a):
            for _ in range(k):
                t = mul(t, c[i + 1], W)
        for q, w in t.items():
            out[q] += w
    return out


for _ in range(W):
    c = {l: lin((1, {unit(l): F(1)}), (-1, subst({a: v for a, v in x[l].items() if sum(a) > 1}))) for l in R}
for l in range(1, 6):
    show("c_%d(x)" % l, c[l], W)
    show("sum_{i<=%d} i c_i(x)" % l, lin(*[(i, c[i]) for i in R if i <= l]), W)
    show("sum_{i>=%d} i c_i(x)" % l, lin(*[(i, c[i]) for i in R if i >= l]), W)
show("sum c_i(x)", lin(*[(1, c[i]) for i in R]), W)
show("sum c_i(x)/i", lin(*[(F(1, i), c[i]) for i in R]), W)
print("c_1 on x_1^n:", [str(c[1].get((n,) + Z[1:], 0)) for n in range(1, W + 1)])
print("x_1 on c_1^n:", [str(x[1].get((n,) + Z[1:], 0)) for n in range(1, W + 1)])
