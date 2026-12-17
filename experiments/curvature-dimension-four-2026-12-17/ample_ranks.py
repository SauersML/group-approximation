import itertools
import random

P = 1000003
PAIRS = list(itertools.combinations(range(4), 2))
SYM = [(i, j) for i in range(6) for j in range(i, 6)]
random.seed(5)


def rnd(n):
    return [random.randrange(1, P) for _ in range(n)]


def wedge(x, y):
    return [(x[i] * y[j] - x[j] * y[i]) % P for i, j in PAIRS]


def prod(u, w):
    return [(u[i] * w[j] + u[j] * w[i]) % P for i, j in SYM]


def rot(x, m):
    return [sum(m[i][j] * x[j] for j in range(4)) % P for i in range(4)]


def skew(c):
    m = [[0] * 4 for _ in range(4)]
    for (i, j), a in zip(PAIRS, c):
        m[i][j] = a % P
        m[j][i] = -a % P
    return m


def echelon(rows):
    rows = [r[:] for r in rows]
    piv = []
    k = 0
    n = len(rows[0]) if rows else 0
    for c in range(n):
        s = next((i for i in range(k, len(rows)) if rows[i][c] % P), None)
        if s is None:
            continue
        rows[k], rows[s] = rows[s], rows[k]
        iv = pow(rows[k][c], P - 2, P)
        rows[k] = [a * iv % P for a in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[k])]
        piv.append(c)
        k += 1
        if k == len(rows):
            break
    return rows[:k], piv


def rk(rows):
    return len(echelon(rows)[0]) if rows else 0


def null(rows, n):
    e, piv = echelon(rows)
    out = []
    for c in range(n):
        if c in piv:
            continue
        v = [0] * n
        v[c] = 1
        for r, q in zip(e, piv):
            v[q] = -r[c] % P
        out.append(v)
    return out


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % P


def comb(cs, rows):
    return [sum(c * r[k] for c, r in zip(cs, rows)) % P for k in range(len(rows[0]))]


ID = [[1 if i == j else 0 for j in range(4)] for i in range(4)]


def lam(z):
    return [prod(wedge(z, ID[i]), wedge(z, ID[j])) for i in range(4) for j in range(i, 4)]


def act(terms, m):
    out = [0] * 21
    for c, x, y in terms:
        w = wedge(x, y)
        u = [(a + b) % P for a, b in zip(wedge(rot(x, m), y), wedge(x, rot(y, m)))]
        q = prod(w, u)
        out = [(a + c * b) % P for a, b in zip(out, q)]
    return out


SQ = [(rnd(4), rnd(4)) for _ in range(20)]
CB = [prod(wedge(x, y), wedge(x, y)) for x, y in SQ]
UN = [skew([1 if i == k else 0 for i in range(6)]) for k in range(6)]
ACT = [[[2 * t % P for t in act([(1, x, y)], UN[k])] for x, y in SQ] for k in range(6)]
print("dim C", rk(CB))
KB = []
for _ in range(66):
    e, a = rnd(4), rnd(4)
    w = prod(wedge(e, a), wedge(e, a))
    KB.append([[e[k] * t % P for t in w] for k in range(4)])
print("dim K1", rk([sum(s, []) for s in KB]), "restricted", rk([sum(s[1:], []) for s in KB]))
z = ID[0]


def ann(rows):
    return null(rows, 21)


def scond(conds):
    rows = []
    for s in KB:
        r = []
        for v, an in conds:
            val = [sum(v[k] * s[k][t] for k in range(4)) % P for t in range(21)]
            r += [dot(val, y) for y in an]
        rows.append(r)
    return rk(rows)


def kernel_so(r, an):
    rows = []
    for k in range(6):
        val = comb(r, ACT[k])
        rows.append([dot(val, y) for y in an])
    return 6 - rk(rows)


def through(x, an):
    rows = []
    for y in an:
        rows.append([sum(x[k] * dot(ACT[k][i], y) for k in range(6)) % P for i in range(20)])
    return null(rows, 20)


for trial in range(3):
    a, b = rnd(4), rnd(4)
    e1, e2 = lam(z) + lam(a), lam(z) + lam(b)
    n1, n2, n12 = ann(e1), ann(e2), ann(e1 + e2)
    meet = null(n1 + n2, 21)
    cap = ann(meet)
    print("trial", trial, "E1", rk(e1), "E1+E2", rk(e1 + e2), "E1 cap E2", len(meet))
    f = [[0] + rnd(3) for _ in range(3)]
    v, w1, w2 = f
    print(" S on three vectors mod E1 (24)", scond([(q, n1) for q in f]))
    print(" S on three vectors mod E1 cap E2 (34)", scond([(q, cap) for q in f]))
    print(" S main stratum (30)", scond([(v, cap), (w1, n1), (w2, n2)]))
    k1 = [0] + null([a[1:]], 3)[0], [0] + null([a[1:]], 3)[1]
    k2 = [0] + null([b[1:]], 3)[0], [0] + null([b[1:]], 3)[1]
    common = [0] + null([a[1:], b[1:]], 3)[0]
    print(" S, xi1 = 0 on V2 (28)", scond([(k1[0], cap), (w1, n1), (k1[1], n2)]))
    o1 = next(q for q in k1 if rk([q, common]) == 2)
    o2 = next(q for q in k2 if rk([q, common]) == 2)
    print(" S, both special (26)", scond([(common, cap), (o2, n1), (o1, n2)]))
    print(" S, one and two vectors (26)", scond([(v, n1), (w1, n2), (w2, n2)]))
    x = rnd(6)
    sol = through(x, n1)
    r = comb(rnd(len(sol)), sol)
    print(" R with XR in E1: dimension", len(sol), "(11), kernel for such R", kernel_so(r, n1), "(1)")
    print(" random R: mod E1", kernel_so(rnd(20), n1), "(0), mod E1+E2", kernel_so(rnd(20), n12), "(1)")
    allx = [[dot(ACT[k][i], y) for i in range(20)] for k in range(6) for y in n12]
    print(" so.Y (at least 7)", rk(allx))
    plus = [(0, 5, 1), (1, 4, -1), (2, 3, 1)]
    for sg in (1, -1):
        us = []
        for _ in range(2):
            c = rnd(3)
            t = [0] * 6
            for h, (i, j, s) in zip(c, plus):
                t[i] = (t[i] + h) % P
                t[j] = (t[j] + sg * s * h) % P
            us.append(t)
        one = [[sum(us[0][k] * dot(ACT[k][i], y) for k in range(6)) % P for i in range(20)] for y in n12]
        two = one + [[sum(us[1][k] * dot(ACT[k][i], y) for k in range(6)) % P for i in range(20)] for y in n12]
        print(" one X of a factor on Y (5)", rk(one), " two (at least 6)", rk(two))
print("COMPLETE")
