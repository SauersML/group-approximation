"""Small checks for the page on the limit space. Pure Python, no libraries.
Letters 0..d-1; Y = first a letters, F = next b letters; words are tuples, first letter first.
(1) the Schreier graph of level n is the line graph of Delta_n;
(2) conductance of Delta_n between all E-ends and all A-ends is (1/a+1/b)^(-n);
(3) a word in Q * m(Q) that is trivial in G although its image under m(q) -> q is not trivial;
(4) the element supported behind two letters used for the self-copies."""
import itertools, random, sys
from fractions import Fraction

random.seed(1)


def words(d, n):
    return list(itertools.product(range(d), repeat=n))


def ends(w, a, b):
    """names of the A-end and the E-end of the edge w of Delta_n"""
    A = ("A", w[1:])
    j = 0
    while j < len(w) and w[j] < a:
        j += 1
    if j == len(w):
        E = ("free E", w)                       # w in Y^n
    elif w[j] < a + b:
        if j == len(w) - 1:
            E = ("free A", w)                   # w in Y^(n-1) F
        else:
            E = ("E", w[:j + 1], w[j + 2:])     # letter number j+2 is forgotten
    else:
        E = ("blank", w)
    return A, E


def mul(p, q):                                  # (p*q)(x) = p(q(x))
    return tuple(p[i] for i in q)


def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def even(p):
    return sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2 == 0


def act(g, w, a, b):
    """g = list of (kind, perm), rightmost acts first; kind 'q' or 'm'"""
    w = list(w)
    for k, p in reversed(g):
        if k == "q":
            if w:
                w[0] = p[w[0]]
        else:
            j = 0
            while j < len(w) and w[j] < a:
                j += 1
            if j + 1 < len(w) and w[j] < a + b:
                w[j + 1] = p[w[j + 1]]
    return tuple(w)


def linegraph(d, a, b, n):
    alt = [p for p in itertools.permutations(range(d)) if even(p)]
    gens = [[(k, p)] for k in "qm" for p in alt]
    W = words(d, n)
    share = {}
    for w in W:
        for e in ends(w, a, b):
            share.setdefault(e, []).append(w)
    nb = {w: set() for w in W}
    for l in share.values():
        for u in l:
            nb[u].update(l)
    for w in W:
        nb[w].discard(w)
        real = {act(g, w, a, b) for g in gens} - {w}
        if real != nb[w]:
            return False
    return True


def conductance(d, a, b, n):
    """all E-ends at potential 0, all A-ends at potential 1, unit resistors; exact"""
    E = [ends(w, a, b) for w in words(d, n)]
    fixed = lambda v: 0 if v[0] == "free E" else 1 if v[0] == "free A" else None
    vs = sorted({v for e in E for v in e if fixed(v) is None and v[0] != "blank"}, key=repr)
    if n == 1:
        pass
    ix = {v: i for i, v in enumerate(vs)}
    N = len(vs)
    M = [dict() for _ in range(N)]
    rhs = [Fraction(0)] * N
    for u, v in E:
        if "blank" in (u[0], v[0]):
            continue
        for s, t in ((u, v), (v, u)):
            if s in ix:
                i = ix[s]
                M[i][i] = M[i].get(i, 0) + Fraction(1)
                if t in ix:
                    M[i][ix[t]] = M[i].get(ix[t], 0) - Fraction(1)
                else:
                    rhs[i] += fixed(t)
    for i in range(N):                          # sparse elimination
        piv = M[i][i]
        for k in range(i + 1, N):
            if i in M[k]:
                c = M[k].pop(i) / piv
                for j, x in M[i].items():
                    if j != i:
                        M[k][j] = M[k].get(j, 0) - c * x
                rhs[k] -= c * rhs[i]
    x = [Fraction(0)] * N
    for i in reversed(range(N)):
        x[i] = (rhs[i] - sum(c * x[j] for j, c in M[i].items() if j > i)) / M[i][i]
    pot = lambda v: x[ix[v]] if v in ix else fixed(v)
    return sum((pot(u) - pot(v)) ** 2 for u, v in E if "blank" not in (u[0], v[0]))


def ginv(g):
    return [(k, inv(p)) for k, p in reversed(g)]


def comm(g, h):
    return g + h + ginv(g) + ginv(h)


def trivial(g, d, a, b, n):
    return all(act(g, w, a, b) == w for w in words(d, n))


def fold(g, d):
    r = tuple(range(d))
    for _, p in g:
        r = mul(r, p)
    return r


def kind(x, a, b):
    return 0 if x < a else 1 if x < a + b else 2


def relation(d, a, b, n):
    """iterated commutator of words t_x whose section at the letter x is the trivial word"""
    alt = [p for p in itertools.permutations(range(d)) if even(p)]
    for _ in range(200):
        total = None
        for x in range(d):
            while True:
                z, z2, q = (random.choice(alt) for _ in range(3))
                if kind(inv(z)[x], a, b) == kind(inv(z2)[x], a, b) and z != z2:
                    break
            t = [("q", z), ("m", q), ("q", inv(z)), ("q", z2), ("m", inv(q)), ("q", inv(z2))]
            total = t if total is None else comm(total, t)
        if fold(total, d) != tuple(range(d)):
            return len(total), trivial(total, d, a, b, n)
    return None


def twoletters(d, a, b, n):
    """[m(q), z m(r) z^-1] m([q,r])^-1 for the 3-cycle z = (y f x3) is supported behind two letters"""
    alt = [p for p in itertools.permutations(range(d)) if even(p)]
    y, f, x3 = 0, a, (1 if a > 1 else a + 1)
    z = list(range(d)); z[y], z[f], z[x3] = f, x3, y
    z = tuple(z)
    zi = inv(z)
    bad = {x for x in range(d) if kind(x, a, b) != kind(zi[x], a, b)}
    for _ in range(5):
        q, r = random.choice(alt), random.choice(alt)
        c = mul(mul(q, r), mul(inv(q), inv(r)))
        g = comm([("m", q)], [("q", z), ("m", r), ("q", zi)]) + [("m", inv(c))]
        for w in words(d, n):
            if act(g, w, a, b) != w and w[0] not in bad:
                return False
    return sorted(bad)


for d, a, b in ((5, 2, 3), (6, 2, 3), (5, 3, 2), (5, 1, 4)):
    print((d, a, b), "line graph:", [linegraph(d, a, b, n) for n in (1, 2, 3)], flush=True)
for d, a, b in ((5, 2, 3), (6, 2, 3), (5, 2, 2)):
    print((d, a, b), "conductance:", [str(conductance(d, a, b, n)) for n in (1, 2, 3)],
          "expected factor", 1 / (Fraction(1, a) + Fraction(1, b)), flush=True)
print("two letters:", twoletters(5, 2, 3, 4), twoletters(5, 3, 2, 4), flush=True)
print("relation (length, trivial on level 4):", relation(5, 2, 3, 4), flush=True)
