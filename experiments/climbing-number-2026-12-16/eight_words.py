"""Second reading of Theorem 2 (eight words in the free group, climbing number >= 1/1000).

    python3 eight_words.py [part ...]
    parts: words control exact random weights powers steps sharp search ratio     default: all but ratio

Words are strings read from right to left as moves; A = a^(-1), B = b^(-1).
Only the standard library.  Each part takes a few seconds."""
import math, random, sys, time
from fractions import Fraction as Q
from itertools import permutations, product

S = "Aba"                                    # s = a^-1 b a : first a, then b, then a^-1
INV = {"a": "A", "A": "a", "b": "B", "B": "b"}
def inv(w): return "".join(INV[c] for c in reversed(w))
def red(w):
    out = []
    for c in w:
        if out and out[-1] == INV[c]: out.pop()
        else: out.append(c)
    return "".join(out)
BK = ["b" + S, "B" + S, "bb" + S, "BB" + S]  # b^k s
W2, W3, W4 = "b" + inv(S), "B" + inv(S), "bAAba"
WORDS = ["a"] + BK + [W2, W3, W4]
rnd = random.Random(20261216)

def perm_inv(p):
    q = [0] * len(p)
    for i, j in enumerate(p): q[j] = i
    return q
def letters(a, b): return {"a": a, "b": b, "A": perm_inv(a), "B": perm_inv(b)}
def ev(w, g, n):
    p = list(range(n))
    for c in reversed(w):
        t = g[c]; p = [t[i] for i in p]
    return p
def rand_h(n):
    k = rnd.choice([2, 3, 4, n, 3 * n])      # small k: many ties
    return [rnd.randrange(k) for _ in range(n)]
def rand_perm(n):
    p = list(range(n))
    if rnd.random() < .5: rnd.shuffle(p); return p
    q = p[:]; rnd.shuffle(q)                 # short cycles, fixed points included
    i = 0
    while i < n:
        l = min(rnd.choice([1, 2, 3, 3, 4, 5]), n - i)
        for j in range(l): p[q[i + j]] = q[i + (j + 1) % l]
        i += l
    return p

# ---------------------------------------------------------------- one action, one function
def analyse(a, b, h, wt=None):
    """All sets of steps (i)-(iv).  Checks each inclusion point by point and returns weights."""
    n = len(a); g = letters(a, b); X = range(n)
    w = (lambda T: len(T)) if wt is None else (lambda T: math.fsum(wt[i] for i in T))
    P = {u: ev(u, g, n) for u in WORDS}
    s, A, B = ev(S, g, n), g["A"], g["B"]
    rise = {u: {x for x in X if h[P[u][x]] > h[x]} for u in WORDS}
    fall = {u: {x for x in X if h[P[u][x]] < h[x]} for u in WORDS}
    b2 = [b[b[x]] for x in X]; B2 = [B[B[x]] for x in X]
    M = {x for x in X if h[b[x]] < h[x] and h[B[x]] < h[x] and h[b2[x]] < h[x] and h[B2[x]] < h[x]}
    bM, bbM = {b[x] for x in M}, {b2[x] for x in M}
    assert not (M & bM or M & bbM or bM & bbM), "(i) disjoint"
    Us = {x for x in X if h[s[x]] > h[x]}; Ds = {x for x in X if h[s[x]] < h[x]}
    Ub = {x for x in X if h[b[x]] > h[x]}; Db = {x for x in X if h[b[x]] < h[x]}
    UB = {x for x in X if h[B[x]] > h[x]}
    Ua = {x for x in X if h[a[x]] > h[x]}; Da = {x for x in X if h[a[x]] < h[x]}
    assert Us <= {x for x in X if s[x] in M}.union(*(rise[u] for u in BK)), "(i)"
    assert all(P[W2][s[x]] == b[x] and P[W3][s[x]] == B[x] and P[W4][x] == b[A[s[x]]] for x in X)
    assert Ub <= Us | {x for x in X if s[x] in rise[W2]}, "(ii) b"
    assert UB <= Us | {x for x in X if s[x] in rise[W3]}, "(ii) b^-1"
    assert Db == {B[x] for x in UB}
    assert Ds <= Db | {x for x in X if s[x] in rise[W2]}, "(iii)"
    for x in X:                              # (iv), fall of a at A[u], u = sx
        u = s[x]
        if A[u] in Da: assert x in rise[W4] or x in Ds or A[u] in Db, "(iv)"
    r = [w(rise["a"]), sum(w(rise[u]) for u in BK), w(rise[W2]), w(rise[W3]), w(rise[W4])]
    return dict(n=n, r=r, R=sum(r), alpha=w(Us), beta=w(Ds), ca=w(Ua) + w(Da), cb=w(Ub) + w(Db),
                upb=w(Ub), dnb=w(Db), dna=w(Da), M=w(M), falls=sum(w(fall[u]) for u in WORDS))

def weights_ok(d, one, e=0.0):
    """The chain of inequalities between weights; `one` = total weight, e = error unit (0: exact)."""
    r0, r1, r2, r3, r4 = d["r"]; al, be, R = d["alpha"], d["beta"], d["R"]; t = 1e-12 if e else 0
    assert 3 * d["M"] <= one + 3 * e + t
    assert 3 * (al - r1) <= one + 12 * e + t
    assert d["upb"] <= al + r2 + 3 * e + t and d["dnb"] <= al + r3 + 4 * e + t
    assert be <= r2 + al + r3 + 7 * e + t
    assert d["dna"] <= r4 + be + al + r3 + 12 * e + t
    assert d["cb"] <= 2 * al + r2 + r3 + 7 * e + t
    assert d["ca"] <= r0 + r4 + 2 * al + r2 + 2 * r3 + 19 * e + t
    assert 3 * max(d["ca"], d["cb"]) <= 2 * one + 6 * R + 81 * e + t      # inequality (1)

# ---------------------------------------------------------------- parts
def words():
    for w in WORDS: assert red(w) == w and w[-1] == "a" and w[0] != "A", w
    assert len(set(WORDS)) == 8
    na = sum(w.count("a") + w.count("A") for w in WORDS); nb = sum(map(len, WORDS)) - na
    assert red(BK[2] + inv(BK[0])) == "b"
    for _ in range(20000):
        v = "".join(rnd.choice(WORDS) for _ in range(rnd.randrange(1, 9)))
        assert red(v) == v and v[-1] == "a" and v[0] != "A"
    c = Q(1, 3) - Q(135335284, 10**9)        # exp(-2) = 0.1353352832...
    print("words: reduced, in S_a, generate F; letters a:", na, " b:", nb)
    y = min((k / 1000 for k in range(1200, 5000)), key=lambda y: y / (1 / 3 - math.exp(-y)))
    q = 2 * y / (1 / 3 - math.exp(-y))
    print("words: min of 2y/(1/3-exp(-y)) = %.4f at y = %.2f   times 32 = %.2f" % (q, y, 32 * q))
    print("words: 6/(1/3-exp(-2)) = %.4f   times 32 = %.2f   30.4*32 = %.1f"
          % (float(6 / c), float(192 / c), 30.4 * 32))
    def comp(f, g): return (f[0] * g[0], f[0] * g[1] + f[1])               # (m,r): y -> m y + r
    def finv(f): return (1 / f[0], -f[1] / f[0])
    a, b = (Q(3), Q(1)), (Q(1), Q(1)); ab, ba = comp(a, b), comp(b, a)
    com = comp(ab, finv(ba)); w = comp(com, finv(ab))
    assert com == comp(comp(ab, finv(a)), finv(b))
    print("example: ab", *ab, " ba", *ba, " [a,b]", *com, " w", *w, "(slope, value at 0)")
    # image of the semigroup of P in Z^2: is it everything?
    v = {(u.count("a") - u.count("A"), u.count("b") - u.count("B")) for u in WORDS}
    seen = set(v); todo = list(v)
    while todo:
        p = todo.pop()
        for q in v:
            t = (p[0] + q[0], p[1] + q[1])
            if max(map(abs, t)) <= 12 and t not in seen: seen.add(t); todo.append(t)
    print("abelian image of P:", sorted(v), " +-e1, +-e2, 0 reached:",
          all(t in seen for t in [(1, 0), (-1, 0), (0, 1), (0, -1), (0, 0)]))

def weak_orders(n):
    for h in product(range(n), repeat=n):
        if set(h) == set(range(max(h) + 1)): yield h
def exact():
    """All pairs of permutations and all weak orders for n <= 4."""
    for n in range(1, 5):
        cnt = 0; best = None; ratio = None; hs = list(weak_orders(n))
        for a in permutations(range(n)):
            for b in permutations(range(n)):
                for h in hs:
                    d = analyse(a, b, h); weights_ok(d, n); cnt += 1
                    v = Q(max(d["ca"], d["cb"]) - 2 * d["R"], n)
                    if best is None or v > best: best = v
                    if d["falls"]:
                        q = Q(d["R"], d["falls"])
                        if ratio is None or q < ratio: ratio = q
        print(f"exact n={n}: {cnt} triples, no failure; max(c - 2R) = {best}; least rises/falls = {ratio}")

def rand(sec=2.5):
    t = time.process_time(); cnt = 0; best = -9.0
    while time.process_time() - t < sec:
        n = rnd.choice([2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 21, 30])
        d = analyse(rand_perm(n), rand_perm(n), rand_h(n)); weights_ok(d, n); cnt += 1
        best = max(best, (max(d["ca"], d["cb"]) - 2 * d["R"]) / n)
    print(f"random: {cnt} triples with n <= 30, steps (i)-(iv) and (1) hold; max(c - 2R) = {best:.4f}")

def weights(sec=1.0):
    """Non-uniform weights: (1) with the explicit error 27 e, e = largest change of the weight."""
    t = time.process_time(); cnt = 0; es = []
    while time.process_time() - t < sec:
        n = rnd.choice([3, 5, 8, 12, 20]); a, b = rand_perm(n), rand_perm(n); k = rnd.choice([.01, .1, 1, 3])
        wt = [math.exp(k * rnd.gauss(0, 1)) for _ in range(n)]; z = math.fsum(wt); wt = [x / z for x in wt]
        e = max(sum(abs(wt[p[i]] - wt[i]) for i in range(n)) / 2 for p in (a, b))
        weights_ok(analyse(a, b, rand_h(n), wt), 1.0, e); cnt += 1; es.append(e)
    es.sort(); print(f"weights: {cnt} weighted triples hold with error 27e; median e = {es[len(es)//2]:.3f}")

def powers(sec=1.5):
    """H = lexicographic order on X^L: weight of change 1-(1-c)^L, rises <= L R, and (1) for H."""
    t = time.process_time(); cnt = 0
    while time.process_time() - t < sec:
        n, L = rnd.choice([(2, 2), (3, 2), (4, 2), (5, 2), (2, 3), (3, 3), (4, 3), (2, 5)])
        a, b, h = rand_perm(n), rand_perm(n), rand_h(n); d = analyse(a, b, h)
        pts = list(product(range(n), repeat=L)); ix = {p: i for i, p in enumerate(pts)}
        a2, b2 = ([ix[tuple(p[i] for i in q)] for q in pts] for p in (a, b))
        rank = {v: i for i, v in enumerate(sorted({tuple(h[i] for i in q) for q in pts}))}
        D = analyse(a2, b2, [rank[tuple(h[i] for i in q)] for q in pts]); weights_ok(D, n**L)
        for k in ("ca", "cb"): assert D[k] == n**L - (n - d[k])**L
        assert D["R"] <= L * d["R"] * n**(L - 1); cnt += 1
    print(f"powers: {cnt} cases, change = 1-(1-c)^L exactly, rises(H) <= L R, (1) holds for H")

def counts(a, b, h):
    """(rises, falls, max(c_a, c_b)) times n, by a second way of counting."""
    n = len(a); g = letters(a, b); R = F = 0
    for w in WORDS:
        for x, y in enumerate(ev(w, g, n)):
            if h[y] > h[x]: R += 1
            elif h[y] < h[x]: F += 1
    return R, F, max(sum(h[p[x]] != h[x] for x in range(n)) for p in (a, b))

def anneal(n, score, sec):
    """Local search: swap two values of a or of b, or change one value of h (ties allowed)."""
    a, b, h = rand_perm(n), rand_perm(n), rand_h(n)
    cur = score(a, b, h); best = (cur, a[:], b[:], h[:]); t0 = time.process_time(); k = 0
    while True:
        f = (time.process_time() - t0) / sec
        if f >= 1: return best, k
        T = .6 * (1 - f)**2 + 1e-3; k += 1; j = rnd.randrange(3); x, y = rnd.randrange(n), rnd.randrange(n)
        if j < 2: p = (a, b)[j]; p[x], p[y] = p[y], p[x]
        else: old = h[x]; h[x] = h[y] + rnd.choice([-1, 0, 0, 1]) if rnd.random() < .7 else rnd.randrange(n)
        new = score(a, b, h)
        if new >= cur or rnd.random() < math.exp((new - cur) / T):
            cur = new
            if cur > best[0]: best = (cur, a[:], b[:], h[:])
        elif j < 2: p[x], p[y] = p[y], p[x]
        else: h[x] = old

SLACK = {                                    # left side minus right side of each step, times n (or 3n)
    "(i)   3(alpha-r1)-1": lambda d: 3 * (d["alpha"] - d["r"][1]) - d["n"],
    "(ii)  up_b-alpha-r2": lambda d: d["upb"] - d["alpha"] - d["r"][2],
    "(ii)  dn_b-alpha-r3": lambda d: d["dnb"] - d["alpha"] - d["r"][3],
    "(iii) beta-alpha-r2-r3": lambda d: d["beta"] - d["alpha"] - d["r"][2] - d["r"][3],
    "(iv)  dn_a-beta-alpha-r3-r4": lambda d: d["dna"] - d["beta"] - d["alpha"] - d["r"][3] - d["r"][4]}
def steps(sec=0.35):
    """Try to violate each step alone.  A flat h gives 0 in (ii)-(iv), so those states pay extra."""
    for name, f in SLACK.items():
        res = []
        for n in (6, 9, 12):
            def score(a, b, h):
                d = analyse(a, b, h); return f(d) - 3 * max(0, n // 3 - d["dnb"] - d["upb"])
            (v, a, b, h), k = anneal(n, score, sec); d = analyse(a, b, h); weights_ok(d, n)
            res.append((n, f(d), max(d["ca"], d["cb"])))
        print("steps", name, " (n, largest slack found, nc):", *res)

def sharp():
    """Step (i) cannot be improved: alpha - r_1 = 1/3 - 1/J on 3J^2 points.

    b has J cycles of length 3J, the levels j = 1..J.  On level j every third point has h = 2j, the
    others 2j-1.  s goes from level to level: low point, high point, low point, next level below, and
    from the lowest level back to the top."""
    for J in (3, 5, 10, 20, 40):
        L = 3 * J; pt = lambda j, i: (j - 1) * L + i % L
        b = [pt(j, i + 1) for j in range(1, J + 1) for i in range(L)]
        h = [2 * j - (i % 3 != 0) for j in range(1, J + 1) for i in range(L)]
        a = [0] * (J * L)
        for r in range(J):
            cyc = [pt(j, 3 * r + e) for j in range(J, 0, -1) for e in (1, 0, 2)]
            for k, x in enumerate(cyc): a[x] = pt(r + 1, k)          # a s = b a
        d = analyse(a, b, h); weights_ok(d, J * L)
        assert Q(d["alpha"] - d["r"][1], J * L) == Q(1, 3) - Q(1, J)
        print(f"sharp J={J}: n = {J*L}, alpha - r_1 = {(d['alpha']-d['r'][1])/J/L:.4f} (bound 1/3), "
              f"c = {max(d['ca'], d['cb'])/J/L:.3f}, R = {d['R']/J/L:.3f}")

def search(sec=0.5, sizes=(3, 4, 5, 6, 7, 8, 9, 12, 18)):
    """Try to violate (1) by local search among the states with c > 2/3 (the others cannot)."""
    out = []
    for n in sizes:
        def score(a, b, h):                  # 3n(c - 2/3 - 2R), and a penalty for c <= 2/3
            R, F, c = counts(a, b, h); return 3 * c - 2 * n - 6 * R - 4 * max(0, 2 * n + 1 - 3 * c)
        (v, a, b, h), k = anneal(n, score, sec); d = analyse(a, b, h); weights_ok(d, n)
        c = max(d["ca"], d["cb"]); out.append(f"{n}: c={c}/{n} R={d['R']}/{n} {(3*c-2*n-6*d['R'])/3/n:+.3f}")
    print("search, best c-2/3-2R for each n:", "; ".join(out))

def control():
    """False versions must be caught, the true one not.  And one good example, counted twice."""
    global BK, WORDS
    keep = BK, WORDS
    for name, bk in (("true words", BK), ("b^2 s in place of b^-2 s", [BK[0], BK[1], BK[2], BK[2]])):
        BK = bk; WORDS = ["a"] + BK + [W2, W3, W4]; k = 0; msg = "not caught in"
        while k < 20000 and msg[0] == "n":
            n = rnd.choice([3, 4, 5, 6, 8]); k += 1
            try: weights_ok(analyse(rand_perm(n), rand_perm(n), rand_h(n)), n)
            except AssertionError as e: msg = f"fails at step {e} after"
        print("control:", name, msg, k, "cases")
    BK, WORDS = keep
    a = [15, 14, 18, 2, 4, 11, 19, 7, 16, 13, 0, 17, 12, 3, 6, 8, 10, 9, 1, 5]
    b = [0, 6, 19, 15, 16, 9, 18, 13, 7, 5, 10, 12, 17, 8, 1, 2, 4, 11, 14, 3]
    h = [11, 8, 10, 12, 22, 20, 5, 21, 2, 14, 12, 20, 17, 13, 7, 3, 1, 15, 9, 21]
    d = analyse(a, b, h); R, F, c = counts(a, b, h); assert (R, F) == (d["R"], d["falls"])
    print(f"control: an action on 20 points with rises/falls = {R}/{F} = {R/F:.4f}, so kappa is at most this")

def ratio(sec=2.0, sizes=(4, 6, 8, 10, 12, 16, 20, 24)):
    """Small rises/falls: each value is an upper bound for the climbing number."""
    def score(a, b, h):
        R, F, c = counts(a, b, h); return -12.0 * R / F if F else -12.0
    for n in sizes:
        (v, a, b, h), k = anneal(n, score, sec); R, F, c = counts(a, b, h)
        if F: print(f"ratio n={n}: rises/falls = {R}/{F} = {R/F:.4f}, c/R = {c/R:.2f}  a={a} b={b} h={h}")

if __name__ == "__main__":
    PARTS = dict(words=words, control=control, exact=exact, random=rand, weights=weights, powers=powers,
                 steps=steps, sharp=sharp, search=search, ratio=ratio)
    t0 = time.process_time()
    for p in sys.argv[1:] or [p for p in PARTS if p != "ratio"]: PARTS[p]()
    print("cpu seconds: %.1f" % (time.process_time() - t0))
