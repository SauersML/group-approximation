"""Small check of the Bartholdi-Mitrofanov table, with u and with the partner p."""
import itertools

E = ()


def inv(w):
    return tuple((s, -e) for s, e in reversed(w))


def w(*names):
    return tuple((n[1:], -1) if n[0] == "-" else (n, 1) for n in names)


def table(instr, states):
    """instr: state -> (type, targets).  Returns letters, generators, phi."""
    A = ["0", "1", "d1", "d2"]
    S = ["x", "y", "sd", "t", "u", "p", "q"]
    P = {}
    P["0", "sd"] = (E, "d1")
    P["d1", "sd"] = (E, "0")
    P["d2", "sd"] = (E, "d2")
    for d in ("d1", "d2"):
        for g in ("x", "y"):
            P[d, g] = (E, d)
    P["d1", "t"] = (E, "d2")
    P["d2", "t"] = (E, "d1")
    for i in states:
        ty, tg = instr[i]
        S.append(i)
        L = [i + "_%d" % k for k in range(1, 6)]
        if ty == "I":
            j = tg[0]
            A += L[:1]
            P["0", i] = (w(j), L[0])
            P[L[0], i] = (E, "0")
            P[L[0], "x"] = (w("x", "x"), L[0])
            P[L[0], "y"] = (w("y"), L[0])
        elif ty == "IX":
            j, k = tg
            A += L[:2]
            P["0", i] = (w(k), L[0])
            P[L[0], i] = (E, "0")
            P[L[0], "x"] = (w("-" + k, j, "x"), L[1])
            P[L[1], "x"] = (w("-x", "-" + j, k, "x"), L[0])
            P[L[0], "y"] = (w("y"), L[0])
            P[L[1], "y"] = (w("y"), L[1])
        elif ty == "VI":
            j = tg[0]
            a, b = "a" + i, "b" + i
            S += [a, b]
            A += L
            P[L[0], "x"] = (w("-x", "-" + b, "x", b, "x"), L[0])
            P[L[1], "x"] = (E, L[2])
            P[L[2], "x"] = (w("x"), L[1])
            P[L[3], "x"] = (w("x", "x"), L[3])
            P[L[4], "x"] = (w("y"), L[4])
            P[L[0], "y"] = (w("-x", "y", "x"), L[0])
            P[L[1], "y"] = (w("y"), L[1])
            P[L[3], "y"] = (w("y"), L[3])
            P[L[4], "y"] = (w("x"), L[4])
            P["0", i] = (w(a, b, "x"), L[0])
            P[L[0], i] = (E, "0")
            P["0", a] = (w(a), L[1])
            P[L[1], a] = (E, "0")
            P[L[1], b] = (w(b), L[3])
            P[L[2], b] = (w("-" + a, j), L[4])
            P[L[3], b] = (E, L[1])
            P[L[4], b] = (E, L[2])
    for g in S:
        if g not in ("u", "p", "q"):
            P["1", g] = (E, "1")
    for a in A:
        P[a, "u"] = (w("u"), {"0": "1", "1": "0"}[a]) if a in "01" else (E, a)
        P[a, "p"] = {"0": (w("p"), "0"), "1": (w("q"), "1")}.get(a, (E, a))
        P[a, "q"] = (E, {"0": "1", "1": "0"}.get(a, a))
    for g in S:
        for a in A:
            P.setdefault((a, g), (w(g), a))
        assert sorted(P[a, g][1] for a in A) == sorted(A), g
    Q = {}
    for (a, g), (s, b) in P.items():
        Q[a, g, 1] = (s, b)
        Q[b, g, -1] = (inv(s), a)
    return A, S, Q


def red(v):
    o = []
    for s, e in v:
        if o and o[-1] == (s, -e):
            o.pop()
        else:
            o.append((s, e))
    return tuple(o)


def act(Q, X, v):
    out = []
    for a in X:
        sec = []
        for s, e in v:
            r, a = Q[a, s, e]
            sec += r
        v = red(sec)
        out.append(a)
    return tuple(out)


def moved(A, Q, v, n):
    return [X for X in itertools.product(A, repeat=n) if act(Q, X, v) != X]


def comm(g, h):
    return red(g + h + inv(g) + inv(h))


def test(name, instr, start, n, depth):
    st = list(instr)
    A, S, Q = table(instr, st)
    h = w(start, "x") + w("y") * 2 ** n
    g = h + w("t") + inv(h)
    z = act(Q, ("0",) * depth, g)
    mu = moved(A, Q, comm(g, w("u")), 3)
    mp = 0
    for d in range(1, 6 if len(A) < 8 else 5):
        mp += len(moved(A, Q, comm(g, w("p")), d))
    print(name, "| 0^m ->", "".join(c if len(c) == 1 else "[" + c + "]" for c in z))
    print("   [g,u] moves", len(mu), "words of length 3; [g,p] moves", mp, "short words")
    # words 0^m 1 c with long m
    bad = 0
    for m in range(depth):
        for c in A:
            X = ("0",) * m + ("1", c, "0", "1")
            bad += act(Q, X, comm(g, w("p"))) != X
    print("   [g,p] moves", bad, "of the words 0^m 1 c 0 1, m <", depth)


test("loop I (never halts)", {"s": ("I", ["s"])}, "s", 0, 7)
test("swap loop VI (never halts)", {"s": ("VI", ["s"])}, "s", 1, 9)
test("I then halt", {"s": ("I", ["sd"])}, "s", 0, 7)
test("swap then halt", {"s": ("VI", ["sd"])}, "s", 0, 7)
P = {"s": ("VI", ["r"]), "r": ("IX", ["sd", "r"])}
for n in range(4):
    test("swap, count down n=%d, halt" % n, P, "s", n, 9)
R = {"s": ("VI", ["r"]), "r": ("IX", ["q0", "r"]), "q0": ("IX", ["q0", "q0"])}
test("swap, count down, loop", R, "s", 2, 9)
