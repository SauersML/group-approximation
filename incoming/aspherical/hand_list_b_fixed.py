"""Second list: a 2-complex L in Z^4 with a subcomplex L_1, made from a Moebius band and an annulus, and its check.

Only this text and the table are different from the first file. From "def unit" on, the two files are equal.
Coordinates (x1, x2, x3, x4). A box has two intervals and two numbers; it stands for all unit squares in it.
Usage: python3 -I hand_list_b_fixed.py OUTDIR   (OUTDIR must not exist; standard library, one core, stops itself after 15 min)
"""
import heapq
import itertools
import json
import os
import resource
import signal
import sys
import time
from fractions import Fraction

# ====================================================================== THE LIST

ABOUT = """SECOND LIST: 135 squares in L_1, 175 in L. All coordinates are doubled (one halving of the lattice), so the
program sees 540 and 700 unit squares. All tests below are made on the doubled list.
  K_B  (Moebius band Mb, annulus An, walls): three sheets at every edge of y, two at every other edge.
  L_1  no free edge, four sheets at y; connected; Euler characteristic 0; equivalent to the presentation complex of
       A = < x, y | y_1 y y_1^-1 = y^2 >, y_1 = x y x^-1.
  L    flag, when each square is cut into four triangles from its centre; contains L_1 as a full subcomplex; connected;
       Euler characteristic 0; one more generator s and one more relator, s x' s^-1 = y up to conjugation and signs, where
       x' = x y^n for some n (x -> x y^n is an automorphism of A);
       nearest-point lemma for every vertex, lattice edge and triangle, in exact numbers.
  K_2  (K_B with the two discs E_y and Q_w): the complement has the group Z, a small circle around E_y generates it, a
       small circle around Q_w is trivial.
  Solid 1 and solid 2 (the insides of the two tubes): the boundary is a sphere, the two ends are disjoint and lie in it,
       and the solid meets the rest only in the corners of its ends.
  All parts: no square occurs twice.
Cases that must be rejected: four wrong relations, and a wrong list (an annulus from y to y).
NOT tested: that neighbourhoods and the exchange of pieces behave as the proof says. Those are arguments.
Names in the output: E_y = "collar" + s, Q_w = H = "Q", Mb = "strip", An = "tray", walls = "product"."""
print(ABOUT, flush=True)


def twice(box):
    return tuple(2 * x if isinstance(x, int) else (2 * x[0], 2 * x[1]) for x in box)


# y is the boundary of [0,3] x [0,2] at x3 = x4 = 0; E0 is its edge from (1,0) to (2,0), YM the rest
E0 = ((1, 2), 0)
YM = [((0, 1), 0), ((2, 3), 0), ((0, 3), 2), (0, (0, 2)), (3, (0, 2))]
Y = YM + [E0]
# c, the boundary of the Moebius band, in the coordinates x1, x2, x3 (28 edges)
C = [y + (t,) for y in YM for t in (1, -1)] + [
    ((1, 2), 1, 0), ((1, 2), -1, 0), (1, (-1, 0), 1), (1, -1, (0, 1)), (1, (0, 1), -1), (1, 1, (-1, 0)),
    (2, (-1, 0), -1), (2, -1, (-1, 0)), (2, (0, 1), 1), (2, 1, (0, 1))]
PARTS = {
    "product": [y + (0, (0, 1)) for y in Y] + [c + ((0, 1),) for c in C],                       # (y + c) x [0,1]
    "strip": [y + ((-1, 1), 0) for y in YM] + [                                                 # Mb x 0
        ((1, 2), (-1, 1), 0, 0), (1, (-1, 0), (0, 1), 0), (1, (0, 1), (-1, 0), 0), (2, (-1, 0), (-1, 0), 0),
        (2, (0, 1), (0, 1), 0)],
    "tray": [y + ((-1, 0), 1) for y in YM] + [                                                  # An x 1
        ((0, 1), (0, 1), 1, 1), ((2, 3), (0, 1), 1, 1), ((0, 3), (1, 2), 1, 1), ((1, 2), 1, (0, 1), 1),
        (1, (0, 1), (-1, 1), 1), (1, (-1, 0), (0, 1), 1), ((1, 2), (-1, 0), 0, 1), (2, (-1, 0), (-1, 0), 1)],
    "down": [], "last": [], "Q - H": [],                                                        # not needed here
    "collar": [y + (0, (-1, 0)) for y in Y] + [y + ((-1, 0), -1) for y in YM[:-1] + [E0]] + [   # E_y without Q_y
        (3, (0, 1), (-1, 0), -1), ((0, 3), (0, 2), -1, -1)],
}
S_HOLE = (3, (1, 2), (-1, 0), -1)                    # Q_y
H_HOLE = (3, 2, (-1, 0), (0, 1))                     # Q_w
SOLID1 = [((3, 4), 2, (-1, 0), (0, 1)), ((3, 4), (2, 4), (-1, 0), 0), ((3, 4), 4, (-1, 0), (-1, 0)),
          ((3, 4), (1, 4), (-1, 0), -1)]
# a disc with boundary x and a disc with boundary y x 1, without the squares Q' and Q''
E_X = [(3, (2, 3), 0, (-1, 0))] + [y + (0, (1, 2)) for y in Y] + [((0, 3), (0, 1), 0, 2), ((0, 2), (1, 2), 0, 2)]
E_HOLE = (3, (3, 4), 0, (-1, 0))                     # Q'
G_HOLE = ((2, 3), (1, 2), 0, 2)                      # Q''
SOLID2 = [(3, (3, 4), (0, 1), (-1, 2)), ((2, 3), (1, 4), (0, 1), 2)]

Y, E_X, SOLID1, SOLID2 = ([twice(b) for b in boxes] for boxes in (Y, E_X, SOLID1, SOLID2))
PARTS = {n: [twice(b) for b in boxes] for n, boxes in PARTS.items()}
S_HOLE, H_HOLE, E_HOLE, G_HOLE = (twice(b) for b in (S_HOLE, H_HOLE, E_HOLE, G_HOLE))


# for the wrong list: a path in the last two coordinates that meets L_1 only in its ends
WRONG = [twice(p) for p in ((0, (1, 2)), ((0, 3), 2), (3, (-2, 2)), ((0, 3), -2), (0, (-2, -1)))]


def unit(box):
    """unit cells of a box: (lowest corner, directions)"""
    dirs = tuple(k for k in range(4) if isinstance(box[k], tuple))
    spans = [range(*b) if isinstance(b, tuple) else (b,) for b in box]
    return [(p, dirs) for p in itertools.product(*spans)]


def shift(p, k, n=1):
    return p[:k] + (p[k] + n,) + p[k + 1:]


def boundary(cells):
    """faces that lie in exactly one of the cells"""
    n = {}
    for p, d in cells:
        for k in d:
            rest = tuple(j for j in d if j != k)
            for q in (p, shift(p, k)):
                n[q, rest] = n.get((q, rest), 0) + 1
    return {f for f, c in n.items() if c == 1}


T0 = time.time()
LOG = None
FAILED = []


def log(*a):
    line = f"[{time.time() - T0:6.1f}s] " + " ".join(str(x) for x in a)
    print(line, flush=True)
    if LOG:
        LOG.write(line + "\n")
        LOG.flush()


def say(name, good, extra=""):
    if not good:
        FAILED.append(name)
    log("ok  " if good else "FAIL", name, extra)


def edges_of(sq):
    return {e for p, (i, j) in sq for e in ((p, i), (p, j), (shift(p, j), i), (shift(p, i), j))}


def corners_of(ed):
    return {q for p, k in ed for q in (p, shift(p, k))}


def degrees(sq):
    n = {}
    for p, (i, j) in sq:
        for e in ((p, i), (p, j), (shift(p, j), i), (shift(p, i), j)):
            n[e] = n.get(e, 0) + 1
    return n


# ====================================================================== PICTURE

def build():
    parts = {n: [c for b in boxes for c in unit(b)] for n, boxes in PARTS.items()}
    s, h = set(unit(S_HOLE)), set(unit(H_HOLE))
    e, g = set(unit(E_HOLE)), set(unit(G_HOLE))
    for n, solid, ends in (("tube1", SOLID1, s | h), ("tube2", SOLID2, e | g)):
        cubes = [c for b in solid for c in unit(b)]
        rim = boundary(cubes)
        say(f"both ends lie in the boundary of the solid of {n}", ends <= rim)
        parts[n] = sorted(rim - ends)
    parts["E_x"] = [c for b in E_X for c in unit(b)]
    log("squares in each part:", {n: len(c) for n, c in parts.items()})
    both = [c for cells in parts.values() for c in cells] + sorted(s | h | e | g)
    say("no square occurs twice", len(both) == len(set(both)))
    kb = {c for n in ("product", "strip", "tray", "down", "last") for c in parts[n]}
    l1 = kb | set(parts["collar"]) | set(parts["tube1"]) | set(parts["Q - H"])
    ll = l1 | set(parts["E_x"]) | set(parts["tube2"])
    k2 = kb | set(parts["collar"]) | set(parts["Q - H"]) | s | h
    y = {e for b in Y for p, d in unit(b + (0, 0)) for e in [(p, d[0])]}
    d = degrees(kb)
    say("K_B: three sheets at y, two at every other edge", all(n == (3 if e in y else 2) for e, n in d.items())
        and y <= set(d))
    d = degrees(l1)
    say("L_1: four sheets at y, no free edge", min(d.values()) >= 2 and all(d[e] == 4 for e in y))
    for n, solid, ends, rest in (("solid 1", SOLID1, s | h, kb | set(parts["collar"]) | set(parts["Q - H"])),
                                 ("solid 2", SOLID2, e | g, l1 | set(parts["E_x"]))):
        cubes = [c for b in solid for c in unit(b)]
        pts = {q for p, dd in cubes for q in corner_set(p, dd)}
        say(f"{n} meets the rest only in the corners of its two ends",
            pts & corners_of(edges_of(rest)) <= corners_of(edges_of(ends)))
        a, b = (corners_of(edges_of(x)) for x in ((s, h) if n == "solid 1" else (e, g)))
        say(f"{n}: the two ends are disjoint", not a & b)
        ed = edges_of(boundary(cubes))
        v = corners_of(ed)
        say(f"{n}: its boundary is a sphere with two sheets at each edge",
            set(degrees(boundary(cubes)).values()) == {2} and len(boundary(cubes)) - len(ed) + len(v) == 2)
    return kb, l1, ll, k2, s, h


def corner_set(p, d):
    out = [p]
    for k in d:
        out += [shift(q, k) for q in out]
    return out


# ====================================================================== FLAG, FULL, NEAREST POINTS

def simplices(sq):
    """each square cut into four triangles from its centre; doubled coordinates, so that centres are integral"""
    def two(p):
        return tuple(2 * x for x in p)
    edges = {frozenset((two(p), two(shift(p, k)))) for p, k in edges_of(sq)}
    tri = set()
    for p, (i, j) in sq:
        c = shift(shift(two(p), i), j)
        for k, m in ((i, j), (j, i)):
            for q in (p, shift(p, m)):
                a, b = two(q), two(shift(q, k))
                edges |= {frozenset((a, c)), frozenset((b, c))}
                tri.add(frozenset((a, b, c)))
    return edges, tri


def flag_and_full(l1, ll):
    e, t = simplices(ll)
    e1, _ = simplices(l1)
    adj = {}
    for x in e:
        a, b = x
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    wrong = sum(1 for x in e for c in set.intersection(*(adj[v] for v in x)) if x | {c} not in t)
    four = sum(1 for x in t if set.intersection(*(adj[v] for v in x)))
    say("L is flag", not wrong and not four, f"({wrong}, {four})")
    v1 = {v for x in e1 for v in x}
    chords = [sorted(x) for x in e if x <= v1 and x not in e1]
    say("L_1 is a full subcomplex of L", l1 <= ll and not chords, f"({len(chords)} chords {chords[:3]})")
    for n, sq in (("L_1", l1), ("L", ll)):
        ed = edges_of(sq)
        chi = len(sq) - len(ed) + len(corners_of(ed))
        say(f"Euler characteristic of {n} is 0", chi == 0,
            f"({len(sq)} squares, {len(ed)} edges, {len(corners_of(ed))} corners)")
    return e, t


def forms(e, t):
    """Nearest-point lemma for this list, exact: for each simplex S a point a with equal alpha and equal beta on S
    and larger alpha at all other vertices. (For an edge at a centre take the middle of two triangles.)"""
    kap = Fraction(1, 100)
    G = [[0, 4, 5, 8], [4, 0, 8, 5], [5, 8, 0, -4], [8, 5, -4, 0]]
    X = {v for x in e for v in x}
    extra = {v: kap if any(x & 1 for x in v) else 0 for v in X}

    def alpha(a, v):
        return sum((x - Fraction(y, 2)) ** 2 for x, y in zip(a, v)) + extra[v]

    def beta(a, v):
        d = [x - Fraction(y, 2) for x, y in zip(a, v)]
        return sum(G[i][j] * d[i] * d[j] for i in range(4) for j in range(4))

    def good(a, S):
        first = alpha(a, next(iter(S)))
        return (all(alpha(a, v) == first for v in S) and len({beta(a, v) for v in S}) == 1
                and all(alpha(a, u) > first for u in X if u not in S))
    wrong = 0
    for S in [frozenset((v,)) for v in X] + [x for x in e if not any(extra[v] for v in x)] + list(t):
        base = [v for v in S if not extra[v]] or list(S)
        a = [sum(Fraction(v[k], 2) for v in base) / len(base) for k in range(4)]
        if len(S) == 3:
            c = next(v for v in S if extra[v])
            i = next(k for k in range(4) if base[0][k] != base[1][k])
            j = next(k for k in range(4) if k != i and c[k] & 1)
            k, m = (n for n in range(4) if n not in (i, j))
            sg = 1 if c[j] > base[0][j] else -1
            det = G[i][k] * G[j][m] - G[i][m] * G[j][k]
            a[j] += sg * kap
            a[k] -= sg * kap * Fraction(G[i][j] * G[j][m], det)
            a[m] += sg * kap * Fraction(G[i][j] * G[j][k], det)
        wrong += not good(a, S)
    say("the nearest-point lemma holds for L, in exact numbers", not wrong, f"({wrong} wrong)")


# ====================================================================== WORDS

def reduce_word(w):
    out = []
    for a in w:
        if out and out[-1] == -a:
            out.pop()
        else:
            out.append(a)
    return out


def cyclic(w):
    w = reduce_word(w)
    while len(w) > 1 and w[0] == -w[-1]:
        w = w[1:-1]
    return w


def inverse(w):
    return [-a for a in reversed(w)]


def put(w, m):
    """replace the generators in the table m by words"""
    out = []
    for a in w:
        b = m.get(abs(a))
        out += [a] if b is None else b if a > 0 else inverse(b)
    return reduce_word(out)


def eliminate(rels, may, follow):
    """Use a relator in which a generator from `may` occurs once to remove both. The homotopy type of the 2-complex of the
    presentation stays, because no relator is thrown away. The words in `follow` are rewritten too."""
    gone = set()
    aim = 1
    while True:
        best = None
        for n, r in enumerate(rels):
            seen = {}
            for a in r:
                seen[abs(a)] = seen.get(abs(a), 0) + 1
            once = [g for g, c in seen.items() if c == 1 and g in may]
            if once and (best is None or len(r) < best[0]):
                best = (len(r), n, once[0])
            if best and best[0] <= aim:
                break
        if best is None:
            return rels, gone
        aim, n, g = best
        r = rels.pop(n)
        k = next(i for i, a in enumerate(r) if abs(a) == g)
        rest = r[k + 1:] + r[:k]                        # g^e * rest = 1
        m = {g: reduce_word(inverse(rest) if r[k] > 0 else rest)}
        rels = [cyclic(put(q, m)) if g in q or -g in q else q for q in rels]
        for key in follow:
            follow[key] = put(follow[key], m)
        gone.add(g)


RELATOR = [1, 2, -1, 2, 1, -2, -1, -2, -2]               # x y x^-1 y x y^-1 x^-1 y^-2


def times(a, b):
    if abs(a[1]) > 4000 or abs(b[1]) > 4000:
        raise OverflowError
    return a[0] + Fraction(2) ** a[1] * b[0], a[1] + b[1]


def trivial(w):
    """word problem in A, letters 1 = x, 2 = y. Base group < y, y_1 > = maps t -> 2^k t + m, written (m, k), with
    y = (1, 0), y_1 = (0, 1). A is its HNN extension by x, with x y x^-1 = y_1; Britton's lemma."""
    base, letters = [(Fraction(0), 0)], []
    for a in w:
        if abs(a) == 2:
            base[-1] = times(base[-1], (Fraction(1 if a > 0 else -1), 0))
            continue
        e = 1 if a > 0 else -1
        m, k = base[-1]
        new = None
        if letters and letters[-1] == -e:
            if letters[-1] == 1 and k == 0 and m.denominator == 1:
                new = (Fraction(0), int(m))              # x y^m x^-1 = y_1^m
            if letters[-1] == -1 and m == 0:
                new = (Fraction(k), 0)                   # x^-1 y_1^k x = y^k
        if new is not None:
            letters.pop()
            base.pop()
            base[-1] = times(base[-1], new)
        else:
            letters.append(e)
            base.append((Fraction(0), 0))
    return not letters and base[0] == (0, 0)


def to_a(r):
    """an automorphism of the free group on 1, 2 that maps r to a conjugate of RELATOR or its inverse, or None"""
    goals = {tuple(w[i:] + w[:i]) for w in (RELATOR, inverse(RELATOR)) for i in range(len(w))}
    moves = [{1: [2], 2: [1]}]
    for g in (1, 2):
        h = 3 - g
        moves += [{g: [g, h]}, {g: [g, -h]}, {g: [h, g]}, {g: [-h, g]}, {g: [-g]}]

    def key(w):
        return min(tuple(w[i:] + w[:i]) for i in range(len(w)))
    r = cyclic(r)
    if not r:
        return None
    seen, n = {key(r)}, 0
    todo = [(len(r), 0, r, {1: [1], 2: [2]})]
    while todo and len(seen) < 20000:
        _, _, w, m = heapq.heappop(todo)
        if tuple(w) in goals:
            return m
        for mv in moves:
            v = cyclic(put(w, mv))
            if len(v) <= max(len(w), 9) and key(v) not in seen:
                seen.add(key(v))
                n += 1
                heapq.heappush(todo, (len(v), n, v, {g: put(b, mv) for g, b in m.items()}))
    return None


def conjugate_to(w, targets, depth=8):
    """(t, g) with w = g t g^-1 in A for some t in targets, after cyclic reduction of w"""
    w = cyclic(w)
    layer = [[]]
    for _ in range(depth + 1):
        for g in layer:
            for t in targets:
                try:
                    if trivial(w + g + inverse(t) + inverse(g)):
                        return t, g
                except OverflowError:
                    pass
        layer = [g + [a] for g in layer for a in (1, -1, 2, -2) if not g or g[-1] != -a]
    return None


def joins(u, v, reach=8, depth=8):
    """Is s u s^-1 = v, read from one side or the other, the relation s x' s^-1 = y up to conjugation and signs, for some
    x' = x y^n? The map x -> x y^n, y -> y is an automorphism of A: it keeps RELATOR letter by letter, tested for each n.
    A yes is a proof, because trivial() is exact. A no only says that nothing was found within reach and depth: there are
    more right relations, with x z in place of x for any z that commutes with y, and this test would miss them."""
    def turns(w):
        return sum((a > 0) - (a < 0) for a in w if abs(a) == 1)
    for n in sorted(range(-reach, reach + 1), key=abs):
        m = {1: [1] + [2 if n > 0 else -2] * abs(n)}
        if put(RELATOR, m) != RELATOR:
            return None
        for p, q in ((u, v), (v, u)):
            if abs(turns(p)) == 1 and turns(q) == 0:
                a = conjugate_to(put(p, m), [[1], [-1]], depth)
                b = conjugate_to(put(q, m), [[2], [-2]], depth) if a else None
                if a and b:
                    return f"x -> x y^{n}", a, b
    return None


def self_test():
    good = trivial(RELATOR) and not trivial([2]) and not trivial([1, 2, -1, -2])
    good &= to_a([2, 1, -2, 1, 2, -1, -2, -1, -1]) is not None and to_a([1, 2, -1, -2, -2]) is None
    good &= conjugate_to([2, 1, 1, -1, -2], [[1]]) is not None and conjugate_to([2, 2], [[2]]) is not None
    good &= conjugate_to([1], [[2]], 5) is None
    say("self test of the group part", good)
    b = [1, 2, -1]
    say("right relations are accepted", joins([1], [2]) and joins([2], [-2, -1]) and joins([1, 2, 2, 2], b))
    say("WRONG relation s y s^-1 = y is rejected", not joins([2], [2]))
    say("WRONG relation s x x s^-1 = y is rejected", not joins([1, 1], [2]))
    say("WRONG relation s x s^-1 = 1 is rejected", not joins([1], []))
    say("WRONG relation s (x x x y x^-1 x^-1 y) s^-1 = y is rejected (same homology as the right one)",
        not joins([1, 1, 1, 2, -1, -1, 2], [2]))


# ====================================================================== GROUPS OF L_1 AND L

def groups(l1, ll, wrong=False):
    """tree in L_1, extended to L; generators = other edges, relators = squares"""
    e1, e2 = edges_of(l1), edges_of(ll)
    tree, seen = set(), {min(corners_of(e1))}
    for part, ed in (("L_1", e1), ("L", e2)):
        adj = {}
        for p, k in ed:
            adj.setdefault(p, []).append((shift(p, k), (p, k)))
            adj.setdefault(shift(p, k), []).append((p, (p, k)))
        todo = sorted(seen)
        while todo:
            v = todo.pop()
            for u, e in sorted(adj.get(v, [])):
                if u not in seen:
                    seen.add(u)
                    tree.add(e)
                    todo.append(u)
        say(f"{part} is connected", corners_of(ed) <= seen)
    name = {e: n for n, e in enumerate(sorted(e2 - tree, key=lambda e: (e not in e1, e)), 1)}

    def word(p, i, j):
        path = (((p, i), 1), ((shift(p, i), j), 1), ((shift(p, j), i), -1), ((p, j), -1))
        return cyclic([s * name[e] for e, s in path if e in name])
    r1 = [word(p, i, j) for p, (i, j) in sorted(l1)]
    follow = {n: word(p, i, j) for n, (p, (i, j)) in enumerate(sorted(ll - l1))}
    g1 = {n for e, n in name.items() if e in e1}
    g2 = set(name.values()) - g1
    r1, gone = eliminate(r1, g1, follow)
    left = sorted(g1 - gone)
    good = len(left) == 2 and len(r1) == 1 and bool(r1[0])
    say("L_1 reduces to two generators and one relator", good, f"({len(left)}, {len(r1)})")
    if not good:
        return
    rel = put(r1[0], {left[0]: [1], left[1]: [2]})
    auto = to_a(rel)
    say("L_1 is equivalent to the presentation complex of A", auto is not None, f"relator {rel}, x and y: {auto}")
    if auto is None:
        return
    X, YY = 10 ** 6 + 1, 10 ** 6 + 2                     # names for x and y that no edge has
    lift = {1: [X], 2: [YY]}
    table = {left[0]: put(auto[1], lift), left[1]: put(auto[2], lift)}
    rest, gone = eliminate([cyclic(put(r, table)) for r in follow.values()], g2, {})
    s = sorted(g2 - gone)
    good = len(s) == 1 and len(rest) == 1
    say("L adds one generator s and one relator", good, f"({len(s)}, {len(rest)})")
    if not good:
        return
    w = rest[0]
    at = [n for n, a in enumerate(w) if abs(a) == s[0]]
    if len(at) != 2 or w[at[0]] != -w[at[1]]:
        say("s occurs once in each direction", False, str(w))
        return
    w = w[at[0]:] + w[:at[0]]
    k = at[1] - at[0]
    u, v = w[1:k], inverse(w[k + 1:])                    # s^e u s^-e = v
    u, v = ([(abs(a) - 10 ** 6) * (1 if a > 0 else -1) for a in t] for t in (u, v))
    found = joins(u, v)
    text = f"u = {u}, v = {v}, {found}"
    if wrong:
        say("WRONG LIST is rejected: L_1 with an annulus from y to y", not found, text)
    else:
        say("the relator is s x' s^-1 = y with x' = x y^n, up to conjugation and signs", found, text)


# ====================================================================== COMPLEMENT OF K_2

def complement(k2, s, h):
    """group of a box minus K_2: unit 4-cubes, joined through 3-cubes, one relation around each square not in K_2"""
    pts = corners_of(edges_of(k2))
    lo = [min(p[k] for p in pts) - 1 for k in range(4)]
    hi = [max(p[k] for p in pts) + 1 for k in range(4)]
    cubes = list(itertools.product(*(range(a, b) for a, b in zip(lo, hi))))
    inside = set(cubes)
    tree, seen, todo = set(), {cubes[0]}, [cubes[0]]
    while todo:
        q = todo.pop()
        for k in range(4):
            for u, e in ((shift(q, k), (q, k)), (shift(q, k, -1), (shift(q, k, -1), k))):
                if u in inside and u not in seen:
                    seen.add(u)
                    tree.add(e)
                    todo.append(u)
    num = {}
    for q in cubes:
        for k in range(4):
            if shift(q, k) in inside and (q, k) not in tree:
                num[q, k] = len(num) + 1
    rels, around = [], {}
    for q in cubes:
        for i, j in itertools.combinations(range(4), 2):
            a, b = shift(q, i), shift(q, j)
            corner = shift(a, j)
            if corner not in inside:
                continue
            path = (((q, i), 1), ((a, j), 1), ((b, i), -1), ((q, j), -1))
            w = [t * num[e] for e, t in path if e in num]
            square = (corner, tuple(k for k in range(4) if k not in (i, j)))
            if square in k2:
                around[square] = w
            else:
                rels.append(cyclic(w))
    log(f"complement of K_2: {len(cubes)} cubes, {len(num)} generators, {len(rels)} relators")
    follow = {"s": around[min(s)], "H": around[min(h)]}
    gens = set(num.values())
    rels, gone = eliminate([r for r in rels if r], gens, follow)
    gens -= gone
    rels = [r for r in rels if r]
    say("the complement of K_2 has the group Z", len(gens) == 1 and not rels, f"({len(gens)}, {len(rels)})")
    say("a small circle around E_y generates it", len(follow["s"]) == 1, str(follow["s"]))
    say("a small circle around Q is trivial", not follow["H"], str(follow["H"]))


def main():
    global LOG
    out = os.path.abspath(sys.argv[1])
    os.makedirs(out)                                     # fails if it exists: nothing is ever overwritten
    LOG = open(os.path.join(out, "log.txt"), "w")
    signal.alarm(900)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
    except (ValueError, OSError):
        log("no memory cap on this system")
    self_test()
    kb, l1, ll, k2, s, h = build()
    e, t = flag_and_full(l1, ll)
    groups(l1, ll)
    log("---- a wrong list: L_1 and y x (a path outside of L_1), so both ends of the annulus are y")
    groups(l1, l1 | {c for b in Y for p in WRONG for c in unit(b + p)}, wrong=True)
    log("---- end of the wrong list")
    complement(k2, s, h)
    forms(e, t)
    with open(os.path.join(out, "list.json"), "w") as f:
        json.dump({"L1": sorted(l1), "L": sorted(ll), "K2": sorted(k2)}, f)
    for n, sq in (("L_1", l1), ("L without L_1", ll - l1)):
        log(f"{n} (lowest corner, directions):", json.dumps(sorted(sq), separators=(",", ":")))
    log("RESULT", "all checks passed" if not FAILED else f"FAILED: {FAILED}")


if __name__ == "__main__":
    main()
