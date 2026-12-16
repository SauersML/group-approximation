"""jigsaw_bricks.py [PICTURE.svg]: checks and picture for "jigsaw bricks that compute in any group". Standard library only.

A side is a word in u (one step right) and v (one step up), written as syllables (letter, exponent).
 1. The box of bricks of the proof for Q = S_3 (all six elements, m = 16): every brick has a simple closed boundary;
    any two of the 8 congruent images of the side relators agree on at most 3 consecutive full syllables (up to
    inversion and rotation), so pieces have at most 5 syllables, against 34 in every relator.
 2. The picture: with short sides (one tab each) the wall over s t s t s t is built from its five rows of bricks, and the
    bricks cover every cell of the wall exactly once.
"""
import itertools
import sys

# ---- the group S_3: r = st, R = r^2, z = the third reflection
P = {"1": (0, 1, 2), "s": (1, 0, 2), "t": (0, 2, 1)}


def mul(a, b):
    return tuple(a[b[i]] for i in range(3))


P["r"] = mul(P["s"], P["t"])
P["R"] = mul(P["r"], P["r"])
P["z"] = mul(P["r"], P["s"])
NAME = {v: k for k, v in P.items()}
assert len(NAME) == 6
Q = list(P)


def prod(x, y):
    return NAME[mul(P[x], P[y])]


# ---- sides
def side(ns, long, short):
    """long^n1 short long^n2 short^-1 ... long^n(m+1); m = len(ns) - 1 is even."""
    assert len(ns) % 2 == 1 and min(ns) >= 2
    out = []
    for i, n in enumerate(ns):
        out.append((long, n))
        if i < len(ns) - 1:
            out.append((short, 1 if i % 2 == 0 else -1))
    return out


def inv(w):
    return [(a, -n) for a, n in reversed(w)]


def path(w, at=(0, 0)):
    x, y = at
    pts = [(x, y)]
    for a, n in w:
        for _ in range(abs(n)):
            if a == "u":
                x += 1 if n > 0 else -1
            else:
                y += 1 if n > 0 else -1
            pts.append((x, y))
    return pts


def simple_closed(w):
    big = 10 ** 7  # the point (x, y) is the number big * x + y
    step = {"u": big, "v": 1}
    p = [0, *itertools.accumulate(itertools.chain.from_iterable([step[a] if n > 0 else -step[a]] * abs(n) for a, n in w))]
    return p[-1] == 0 and len(set(p)) == len(p) - 1


def bricks(E, s):
    """All bricks: name -> (bottom letters, top letters, boundary word)."""
    out = {}
    for x in Q:
        out[(x,), (x,)] = None
    for x, y in itertools.product(Q, Q):
        a, b = (x, y), (prod(x, y), "1")
        if a != b:
            out[a, b] = out[b, a] = None
    return {(a, b): sum((E[x] for x in a), []) + s + inv(sum((E[x] for x in b), [])) + inv(s) for a, b in out}


# ---- 1. the box of the proof
M = 16
D = 8 * (len(Q) + 2)
base = [D * (i + 1) for i in range(2 * (M + 1))]


def code(j, blocks):
    """M+1 exponents with a sum that does not depend on j: pairs +j, -j and one triple +j, +j, -2j."""
    d = [j, -j] * ((M - 2) // 2) + [j, j, -2 * j]
    return [b + e for b, e in zip(blocks, d)]


codes = {x: code(j + 1, base[:M + 1]) for j, x in enumerate(Q)}
scode = code(len(Q) + 1, base[M + 1:])
allexp = [n for c in codes.values() for n in c] + scode
assert len(set(allexp)) == len(allexp) and min(allexp) >= 2
assert len({sum(c) for c in codes.values()}) == 1
E = {x: side(c, "u", "v") for x, c in codes.items()}
s = side(scode, "v", "u")
B = bricks(E, s)
assert all(simple_closed(w) for w in B.values())
print(f"box of the proof for S_3: {len(B)} bricks, all boundaries simple closed curves; "
      f"bottom side {sum(codes['1'])} cells, vertical side {sum(scode)} cells")

# the 8 congruences act on (letter, sign)
maps = []
for swap, su, sv in itertools.product((0, 1), (1, -1), (1, -1)):
    maps.append({"u": ("v" if swap else "u", su), "v": ("u" if swap else "v", sv)})
rel = []
for k, m in enumerate(maps):
    for x, w in [*E.items(), ("side", s)]:
        r = [(("g", k, x), -1)] + [(m[a][0], m[a][1] * n) for a, n in w]
        rel += [r, inv(r)]
assert {len(r) for r in rel} == {2 * M + 2}
where = {}
for i, r in enumerate(rel):
    for j, q in enumerate(r):
        where.setdefault(q, []).append((i, j))
best, L = 0, 2 * M + 2
for q, places in where.items():
    for (i, j), (k, l) in itertools.combinations(places, 2):
        if rel[i][j - 1] == rel[k][l - 1]:
            continue  # counted from its left end
        n = 1
        while n < L and rel[i][(j + n) % L] == rel[k][(l + n) % L]:
            n += 1
        best = max(best, n)
print(f"{len(rel)} relators of {L} syllables; longest common run of full syllables {best}, so pieces have at most "
      f"{best + 2} syllables; 6 * {best + 2} = {6 * (best + 2)} < {L}: {6 * (best + 2) < L}")

assert best == 3 and 6 * (best + 2) < L

# ---- 2. the picture
SH = {"1": (3, 2, 13), "s": (3, 5, 10), "t": (7, 2, 9), "r": (7, 5, 6), "R": (12, 2, 4), "z": (12, 4, 2)}
PE = {x: side(c, "u", "v") for x, c in SH.items()}
PS = side((4, 3, 4), "v", "u")
PB = bricks(PE, PS)
assert all(simple_closed(w) for w in PB.values())
W, H = 18, 11

# the shapes of the three polyominoes for BS(2,3) in step 8 of the proof, drawn with short sides; the theorem needs
# the sides with eight tabs
a_, t_ = [("a", 1)], [("t", 1)]
b_ = inv(t_) + a_ + t_


def gen(i):
    return inv(t_) + inv(b_ * i) + a_ + b_ * i + t_ + inv(a_ * i) + inv(b_) + a_ * i


c1, c2 = gen(1), gen(2)
relator = c1 + c2 * 2 + inv(c1) + inv(c2 * 3)
y0, y1 = PE["1"], PE["s"]
form = {("t", 1): [(y0, 1)], ("t", -1): [(inv(y0), -1)], ("a", 1): [(y0, 1), (inv(y1), -1)], ("a", -1): [(y1, 1), (inv(y0), -1)]}
z = [q for l in relator for q in form[l]]
sums = list(itertools.accumulate(e for _, e in z))
assert sums[-1] == 0
left, K = sum((PS + w for w, _ in z), []) + PS, max(sums) + 1
three = [y0 + PS + inv(y0) + inv(PS), y1 + PS + inv(y1) + inv(PS),
         y0 * K + PS * (len(z) + 1) + inv(y0 * K) + inv(left)]
assert all(simple_closed(w) for w in three)
print(f"shapes of the three polyominoes for BS(2,3), with short sides: all boundaries simple closed curves; the third is "
      f"{len(z) + 1} bricks high")

rows = [
    [("st", "r1"), ("st", "r1"), ("st", "r1")],
    [("r", "r"), ("1r", "r1"), ("1r", "r1"), ("1", "1")],
    [("rr", "R1"), ("1r", "r1"), ("1", "1"), ("1", "1")],
    [("R", "R"), ("1r", "r1"), ("1", "1"), ("1", "1"), ("1", "1")],
    [("Rr", "11"), ("1", "1"), ("1", "1"), ("1", "1"), ("1", "1")],
]


def cells(w, at):
    """Cells inside a simple closed lattice path, row by row from its vertical edges."""
    p, xs = path(w, at), {}
    for (a, b), (c, d) in zip(p, p[1:]):
        if a == c:
            xs.setdefault(min(b, d), []).append(a)
    out = []
    for y, l in xs.items():
        l.sort()
        for a, c in zip(l[::2], l[1::2]):
            out += [(x, y) for x in range(a, c)]
    return out


placed, word = [], "ststst"
for y, row in enumerate(rows):
    assert "".join(a for a, _ in row) == word, (y, word)
    x = 0
    for a, b in row:
        placed.append(((tuple(a), tuple(b)), (x * W, y * H)))
        assert (tuple(a), tuple(b)) in PB
        x += len(a)
    word = "".join(b for _, b in row)
assert word == "111111"
count = {}
for k, at in placed:
    for c in cells(PB[k], at):
        count[c] = count.get(c, 0) + 1


def wall(bottom, top, h):
    return (sum((PE[x] for x in bottom), []) + PS * h + inv(sum((PE[x] for x in top), [])) + inv(PS * h))


border = wall("ststst", "111111", len(rows))
assert simple_closed(border)
assert set(count.values()) == {1} and set(count) == set(cells(border, (0, 0)))
print(f"picture: {len(placed)} bricks cover the {len(count)} cells of the wall over ststst exactly once")

if len(sys.argv) > 1:
    C = 7
    X0, Y0 = 40, 80 + C * (H * len(rows) + 1)
    ink = {"1": "#8a8f98", "s": "#b4530a", "t": "#1d6fb8", "r": "#2e7d32", "R": "#7b3fa0", "z": "#a01c4a"}
    show = {"R": "r²"}
    out = []

    def poly(w, at, style, x0=X0, y0=Y0):
        p = path(w, at)
        q = [p[0]] + [b for a, b, c in zip(p, p[1:], p[2:]) if (b[0] - a[0], b[1] - a[1]) != (c[0] - b[0], c[1] - b[1])]
        out.append('<path d="M' + " L".join(f"{x0 + C * x},{y0 - C * y}" for x, y in q) + f' Z" {style}/>')

    def text(x, y, t, size=15, fill="#222", anchor="middle", extra=""):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" {extra}>{t}</text>')

    def letters(w, level, x0=X0, y0=Y0):
        for i, x in enumerate(w):
            a, b = x0 + C * W * (i + .5), y0 - C * (H * level + 3.4)
            out.append(f'<circle cx="{a}" cy="{b}" r="12" fill="#fff" stroke="{ink[x]}" stroke-width="1.6"/>')
            text(a, b + 5, show.get(x, x), 14, ink[x], extra='font-weight="600"')

    for (a, b), at in placed:
        kind = "#f1f2f4" if a == b else "#ffe2b8" if "1" not in a else "#d7e8f7"
        poly(PB[a, b], at, f'fill="{kind}" stroke="#444" stroke-width="1.2" stroke-linejoin="round"')
    level = "ststst"
    for y, row in enumerate(rows):
        letters(level, y)
        level = "".join(b for _, b in row)
    letters(level, len(rows))
    text(X0, 28, "A wall that can be built: s·t·s·t·s·t = 1 in the symmetry group of a triangle", 17, anchor="start",
         extra='font-weight="600"')
    lx, ly = X0 + C * W * 6 + 45, 90
    notes = (("#ffe2b8", "multiplies: x, y becomes xy, 1"), ("#d7e8f7", "moves a 1 to the right"),
             ("#f1f2f4", "changes nothing"))
    for i, (f, t) in enumerate(notes):
        out.append(f'<rect x="{lx}" y="{ly + 30 * i}" width="26" height="18" fill="{f}" stroke="#444"/>')
        text(lx + 36, ly + 14 + 30 * i, t, 14, anchor="start")
    for i, t in enumerate(("s and t are two reflections, r = st.", "Each horizontal side has a tab whose", "place and width spell one element.",
                           "All vertical sides are equal.", "Bricks are moved, not turned.", "Read the wall from the bottom up.")):
        text(lx, ly + 122 + 21 * i, t, 14, "#444", "start")
    y1 = Y0 + 100 + C * (H * 2 + 1)
    text(X0, Y0 + 52, "A wall that cannot be built, however wide and high: s·t·s·t is not 1", 17, anchor="start",
         extra='font-weight="600"')
    poly(wall("stst11", "111111", 2), (0, 0),
         'fill="#fafafa" stroke="#444" stroke-width="1.4" stroke-dasharray="6 4" stroke-linejoin="round"', X0, y1)
    letters("stst11", 0, X0, y1)
    letters("111111", 2, X0, y1)
    text(X0 + C * W * 3, y1 - C * H + 5, "no filling", 16, "#666")
    w, h = lx + 270, y1 + 28
    open(sys.argv[1], "w", encoding="utf-8").write(
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        'font-family="Helvetica, Arial, sans-serif" role="img" aria-label="Two walls of jigsaw bricks. In the first, five '
        'rows of bricks turn the bottom word s t s t s t into six ones. The second, over s t s t, has no filling.">'
        f'<rect width="{w}" height="{h}" fill="#fff"/>' + "\n".join(out) + "</svg>\n")
    print("picture written")
