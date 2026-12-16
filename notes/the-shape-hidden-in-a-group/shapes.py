"""Draws circle.svg, gasket.svg, basilica.svg, dragon.svg and checks the rules of the page against the drawings.
Usage: python3 shapes.py FOLDER"""
import cmath, itertools, math, sys

C = ("#0072B2", "#D55E00", "#009E73")
FONT = 'font-family="Helvetica, Arial, sans-serif"'


def svg(w, h, body):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">'
            f'<rect width="{w}" height="{h}" fill="white"/>\n' + "\n".join(body) + "\n</svg>\n")


def text(x, y, t, size=18, fill="#333", anchor="middle"):
    return f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" {FONT}>{t}</text>'


def words(letters, n):
    return itertools.product(range(letters), repeat=n)


# 1. circle: a(0w) = 1w, a(1w) = 0 a(w)
def add_one(w):
    if not w: return w
    return (1,) + w[1:] if w[0] == 0 else (0,) + add_one(w[1:])


def turn(w):                                   # the last letter counts one half, the one before a quarter, ...
    return sum(x / 2 ** k for k, x in enumerate(reversed(w), 1))


def circle():
    W, c, out = 640, 320, []
    for n in range(1, 5):
        r = 45 + 50 * n
        for w in words(2, n):
            assert abs((turn(add_one(w)) - turn(w) - 2 ** -n) % 1) < 1e-9 or abs((turn(add_one(w)) - turn(w) - 2 ** -n) % 1 - 1) < 1e-9
            a, b = (2 * math.pi * (turn(w) + t) - math.pi / 2 for t in (0, 2 ** -n))
            p, q = ((c + r * math.cos(t), c + r * math.sin(t)) for t in (a, b))
            out.append(f'<path d="M{p[0]:.1f} {p[1]:.1f}A{r} {r} 0 0 1 {q[0]:.1f} {q[1]:.1f}" fill="none" stroke="{C[w[-1]]}" stroke-width="{7 - n}"/>')
        for w in words(2, n):
            a = 2 * math.pi * turn(w) - math.pi / 2
            out.append(f'<circle cx="{c + r * math.cos(a):.1f}" cy="{c + r * math.sin(a):.1f}" r="4.5" fill="#222"/>')
            if n == 4: out.append(text(c + 275 * math.cos(a), c + 275 * math.sin(a) + 6, "".join(map(str, w)), 17))
    out.append(text(c, c + 6, "2, 4, 8, 16 places", 17))
    return svg(W, W, out)


# 2. gasket: the move ij changes i and j in the first letter; if the first letter is the third one, it goes on to the next letter
def hanoi(i, j, w):
    if not w: return w
    if w[0] == i: return (j,) + w[1:]
    if w[0] == j: return (i,) + w[1:]
    return w[:1] + hanoi(i, j, w[1:])


def place(w):
    corner = ((0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3) / 2))
    lab, x, y, s = [0, 1, 2], 0.0, 0.0, 1.0
    for v in reversed(w):
        s /= 2
        x += s * corner[lab[v]][0]; y += s * corner[lab[v]][1]
        i, j = [t for t in range(3) if t != v]
        lab[i], lab[j] = lab[j], lab[i]
    return x + s * 0.5, y + s * math.sqrt(3) / 6     # centre of the small triangle


def gasket(n):
    W, H, L, out, lines = 700, 640, 660, [], {}
    for w in words(3, n):
        p = place(w)
        for i, j in ((0, 1), (0, 2), (1, 2)):
            u = hanoi(i, j, w)
            if u == w: assert set(w) == {3 - i - j}; continue
            q = place(u)
            assert abs(math.dist(p, q) - 2 ** -n) < 1e-9
            if w < u: lines.setdefault(w[-1] if w[-1] == u[-1] else 3, []).append(f"M{20 + L * p[0]:.1f} {H - 40 - L * p[1]:.1f}L{20 + L * q[0]:.1f} {H - 40 - L * q[1]:.1f}")
    for k, l in sorted(lines.items(), reverse=True):
        out.append(f'<path d="{"".join(l)}" fill="none" stroke="{(C + ("#222",))[k]}" stroke-width="{4 if k == 3 else 2.4}" stroke-linecap="round"/>')
    return svg(W, H, out)


# 3. Basilica: the curve |phi| = const just outside the Julia set of z^2 - 1, pulled back from a large circle
def lift(path, start, m):
    """the lift of a path by the m-th iterate of z^2 - 1 that begins at start"""
    orbit = [start]
    for _ in range(m): orbit.append(orbit[-1] ** 2 - 1)
    assert abs(orbit[-1] - path[0]) < 1e-6
    for s in reversed(orbit[:-1]):
        new = [s]
        for p in path[1:]:
            z = cmath.sqrt(p + 1); new.append(z if abs(z - new[-1]) < abs(z + new[-1]) else -z)
        path = new
    return path


def rule_ab(g, w):                             # a(0w) = 1w, a(1w) = 0 b(w), b(0w) = 0w, b(1w) = 1 a(w)
    if not w: return w
    if g == "a": return (1,) + w[1:] if w[0] == 0 else (0,) + rule_ab("b", w[1:])
    return w if w[0] == 0 else (1,) + rule_ab("a", w[1:])


def check_basilica(g, n=7):
    """a and b are the walks around -1 and 0: compares the rules with the lifts of the loops, for all words of n letters"""
    t = (1 - math.sqrt(5)) / 2
    arc = lambda c, s, turns: [c + (s - c) * cmath.exp(2j * math.pi * turns * k / 600) for k in range(601)]
    good = []
    for up in (True, False):
        way = arc(0, t, -0.5 if up else 0.5)   # from t to -t, above or below 0
        pt = {(): t}
        for m in range(n):
            for v in words(2, m): pt[(1,) + v] = pt[v]; pt[(0,) + v] = lift(way, pt[v], m)[-1]
        for sa, sb in itertools.product((1, -1), repeat=2):
            if all(abs(lift(arc(c, t, s), pt[w], n)[-1] - pt[rule_ab(r, w)]) < 1e-6 for w in words(2, n) for r, c, s in (("a", -1, sa), ("b", 0, sb))):
                good.append((up, sa, sb))
    print("Basilica: rules a, b agree with the walks around -1 and 0 (way above 0?, directions):", good)
    assert good
    up, N = good[0][0], len(g)
    way = arc(0, t, -0.5 if up else 0.5); pt = {(): t}
    for m in range(n):
        for v in words(2, m): pt[(1,) + v] = pt[v]; pt[(0,) + v] = lift(way, pt[v], m)[-1]
    for flip in (True, False):                 # which of the two mirror images of the cut is right
        one = {k % N for k in (range(N // 6, 2 * N // 3 + 1) if flip else range(N // 3, 5 * N // 6 + 1))}
        part = (  {(k + N // 2) % N for k in one}, one)
        if all(all(k in part[w[-1]] for k in at) or abs(abs(pt[w]) + t) < 1e-6
               for w in words(2, n) for at in [[k for k in range(N) if abs(g[k] - pt[w]) < 1e-6]] if at):
            hits = sum(any(abs(z - pt[w]) < 1e-6 for z in g) for w in words(2, n)); print("cut:", flip, "points found on the curve:", hits, "of", 2 ** n)
            assert hits == 2 ** n
            return flip
    raise AssertionError("no cut fits")


def basilica(n, steps):
    g = [3 * cmath.exp(2j * math.pi * k / n) for k in range(n)]
    for _ in range(steps):
        h, last = [], None
        for k in range(n):
            z = cmath.sqrt(g[2 * k % n] + 1)
            if last is None: z = z if z.real > 0 else -z
            elif abs(z - last) > abs(z + last): z = -z
            h.append(z); last = z
        assert abs(h[-1] - h[0]) < 0.2
        g = h
    W, H, s = 860, 480, 245
    pt = lambda z: f"{W / 2 + s * z.real:.1f} {H / 2 - s * z.imag:.1f}"
    up = check_basilica(g)                     # the parts for the last letters 1 and 0 are cut apart at the points +-0.618...
    one = [k % n for k in (range(n // 6, 2 * n // 3 + 1) if up else range(n // 3, 5 * n // 6 + 1))]
    zero = [(k + n // 2) % n for k in one]
    parts = [[g[k] for k in zero], [g[k] for k in one]]
    out = [f'<path d="M{"L".join(map(pt, c))}" fill="none" stroke="{C[i]}" stroke-width="2" stroke-linejoin="round"/>' for i, c in enumerate(parts)]
    out += [f'<circle cx="{W / 2 + s * x}" cy="{H / 2}" r="4" fill="#222"/>' + text(W / 2 + s * x, H / 2 + 26, t, 18) for x, t in ((0, "0"), (-1, "&#8722;1"))]
    return svg(W, H, out)


# 4. dragon: numbers in base b = -1 + i with digits 0 and 1
B = -1 + 1j
RULES = {"A": ((1, ""), (0, "C")), "B": ((1, "A"), (0, "b")), "C": ((0, "B"), (1, "B"))}   # b = B undone


def rule(g, w):
    if not g or not w: return w
    if g == "b": u = next(x for x in (0, 1) if RULES["B"][x][0] == w[0]); h = RULES["B"][u][1]; return (u,) + rule(h.swapcase() if h in "Bb" else {"A": "-A"}[h], w[1:])
    if g == "-A": u = 1 - w[0]; return (u,) + rule("" if u == 0 else "-C", w[1:])
    if g == "-C": return w[:1] + rule("b", w[1:])
    y, h = RULES[g][w[0]]
    return (y,) + rule(h, w[1:])


def value(w): return sum(x * B ** k for k, x in enumerate(w))


def divisible(z, n):
    for _ in range(n): z = z / B
    return abs(z.real - round(z.real)) < 1e-6 and abs(z.imag - round(z.imag)) < 1e-6


def outline(cells):
    nxt = {}
    for x, y in cells:
        for (dx, dy), e in (((0, -1), ((x, y), (x + 1, y))), ((1, 0), ((x + 1, y), (x + 1, y + 1))), ((0, 1), ((x + 1, y + 1), (x, y + 1))), ((-1, 0), ((x, y + 1), (x, y)))):
            if (x + dx, y + dy) not in cells: nxt.setdefault(e[0], []).append(e[1])
    loops = []
    while nxt:
        p = next(iter(nxt)); loop = [p]
        while True:
            q = nxt[p].pop()
            if not nxt[p]: del nxt[p]
            if len(loop) > 1 and (loop[-1][0] - loop[-2][0]) * (q[1] - loop[-1][1]) == (loop[-1][1] - loop[-2][1]) * (q[0] - loop[-1][0]): loop[-1] = q
            else: loop.append(q)
            p = q
            if p == loop[0]: break
        loops.append(loop[:-1])
    return loops


def dragon(n):
    for w in words(2, 9):
        for g, z in (("A", 1), ("B", 1j), ("C", -1 - 1j)): assert divisible(value(rule(g, w)) - value(w) - z, 9), (g, w)
    half = {0: set(), 1: set()}
    for w in words(2, n):
        z = value(w); half[w[-1]].add((round(z.real), round(z.imag)))      # the last letter is the largest digit
    assert len(half[0] | half[1]) == 2 ** n
    M = 2 ** (n // 2)
    every = half[0] | half[1]
    xs, ys = [c[0] for c in every], [c[1] for c in every]
    cx, cy, s = (min(xs) + max(xs) + 1) / 2, (min(ys) + max(ys) + 1) / 2, 5.2 * 64 / M
    W, H = 860, 640
    def path(cells, dx=0, dy=0):
        return "".join("M" + "L".join(f"{W / 2 + s * (x + dx - cx):.1f} {H / 2 - s * (y + dy - cy):.1f}" for x, y in l) + "Z" for l in outline(cells))
    out = [f'<path d="{path(every)}" id="d" fill="none"/>'.replace(' id="d" fill="none"', ' id="d"').join(("<defs>", "</defs>"))]
    grey = ("#e9e9e9", "#d9d9d9", "#f3f3f3")
    for i in range(-3, 4):
        for j in range(-3, 4):
            if (i, j) != (0, 0): out.append(f'<use href="#d" x="{s * M * i:.1f}" y="{s * M * j:.1f}" fill="{grey[(i + 2 * j) % 3]}"/>')
    out += [f'<path d="{path(half[k])}" fill="{C[k]}"/>' for k in (0, 1)]
    return svg(W, H, out)


if __name__ == "__main__":
    f = sys.argv[1].rstrip("/") + "/"
    for name, s in (("circle", circle()), ("gasket", gasket(5)), ("basilica", basilica(3072, 90)), ("dragon", dragon(12))):
        open(f + name + ".svg", "w").write(s); print(name, len(s))
    print("all checks passed")
