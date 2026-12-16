"""Drawing for the note on pictures that repair themselves. Real computation:
two random networks with two labelled permutations, two swapped arrows, a
ragged set, eight averaging steps, and the level 1/2."""
import math
import random
import sys
OUT = sys.argv[1]
random.seed(11)
n = 24


def place(cx, cy, r):
    pts = []
    tries = 0
    gap = 23
    while len(pts) < n:
        a, q = random.random() * 2 * math.pi, r * math.sqrt(random.random())
        x, y = cx + q * math.cos(a), cy + q * math.sin(a)
        tries += 1
        if tries > 4000:
            gap, tries = gap - 1, 0
        if all((x - u) ** 2 + (y - v) ** 2 > gap * gap for u, v in pts):
            pts.append((x, y))
    return pts


best = None
for trial in range(400):
    P = []
    for _ in range(2):
        a, b = list(range(n)), list(range(n, 2 * n))
        random.shuffle(a)
        random.shuffle(b)
        P.append(a + b)
    i, j = random.randrange(n), random.randrange(n, 2 * n)
    P[0][i], P[0][j] = P[0][j], P[0][i]
    T = set(random.sample(range(n), 19)) | set(random.sample(
        range(n, 2 * n), 4))
    f = [1.0 if x in T else 0.0 for x in range(2 * n)]
    inv = [[p.index(x) for x in range(2 * n)] for p in P]
    for _ in range(8):
        f = [0.5 * f[x] + 0.125 * sum(f[p[x]] for p in P + inv)
             for x in range(2 * n)]
    U = {x for x in range(2 * n) if f[x] > 0.5}
    gap = min(f[:n]) - max(f[n:])
    if U == set(range(n)) and (best is None or gap > best[0]):
        best = (gap, P, T, f, (i, j))
gap, P, T, f, bad = best
pts = place(92, 96, 74) + place(238, 176, 74)
W, H = 1050, 380


def col(t):
    a, b = (244, 236, 214), (22, 78, 140)
    return "#%02x%02x%02x" % tuple(round(u + (v - u) * t)
                                   for u, v in zip(a, b))


o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="%d" height="%d" fill="#ffffff"/>' % (W, H)]


def panel(k, title, lines, fill, wrong):
    dx, dy = 12 + 350 * k, 34
    o.append('<text x="%d" y="24" font-size="16" font-weight="bold" '
             'fill="#1c1c1c">%s</text>' % (dx + 6, title))
    for p in P:
        for x in range(2 * n):
            y = p[x]
            if x == y:
                continue
            (a, b), (c, d) = pts[x], pts[y]
            red = (x < n) != (y < n)
            if red and not wrong:
                continue
            o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" '
                     'stroke="%s" stroke-width="%s"%s/>' % (
                         a + dx, b + dy, c + dx, d + dy,
                         "#c0392b" if red else "#b9bec5",
                         "2.6" if red else "0.9",
                         ' stroke-dasharray="7 4"' if red else ""))
    for x in range(2 * n):
        o.append('<circle cx="%.1f" cy="%.1f" r="7" fill="%s" '
                 'stroke="#33383f" stroke-width="1.1"/>' % (
                     pts[x][0] + dx, pts[x][1] + dy, fill(x)))
    for i, l in enumerate(lines):
        o.append('<text x="%d" y="%d" font-size="13.5" fill="#1c1c1c">%s'
                 '</text>' % (dx + 6, 318 + 19 * i, l))


panel(0, "1. A picture with mistakes",
      ["Two arrows are wrong (red, dashed).", "The dark set has a ragged "
       "border."], lambda x: col(1.0 if x in T else 0.0), True)
panel(1, "2. The border melts",
      ["Each point takes the average of itself", "and its neighbours, eight "
       "times."], lambda x: col(f[x]), True)
panel(2, "3. Cut where it is calm",
      ["The points above 1/2 are one whole part.", "Remove the wrong arrows: "
       "two networks."], lambda x: col(1.0 if f[x] > 0.5 else 0.0), False)
o.append("</svg>")
open(OUT, "w").write("\n".join(o) + "\n")
print("gap", round(gap, 3), "left", round(min(f[:n]), 3), round(max(f[:n]), 3),
      "right", round(min(f[n:]), 3), round(max(f[n:]), 3), "swap", bad)
