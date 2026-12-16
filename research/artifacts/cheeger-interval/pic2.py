"""Draws outermost.svg: the peeling step in the proof. A sketch, not data."""
import math, os, random
D = os.path.dirname(os.path.abspath(__file__))
INK, SOFT, W, B = "#222222", "#777777", "#2468a8", "#c8681e"
o = []
add = o.append


def text(x, y, s, size=15, fill=INK, anchor="middle", extra=""):
    add(f'<text x="{x:.0f}" y="{y:.0f}" font-size="{size}" fill="{fill}" '
        f'text-anchor="{anchor}" {extra}>{s}</text>')


def blob(cx, cy, R, n, seed, color=None):
    """a ring of n points with chords; color(angle) gives the colour"""
    r = random.Random(seed)
    P = []
    for i in range(n):
        a = 2 * math.pi * i / n
        P.append((cx + R * math.cos(a), cy + R * math.sin(a), a))
    inner = [(cx + 0.55 * R * math.cos(2 * math.pi * (i + .5) / (n // 2)),
              cy + 0.55 * R * math.sin(2 * math.pi * (i + .5) / (n // 2)),
              2 * math.pi * (i + .5) / (n // 2)) for i in range(n // 2)]
    E = [(P[i], P[(i + 1) % n]) for i in range(n)]
    E += [(P[2 * i], inner[i]) for i in range(n // 2)]
    E += [(P[2 * i + 1], inner[i]) for i in range(n // 2)]
    s = n // 4
    E += [(inner[i], inner[(i + s) % (n // 2)]) for i in range(n // 2)]
    col = color or (lambda q: SOFT)
    for p, q in E:
        c = B if B in (col(p), col(q)) else col(p)
        add(f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{c}" stroke-width="1.6"/>')
    for p in P + inner:
        add(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="3.4" fill="{col(p)}"/>')


def line(*pts):
    add('<path d="M' + " L".join(f"{x} {y}" for x, y in pts) + f'" fill="none" stroke="{SOFT}" stroke-width="1.6"/>')
    for x, y in pts[1:-1]:
        add(f'<circle cx="{x}" cy="{y}" r="3" fill="{SOFT}"/>')


add('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 880 520" font-family="Helvetica, Arial, sans-serif" role="img" aria-labelledby="t d">')
add('<title id="t">Cut off the far side of the outermost glued graph</title>')
add('<desc id="d">A finite set in the Cayley graph, seen from a point o on the left. It runs through several glued finite graphs. In the one farthest to the right a small seam near the entry is orange and all the rest is blue. The blue part has no edges to other parts. Below: a number line from 0 to 1 on which the interval from 1 - 8/k to 1 - 6/k is filled.</desc>')
add('<rect width="880" height="520" fill="#ffffff"/>')
line((60, 190), (95, 180), (130, 186), (166, 176))
blob(222, 170, 56, 16, 1)
line((276, 154), (310, 138), (345, 120), (378, 104))
blob(424, 92, 48, 14, 2)
line((262, 210), (300, 240), (340, 262), (378, 280))
blob(420, 296, 44, 12, 3)
line((476, 92), (515, 118), (552, 146), (585, 170))
cx, cy, R = 690, 190, 108


def colour(p):
    return B if math.hypot(p[0] - (cx - R), p[1] - cy) < 52 else W


blob(cx, cy, R, 28, 4, colour)
add(f'<circle cx="60" cy="190" r="6" fill="{INK}"/>')
text(60, 218, "o", 17)
text(222, 256, "glued graphs", 14, SOFT)
text(690, 56, "outermost glued graph", 15, INK, "middle", 'font-weight="bold"')
text(560, 215, "seam", 15, B, "middle", 'font-weight="bold"')
text(690, 324, "far side: no edge leads out of the graph,", 14, W)
text(690, 342, "so it can be cut off, and it is not too dense", 14, W)
# number line
L, Rr, y = 80, 800, 440
add(f'<line x1="{L}" x2="{Rr}" y1="{y}" y2="{y}" stroke="{INK}" stroke-width="1.5"/>')
a, b = L + 0.80 * (Rr - L), L + 0.86 * (Rr - L)
add(f'<rect x="{a:.0f}" y="{y - 7}" width="{b - a:.0f}" height="14" fill="{W}"/>')
for x, s in ((L, "0"), (Rr, "1")):
    add(f'<line x1="{x}" x2="{x}" y1="{y - 6}" y2="{y + 6}" stroke="{INK}" stroke-width="1.5"/>')
    text(x, y + 27, s, 14)
text(a - 6, y + 27, "1 - 8/k", 13, W, "end")
text(b + 6, y + 27, "1 - 6/k (not included)", 13, W, "start")
text(L, y - 26, "Cheeger constants for generating sets with k elements: the whole blue part occurs", 15, INK, "start", 'font-weight="bold"')
text(L, 500, "A sketch. The real glued graphs are huge and have no short cycles; the real k is very large, so the blue part is tiny.", 13, SOFT, "start")
add("</svg>")
open(D + "/outermost.svg", "w").write("\n".join(o) + "\n")
