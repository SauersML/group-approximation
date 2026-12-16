"""Picture: a shortest path through a finite set; and a path with light ends."""
import os
from math import cos, pi, sin
here = os.path.dirname(os.path.realpath(__file__))
W, H = 980, 500
BL, OR, RE, DK, GR = "#2a7fb8", "#e08a3c", "#c0272d", "#1b3a57", "#c9d3db"
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="100%" height="100%" fill="#ffffff"/>']


def text(x, y, s, z=16, a="middle", c="#222"):
    o.append('<text x="%.1f" y="%.1f" font-size="%d" fill="%s" '
             'text-anchor="%s">%s</text>' % (x, y, z, c, a, s))


def line(p, q, c, w, dash=""):
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" '
             'stroke-width="%.1f"%s/>' % (p + q + (c, w, ' stroke-dasharray='
                                         '"6 5"' if dash else "")))


def dot(p, r, c):
    o.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="%s"/>'
             % (p + (r, c)))


# left: square lattice, a set A, its boundary, a path through it
S, X, Y = 30, 40, 70
A = {(i, j) for i in range(3, 11) for j in range(3, 9)}
A -= {(3, 3), (10, 3), (3, 8), (10, 8), (3, 4), (10, 7), (9, 8), (4, 3)}
B = {(i + a, j + b) for i, j in A for a, b in
     ((1, 0), (-1, 0), (0, 1), (0, -1))} - A
P = [(0, 8), (1, 8), (1, 7), (2, 7), (3, 7), (4, 7), (4, 6), (5, 6), (6, 6),
     (7, 6), (7, 5), (8, 5), (9, 5), (9, 4), (10, 4), (11, 4), (12, 4),
     (12, 3), (13, 3)]


def xy(v):
    return (X + S*v[0], Y + S*v[1])


for i in range(14):
    for j in range(12):
        if i < 13:
            line(xy((i, j)), xy((i + 1, j)), "#e6ebef", 1)
        if j < 11:
            line(xy((i, j)), xy((i, j + 1)), "#e6ebef", 1)
for i in range(14):
    for j in range(12):
        v = (i, j)
        dot(xy(v), 6 if v in A or v in B else 3,
            BL if v in A else OR if v in B else GR)
for a, b in zip(P, P[1:]):
    line(xy(a), xy(b), DK, 4)
b = (6, 4)
for v in ((2, 7), (11, 4)):
    line(xy(v), xy(b), RE, 2, "dash")
    dot(xy(v), 9, OR)
dot(xy(b), 9, RE)
text(xy(b)[0] - 4, xy(b)[1] - 14, "b", 18, c=RE)
text(235, 36, "A shortest path through a finite set", 19)
text(235, 436, "Inside the set it is shorter than the way from its first", 15)
text(235, 456, "boundary place to b and on to its last boundary place.", 15)

# right: tree with levels, a path with light ends
text(735, 36, "Without fair counting: choose light ends", 19)
lev = [[(735, 95)]]
wid = [0, 118, 56, 27, 13]
rad = [15, 10.5, 7, 4.6, 3]
for k in range(1, 5):
    lev.append([(x + s*wid[k], y + 72) for x, y in lev[-1] for s in (-1, 1)])
path = set()
for i in (5, 10):
    j = i
    for k in range(4, -1, -1):
        path.add((k, j))
        j //= 2
for k in range(1, 5):
    for i, p in enumerate(lev[k]):
        on = (k, i) in path
        line(p, lev[k - 1][i//2], DK if on else GR, 4 if on else 1.4)
for k in range(5):
    for i, p in enumerate(lev[k]):
        dot(p, rad[k], DK if (k, i) in path else "#9fb3c2")
text(522, 100, "heavy", 15, "start", "#555")
text(517, 408, "light", 15, "start", "#555")
text(735, 436, "Up to a heavy place and down again: the two ends", 15)
text(735, 456, "weigh little against the whole path.", 15)
o.append("</svg>")
open(os.path.join(here, "boundary.svg"), "w").write("\n".join(o))
