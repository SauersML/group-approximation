"""The plane group p6m = reflection group of the triangle (90, 60, 30) degrees.
Generators: the three reflections b, c, d in the sides, and the half turn bc.
Exact arithmetic: matrices over Z in the basis 1, w (w = exp(i pi/3)) scaled.
Counts dead ends in balls, and draws the picture (dead.svg)."""
import os, sys
from fractions import Fraction as Q

here = os.path.dirname(os.path.realpath(__file__))
R = int(sys.argv[1]) if len(sys.argv) > 1 else 60

# Coordinates in the basis e1 = (1,0), e2 = (1/2, sqrt3/2).
# An affine map is (a,b,c,d,x,y): (p,q) -> (a p + b q + x, c p + d q + y).


def mul(f, g):
    a, b, c, d, x, y = f
    A, B, C, D, X, Y = g
    return (a*A + b*C, a*B + b*D, c*A + d*C, c*B + d*D,
            a*X + b*Y + x, c*X + d*Y + y)


# b: reflection in the x-axis:  e1 -> e1, e2 -> e1 - e2
b = (1, 1, 0, -1, 0, 0)
# c: reflection in the y-axis:  e1 -> -e1, e2 -> e2 - e1
c = (-1, -1, 0, 1, 0, 0)
# d: reflection in the line through (3,0) and (0, sqrt3), angle 30 at (3,0).
# (0, sqrt3) = 2 e2 - e1.  Linear part: reflection in the direction 150 deg:
# e1 (0 deg) -> 300 deg = e1 - e2 ; e2 (60) -> 240 deg = -e2 ... fix (3,0).
lin = (1, 0, -1, -1)
px, py = 3, 0
d = lin + (px - (lin[0]*px + lin[1]*py), py - (lin[2]*px + lin[3]*py))
one = (1, 0, 0, 1, 0, 0)


def power(g, k):
    r = one
    for _ in range(k):
        r = mul(r, g)
    return r


assert mul(b, b) == mul(c, c) == mul(d, d) == one
assert mul(b, c) == mul(c, b)
orders = []
for g in (mul(c, d), mul(b, d)):
    orders.append(next(k for k in range(1, 20) if power(g, k) == one))
assert sorted(orders) == [3, 6], orders
gens = [b, c, d, mul(b, c)]

dist = {one: 0}
layers = [[one]]
for r in range(1, R + 2):
    new = []
    for x in layers[-1]:
        for s in gens:
            y = mul(x, s)
            if y not in dist:
                dist[y] = r
                new.append(y)
    layers.append(new)
tot = dead = 0
isdead = {}
for r in range(R + 1):
    k = 0
    for x in layers[r]:
        isdead[x] = all(dist[mul(x, s)] <= r for s in gens)
        k += isdead[x]
    tot += len(layers[r])
    dead += k
    if r % 6 == 0 or r == R:
        print("radius", r, "ball", tot, "dead", dead, "share %.4f" % (dead/tot))

# picture -----------------------------------------------------------------
RP = 17
S3 = 3 ** .5 / 2
tri = [(0, 0), (3, 0), (-1, 2)]


def pt(f, p):
    a, bb, cc, dd, x, y = f
    u, v = a*p[0] + bb*p[1] + x, cc*p[0] + dd*p[1] + y
    return u + v/2, v*S3


W, H = 1000, 560
cx, cy, sc = 735, 292, 8.6
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
       'font-family="Helvetica, Arial, sans-serif">' % (W, H),
       '<rect width="100%" height="100%" fill="#ffffff"/>']
n1 = n2 = 0
for r in range(RP + 1):
    for x in layers[r]:
        P = " ".join("%.1f,%.1f" % (cx + sc*u, cy - sc*v)
                     for u, v in (pt(x, p) for p in tri))
        col = "#d9601a" if isdead[x] else "#cfe0ee"
        if r == 0:
            col = "#1b3a57"
        n1 += 1
        n2 += isdead[x]
        out.append('<polygon points="%s" fill="%s" stroke="#ffffff" '
                   'stroke-width="0.7"/>' % (P, col))
print("picture: radius", RP, "places", n1, "dead", n2)
T = '<text x="%d" y="%d" font-size="%d" fill="#222" text-anchor="%s">%s</text>'
out.append(T % (735, 34, 19, "middle", "In the plane: about one third"))
out.append(T % (735, 542, 14, "middle",
                "Orange: no single step leads farther from the dark triangle"))
# left panel: the ship
out.append(T % (235, 34, 19, "middle", "With many dimensions: nearly all"))


def ship(x, y, ang, col, L=62):
    return ('<g transform="translate(%d,%d) rotate(%d)">'
            '<path d="M22,0 L-14,-11 L-8,0 L-14,11 Z" fill="%s"/>'
            '<line x1="26" y1="0" x2="%d" y2="0" stroke="%s" stroke-width="3"/>'
            '<path d="M%d,0 l-11,-6 l0,12 Z" fill="%s"/></g>'
            % (x, y, ang, col, 26 + L, col, 26 + L + 9, col))


out.append('<circle cx="70" cy="300" r="9" fill="#1b3a57"/>')
out.append(T % (70, 330, 15, "middle", "home"))
for yy, ang, col in ((160, -60, "#d9601a"), (440, 60, "#d9601a")):
    pass
out.append('<path d="M235,80 A290,290 0 0 1 235,520" fill="none" '
           'stroke="#9bb" stroke-width="1.5" stroke-dasharray="6 6"/>')
out.append('<line x1="84" y1="300" x2="318" y2="300" stroke="#9bb" '
           'stroke-width="1.5" stroke-dasharray="3 5"/>')
out.append(ship(335, 300, 0, "#3f7fb5"))
out.append(T % (372, 335, 14, "middle", "engine points outward: rare"))
import math
for a in (-27, 27):
    X = 45 + 290*math.cos(math.radians(a))
    Y = 300 + 290*math.sin(math.radians(a))
    out.append(ship(int(X), int(Y), a - 88 if a < 0 else a + 88, "#d9601a", 48))
out.append(T % (130, 150, 14, "middle", "engine points sideways:"))
out.append(T % (130, 168, 14, "middle", "typical, a dead end"))
out.append(T % (235, 542, 14, "middle",
                "One strong engine, fixed to the ship. Turning costs a move."))
out.append("</svg>")
open(os.path.join(here, "dead.svg"), "w").write("\n".join(out))
