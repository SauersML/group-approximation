"""Picture: a cubic network and the network of its links (line graph)."""
import os
from math import atan2, cos, pi, sin
here = os.path.dirname(os.path.realpath(__file__))
W, H = 980, 520
BL, OR, RE, DK, GR = "#2a7fb8", "#e08a3c", "#c0272d", "#1b3a57", "#b9c6d0"
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="100%" height="100%" fill="#ffffff"/>']


def text(x, y, s, z=16, a="middle", c="#222"):
    o.append('<text x="%.1f" y="%.1f" font-size="%d" fill="%s" '
             'text-anchor="%s">%s</text>' % (x, y, z, c, a, s))


def line(p, q, c, w):
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" '
             'stroke-width="%.1f" stroke-linecap="round"/>'
             % (p + q + (c, w)))


def dot(p, r, c):
    o.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="%s"/>'
             % (p + (r, c)))


def turn(c, r, a, b, col):
    """Arc with an arrow head around c, from angle a to b (degrees)."""
    P = [(c[0] + r*cos(pi*t/180), c[1] + r*sin(pi*t/180))
         for t in [a + (b - a)*i/24 for i in range(25)]]
    o.append('<polyline points="%s" fill="none" stroke="%s" '
             'stroke-width="2.6"/>'
             % (" ".join("%.1f,%.1f" % p for p in P), col))
    (x, y), (u, v) = P[-1], P[-3]
    d = atan2(y - v, x - u)
    tip = [(x + 7*cos(d), y + 7*sin(d))] + [
        (x + 7*cos(d + s), y + 7*sin(d + s)) for s in (2.3, -2.3)]
    o.append('<polygon points="%s" fill="%s"/>'
             % (" ".join("%.1f,%.1f" % p for p in tip), col))


# a tree-like piece of the cubic network: place, its angle, its parent
LEN = [0, 92, 66, 46]
V = [((0.0, 0.0), None, None, 0)]
for k in range(3):
    V.append(((LEN[1]*cos(-pi/2 + 2*pi*k/3), LEN[1]*sin(-pi/2 + 2*pi*k/3)),
              -pi/2 + 2*pi*k/3, 0, 1))
for lev, w in ((2, 0.86), (3, 0.62)):
    for i, (p, a, q, l) in list(enumerate(V)):
        if l == lev - 1:
            for s in (-w, w):
                V.append(((p[0] + LEN[lev]*cos(a + s),
                           p[1] + LEN[lev]*sin(a + s)), a + s, i, lev))


def at(p, c):
    return (p[0] + c[0], p[1] + c[1])


L, R = (235.0, 262.0), (735.0, 262.0)
text(L[0], 34, "Three links at each place", 18)
text(R[0], 34, "The network of the links", 18)
for p, a, q, l in V[1:]:
    line(at(p, L), at(V[q][0], L), DK if l < 3 else GR, 3 if l < 3 else 2)
for p, a, q, l in V:
    if l < 3:
        dot(at(p, L), 6.5, BL)
turn(L, 27, -75, 15, RE)
m = at((V[2][0][0]/2, V[2][0][1]/2), L)
dot(m, 3.5, OR)
turn(m, 15, 60, 190, OR)
turn(m, 15, 240, 370, OR)

# line graph: one place for each link, a triangle for each old place
mid = {i: (((V[i][0][0] + V[V[i][2]][0][0])/2),
           ((V[i][0][1] + V[V[i][2]][0][1])/2)) for i in range(1, len(V))}
for j, (p, a, q, l) in enumerate(V):
    if l == 3:
        continue
    star = [i for i in range(1, len(V)) if V[i][2] == j] + ([j] if j else [])
    T = [at(mid[i], R) for i in star]
    o.append('<polygon points="%s" fill="%s"/>'
             % (" ".join("%.1f,%.1f" % t for t in T),
                "#f6dcc0" if j == 0 else "#e9f0f5"))
    for s in range(3):
        line(T[s], T[s - 1], DK if l < 2 else GR, 3 if l < 2 else 2)
for i in mid:
    dot(at(mid[i], R), 6.5 if V[i][3] < 3 else 4,
        OR if V[i][3] == 1 else BL if V[i][3] == 2 else GR)
turn(R, 13, -80, 190, RE)
text(L[0], 462, "One symmetry turns the links around a place,", 15)
text(L[0], 483, "another one turns a link around.", 15)
text(R[0], 462, "Four links at each place, two triangles. If a repeating", 15)
text(R[0], 483, "choice has one side of a triangle, it has all three.", 15)
o.append("</svg>")
open(os.path.join(here, "corners.svg"), "w").write("\n".join(o))
