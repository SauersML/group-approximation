# Draws the sponge of squares in three positions with its spherical triangle: python3 sponge_picture.py OUT.svg
# The colour of a wall tells from which side one sees it: red or blue tunnels.
import itertools
import math
import sys

RED, BLUE, N, CUT = (214, 96, 77), (92, 142, 196), 4, 2


def dot(a, b): return sum(x*y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def scale(a, k): return tuple(k*x for x in a)
def add(*v): return tuple(map(sum, zip(*v)))
def unit(a): return scale(a, 1/math.sqrt(dot(a, a)))


def arrows(side):  # three unit vectors around (1,1,1), any two with the angle side; then the vectors at right angles
    c = math.cos(side)
    p, q = math.sqrt((1+2*c)/3), math.sqrt(2*(1-c)/3)
    up, b = unit((1, 1, 1)), []
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        b.append(add(scale(up, p), scale(unit(add(e, scale(up, -dot(e, up)))), q)))
    return [unit(cross(b[(m+1) % 3], b[(m+2) % 3])) for m in range(3)], b


EYE = unit((1.0, .62, .48))
RIGHT = unit(cross((0, 0, 1), EYE))
UP = cross(EYE, RIGHT)
LIGHT = unit((.75, .2, .9))


def flat(p): return dot(p, RIGHT), -dot(p, UP)


def paint(base, n):
    k = .5+.5*abs(dot(n, LIGHT))
    return "#%02x%02x%02x" % tuple(min(255, int(c*k*1.12)) for c in base)


def sponge(side, cx, cy, size, out):
    a, b = arrows(side)

    def f(p):
        s = (0, 0, 0)
        for m in range(3):
            for i in range(N):
                s = add(s, scale((b, a)[i % 2][m], min(max(p[m]-i, 0), 1)))
        return s
    mid, items = f((N/2,)*3), []
    blue = lambda c: sum(x % 2 for x in c) >= 2
    for c in itertools.product(range(-1, N), repeat=3):
        for m in range(3):
            d = tuple(c[k]+(k == m) for k in range(3))
            if blue(c) == blue(d) or max(d) >= N or min(c[k] for k in range(3) if k != m) < 0:
                continue
            i, j = [k for k in range(3) if k != m]

            def at(u, v):
                p = list(map(float, d))
                p[i] += u
                p[j] += v
                return add(f(p), scale(mid, -1))
            n = cross(add(at(1, 0), scale(at(0, 0), -1)), add(at(0, 1), scale(at(0, 0), -1)))
            ahead = f(tuple(d[k]+.5 for k in range(3)))  # a point of the cube d
            back = f(tuple(c[k]+.5 for k in range(3)))
            sees = d if dot(EYE, n)*dot(add(ahead, scale(back, -1)), n) > 0 else c
            colour = paint(BLUE if blue(sees) else RED, unit(n))
            for u, v in itertools.product(range(CUT), repeat=2):
                q = [at((u+x)/CUT, (v+y)/CUT) for x, y in ((0, 0), (1, 0), (1, 1), (0, 1))]
                rim = [k for k, r in enumerate((v == 0, u == CUT-1, v == CUT-1, u == 0)) if r]
                items.append((dot(add(*q), EYE), q, colour, rim))
    k = size
    for _, q, colour, rim in sorted(items, key=lambda t: t[0]):
        P = [(cx+k*x, cy+k*y) for x, y in map(flat, q)]
        out.append('<path d="M%s Z" fill="%s" stroke="%s" stroke-width=".7"/>' % (" L".join("%.1f %.1f" % p for p in P), colour, colour))
        for r in rim:
            out.append('<path d="M%.1f %.1f L%.1f %.1f" stroke="#2b2b2b" stroke-width="1.3" stroke-linecap="round"/>' % (*P[r], *P[(r+1) % 4]))


def globe(side, cx, cy, R, out):
    b = arrows(side)[1]
    # look at the middle of the triangle from slightly above
    z = unit((1, 1, 1))
    x = unit(cross((0, 0, 1), z))
    y = cross(z, x)
    see = lambda p: (cx+R*dot(p, x), cy-R*dot(p, y), dot(p, z))
    out.append('<circle cx="%d" cy="%d" r="%d" fill="#f1efe9" stroke="#8a8a8a" stroke-width="1.2"/>' % (cx, cy, R))
    for t in range(-60, 61, 30):
        w, h = R*math.cos(math.radians(t)), R*math.sin(math.radians(t))
        out.append('<ellipse cx="%d" cy="%d" rx="%.1f" ry="%d" fill="none" stroke="#d5d2c8" stroke-width=".8"/>' % (cx, cy, abs(h) if t else .1, R))
        out.append('<path d="M%.1f %.1f H%.1f" stroke="#d5d2c8" stroke-width=".8"/>' % (cx-w, cy+h, cx+w))
    line, front = [], True
    for m in range(3):
        p, q = b[m], b[(m+1) % 3]
        for s in range(24):
            v = see(unit(add(scale(p, 1-s/24), scale(q, s/24))))
            front &= v[2] > -1e-9
            line.append("%.1f %.1f" % v[:2])
    out.append('<path d="M%s Z" fill="#e9c46a" fill-opacity=".75" stroke="#2b2b2b" stroke-width="2.2" stroke-linejoin="round"%s/>' % (" L".join(line), "" if front else ' stroke-dasharray="5 4"'))
    for p in b:
        v = see(p)
        out.append('<circle cx="%.1f" cy="%.1f" r="4" fill="#2b2b2b"/>' % v[:2])


out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1200 620" font-family="Helvetica, Arial, sans-serif">', '<rect width="1200" height="620" fill="white"/>']
small = math.radians(36)
polar = math.pi-math.acos(math.cos(small)/(1+math.cos(small)))
for n, side in enumerate((small, math.pi/2, polar)):
    cx = 200+400*n
    c = math.cos(side)
    ratio = math.sin(side)/math.sqrt(1-(c/(1+c))**2)
    sponge(side, cx, 215, 62, out)
    globe(side, cx-60, 510, 74, out)
    text = "1 : %.2f" % (1/ratio) if ratio < .999 else "%.2f : 1" % ratio if ratio > 1.001 else "1 : 1"
    out.append('<text x="%d" y="502" font-size="17" fill="#333"><tspan fill="#b8432f">red</tspan> : <tspan fill="#33689f">blue</tspan></text>' % (cx+40))
    out.append('<text x="%d" y="528" font-size="19" fill="#333">%s</text>' % (cx+40, text))
out.append("</svg>")
open(sys.argv[1], "w").write("\n".join(out)+"\n")
