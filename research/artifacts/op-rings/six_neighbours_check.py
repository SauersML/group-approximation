# Triangular lattice drawings in which the six neighbours of every point lie on a circle.
# 1. Tests the explicit family f(2 mu + eps) = P mu + eps and the capped antiprisms.
# 2. With a file name as argument it draws three members of the family (SVG).
# Pure Python, runs in about a second. A check, not a part of any proof.
import cmath
import math
import sys

w = cmath.exp(2j*math.pi/3)
STEP = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]  # x + y w; -w^2 = 1 + w
EPS = {(0, 0): (0, 0), (1, 0): (1, 0), (0, 1): (0, 1), (1, 1): (-1, -1)}


def f(x, y, P):
    ex, ey = EPS[x % 2, y % 2]
    return P*((x-ex)//2 + (y-ey)//2*w) + ex + ey*w


def circle(a, b, c):
    B, C = b-a, c-a
    d = 2*(B.real*C.imag - B.imag*C.real)
    z = 1j*(B*abs(C)**2 - C*abs(B)**2)/d
    return a+z, abs(z)


def param(deg):
    return 1 + cmath.exp(1j*math.radians(deg))


def around(x, y, P):
    return [f(x+a, y+b, P) for a, b in STEP]


worst, points = 0.0, 0
for deg in (-59, -35, -10, 0, 7, 20, 26, 41, 48, 59):
    P = param(deg)
    for x in range(-3, 4):
        for y in range(-3, 4):
            n, p = around(x, y, P), f(x, y, P)
            c, r = circle(n[0], n[2], n[4])
            worst = max(worst, abs(r-1), *(abs(abs(q-c)-1) for q in n))
            turn = [cmath.phase((n[(i+1) % 6]-p)/(n[i]-p)) for i in range(6)]
            assert min(turn) > 0 and abs(sum(turn)-2*math.pi) < 1e-9, (deg, x, y)
            points += 1
print("explicit family:", points, "points, largest distance from the unit circle", worst)

worst = 0.0
for n in range(5, 13):
    rho = math.cos(2*math.pi/n)/math.cos(math.pi/n)
    ws = [cmath.exp(2j*math.pi*k/n) for k in range(n)]
    us = [rho*cmath.exp(2j*math.pi*(k+.5)/n) for k in range(n)]
    for k in range(n):  # neighbours of u_k: 0, u_{k-1}, w_k, w_{k+1}, u_{k+1}
        c, r = circle(0j, us[k-1], us[(k+1) % n])
        worst = max(worst, abs(abs(ws[k]-c)-r), abs(abs(ws[(k+1) % n]-c)-r))
assert worst < 1e-9
print("capped antiprisms n = 5..12: largest error at the inner ring", worst)

if len(sys.argv) > 1:
    PW, PH, s = 300, 330, 46
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 400" font-family="Helvetica, Arial, sans-serif">',
         '<rect width="960" height="400" fill="#ffffff"/>', '<defs>']
    for i in range(3):
        o.append('<clipPath id="p%d"><rect x="%d" y="10" width="%d" height="%d"/></clipPath>' % (i, 10+320*i, PW, PH))
    o.append('</defs>')
    R = range(-9, 10)
    for i, (deg, name) in enumerate(((0, "P = 2"), (26, "|P| = 1.95"), (48, "|P| = 1.83"))):
        P = param(deg)
        cx, cy = 10+320*i+PW/2, 10+PH/2
        X = lambda z: (cx+s*z.real, cy-s*z.imag)
        pts = {(x, y): f(x, y, P) for x in R for y in R}
        o.append('<g clip-path="url(#p%d)">' % i)
        see = lambda z: abs(z.real) < 4.6 and abs(z.imag) < 5
        for (x, y), p in pts.items():
            for a, b in STEP[:3]:
                q = pts.get((x+a, y+b))
                if q is not None and (see(p) or see(q)):
                    o.append('<path d="M%.1f %.1f L%.1f %.1f" stroke="#a0a0a0" stroke-width="1.4"/>' % (*X(p), *X(q)))
        for p in pts.values():
            if see(p):
                o.append('<circle cx="%.1f" cy="%.1f" r="2.4" fill="#222222"/>' % X(p))
        for (x, y), col in (((0, 2), "#c0392b"), ((-1, -2), "#1f5fa8")):
            n = around(x, y, P)
            c, r = circle(n[0], n[2], n[4])
            o.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="none" stroke="%s" stroke-width="3"/>' % (*X(c), s*r, col))
            for q in n:
                o.append('<circle cx="%.1f" cy="%.1f" r="4" fill="%s"/>' % (*X(q), col))
            o.append('<circle cx="%.1f" cy="%.1f" r="4" fill="#ffffff" stroke="%s" stroke-width="2.6"/>' % (*X(f(x, y, P)), col))
        o.append('</g>')
        o.append('<rect x="%d" y="10" width="%d" height="%d" fill="none" stroke="#555555"/>' % (10+320*i, PW, PH))
        o.append('<text x="%.0f" y="372" font-size="20" text-anchor="middle" fill="#222222">%s</text>' % (cx, name))
    o.append('</svg>')
    with open(sys.argv[1], "w") as h:
        h.write("\n".join(o)+"\n")
