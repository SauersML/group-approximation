# picture: largest distance from a square of the same area, against the excess; and the two shapes at the turning point
import os
from math import sqrt
W = os.path.dirname(os.path.abspath(__file__))
def rect(e): return 2 * (sqrt(2 * e + e * e) - e)
def sq(c): return 3 * sqrt(c) + sqrt(max(0.0, 1 - 3 * c)) - 1, 2 * (1 - c)
cs = 0.2686547062341714; es = (cs + 1 / cs) / 2 - 1; ds = 2 * (1 - cs)
X = lambda e: 70 + 480 * e / 1.1
Y = lambda d: 330 - 180 * d
def path(p, col, dash=""):
    return f'<path d="M' + " L".join(f"{X(a):.1f},{Y(b):.1f}" for a, b in p) + f'" fill="none" stroke="{col}" stroke-width="2.5"{dash}/>'
r1 = [(es * i / 200, rect(es * i / 200)) for i in range(201)]
r2 = [(es + (1.1 - es) * i / 20, rect(es + (1.1 - es) * i / 20)) for i in range(21)]
s1 = [sq(1 / 3 - (1 / 3 - cs) * i / 60) for i in range(61)]
s2 = [sq(cs - (cs - 0.25) * i / 20) for i in range(21)]
B, O, G = "#1f5fa8", "#c2571a", "#444"
D = ' stroke-dasharray="5 5"'
T = lambda x, y, s, a="start", c=G, z=13: f'<text x="{x:.1f}" y="{y:.1f}" text-anchor="{a}" fill="{c}" font-size="{z}">{s}</text>'
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 560" font-family="sans-serif">', '<rect width="640" height="560" fill="#fff"/>']
o += [f'<path d="M70,40 V330 H565" fill="none" stroke="{G}"/>', T(318, 372, "excess of the boundary over the square", "middle"), T(20, 28, "largest distance from a square of the same area")]
for e in (0, 0.25, 0.5, 0.75, 1): o += [f'<path d="M{X(e):.1f},330 v5" stroke="{G}"/>', T(X(e), 350, f"{e:g}", "middle", G, 12)]
for d in (0.5, 1, 1.5): o += [f'<path d="M65,{Y(d):.1f} h5" stroke="{G}"/>', T(60, Y(d) + 4, f"{d:g}", "end", G, 12)]
o += [path(r1, B), path(r2, B, D), path(s1, O, D), path(s2, O)]
o += [f'<circle cx="{X(es):.1f}" cy="{Y(ds):.1f}" r="4.5" fill="#000"/>', T(X(0.32), Y(0.86), "one rectangle", "start", B), T(X(0.80), Y(1.18), "four distant squares", "start", O)]
o += [T(X(es) - 8, Y(ds) - 12, "excess 0.9955, distance 1.4627", "end", "#000", 12)]
# inset: the crossing enlarged
IX = lambda e: 350 + 200 * (e - 0.975) / 0.03
IY = lambda d: 310 - 115 * (d - 1.41) / 0.1
def ipath(p, col, dash=""):
    q = [(e, d) for e, d in p if 0.975 <= e <= 1.005 and 1.41 <= d <= 1.51]
    return '<path d="M' + " L".join(f"{IX(e):.1f},{IY(d):.1f}" for e, d in q) + f'" fill="none" stroke="{col}" stroke-width="2.5"{dash}/>'
fr = lambda lo, hi: [(lo + (hi - lo) * i / 40, rect(lo + (hi - lo) * i / 40)) for i in range(41)]
fs = lambda lo, hi: [sq(lo + (hi - lo) * i / 400) for i in range(401)]
o += ['<rect x="350" y="195" width="200" height="115" fill="#fff" stroke="#999"/>', T(356, 210, "the crossing, enlarged", "start", G, 12)]
o += [ipath(fr(0.975, es), B), ipath(fr(es, 1.005), B, D), ipath(fs(cs, 1 / 3), O, D), ipath(fs(0.25, cs), O)]
o += [f'<circle cx="{IX(es):.1f}" cy="{IY(ds):.1f}" r="4" fill="#000"/>', T(70, 388, "Proved for all sets up to excess 0.25, beyond that for the sets of Theorem 2.", "start", G, 12)]
u = 100; y0 = 520
o += [T(70, 405, "The two worst shapes at the turning point, same area and same boundary:")]
o += [f'<rect x="70" y="{425}" width="{u / cs:.1f}" height="{u * cs:.1f}" fill="{B}" fill-opacity=".75"/>']
s, t = sqrt(cs), sqrt(1 - 3 * cs)
for i in range(3): o.append(f'<rect x="{70 + i * 1.3 * u:.1f}" y="{y0 - s * u:.1f}" width="{s * u:.1f}" height="{s * u:.1f}" fill="{O}" fill-opacity=".75"/>')
o += [f'<rect x="{70 + 3.9 * u:.1f}" y="{y0 - t * u:.1f}" width="{t * u:.1f}" height="{t * u:.1f}" fill="{O}" fill-opacity=".75"/>', T(70, 545, "(the squares may be anywhere, as long as they are far apart)", "start", G, 12), '</svg>']
open(W + "/turning_point.svg", "w").write("\n".join(o) + "\n")
print(es, ds, rect(es), sq(cs))
