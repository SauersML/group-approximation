"""Draws two-doors.svg from toy.json."""
import json, math, os
D = os.path.dirname(os.path.abspath(__file__))
pts = [p for p in json.load(open(D + "/toy.json")) if p[0] >= 4]
A, B, INK, SOFT = "#2468a8", "#c8681e", "#222222", "#777777"
o = []
def add(s):
    o.append(s)
def text(x, y, s, size=15, fill=INK, anchor="middle", extra=""):
    add(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" {extra}>{s}</text>')
add('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 880 640" font-family="Helvetica, Arial, sans-serif" role="img" aria-labelledby="t d">')
add('<title id="t">A walker with two doors who never decides</title>')
add('<desc id="d">Above: a house with door A to the left and door B to the right. A long walk leaves through door A and returns, a very short one uses door B. Below: a curve, the chance that door A was used, given that the walker is home at time n, on a logarithmic time axis. It rises to 0.77, falls to 0.23 and rises to 0.995.</desc>')
add('<rect width="880" height="640" fill="#ffffff"/>')
# gardens
add(f'<rect x="30" y="20" width="350" height="230" rx="16" fill="{A}" fill-opacity="0.09"/>')
add(f'<rect x="500" y="20" width="350" height="230" rx="16" fill="{B}" fill-opacity="0.10"/>')
text(48, 46, "garden A", 16, A, "start", 'font-weight="bold"')
text(832, 46, "garden B", 16, B, "end", 'font-weight="bold"')
# house
add(f'<path d="M388 130 L440 78 L492 130 Z" fill="#eeeeee" stroke="{INK}" stroke-width="2"/>')
add(f'<rect x="396" y="130" width="88" height="86" fill="#f7f7f7" stroke="{INK}" stroke-width="2"/>')
add(f'<rect x="396" y="164" width="13" height="52" fill="{A}"/>')
add(f'<rect x="471" y="164" width="13" height="52" fill="{B}"/>')
text(440, 118, "home", 13)
add(f'<circle cx="440" cy="190" r="7" fill="{INK}"/>')
# a long random-looking loop through door A
import random
r = random.Random(5)
def loop(x0, y0, x1, y1, xa, ya, xb, yb, n, seed):
    """random closed path from (x0,y0) that stays in the box"""
    r.seed(seed)
    k = [r.gauss(0, 1) for _ in range(12)]
    P = []
    for i in range(n + 1):
        s = i / n
        w = math.sin(math.pi * s) ** 0.7
        u = sum(k[j] * math.sin((j + 1) * math.pi * s) / (j + 1) for j in range(6))
        v = sum(k[j + 6] * math.sin((j + 1) * math.pi * s) / (j + 1) for j in range(6))
        P.append((s, w, u, v))
    us, vs = [p[2] for p in P], [p[3] for p in P]
    out = []
    for s, w, u, v in P:
        tx = xa + (u - min(us)) / (max(us) - min(us)) * (xb - xa)
        ty = ya + (v - min(vs)) / (max(vs) - min(vs)) * (yb - ya)
        w = min(1, w * 1.25)
        x, y = x0 + (tx - x0) * w, y0 + (ty - y0) * w
        x += r.gauss(0, 2.2) * w
        y += r.gauss(0, 2.2) * w
        out.append((x, y))
    out[0] = out[-1] = (x0, y0)
    return "M" + " L".join(f"{x:.1f} {y:.1f}" for x, y in out)
add(f'<path d="{loop(397, 190, 0, 0, 60, 70, 350, 232, 260, 11)}" fill="none" stroke="{A}" stroke-width="2" stroke-linejoin="round"/>')
add(f'<path d="M483 190 q18 -20 30 -4 q8 16 -8 20 q-14 2 -22 -12" fill="none" stroke="{B}" stroke-width="2"/>')
text(440, 270, "Home again after a long time?", 14)
text(675, 130, "Then nearly all of the time", 15, SOFT)
text(675, 151, "was one walk behind one door.", 15, SOFT)
text(675, 172, "Which door? That depends on n.", 15, SOFT)
# plot
L, Rr, T, Bo = 96, 840, 318, 570
n0, n1 = math.log(4), math.log(4400)
X = lambda n: L + (math.log(n) - n0) / (n1 - n0) * (Rr - L)
Y = lambda v: Bo - v * (Bo - T)
text(L - 60, 292, "Chance that door A was used, if the walker is home at time n", 15, INK, "start", 'font-weight="bold"')
for v, s in ((0, "0"), (0.5, "1/2"), (1, "1")):
    add(f'<line x1="{L}" x2="{Rr}" y1="{Y(v):.1f}" y2="{Y(v):.1f}" stroke="#dddddd"/>')
    text(L - 12, Y(v) + 5, s, 14, SOFT, "end")
for n in (10, 100, 1000):
    add(f'<line x1="{X(n):.1f}" x2="{X(n):.1f}" y1="{Bo}" y2="{Bo + 6}" stroke="{SOFT}"/>')
    text(X(n), Bo + 23, str(n), 14, SOFT)
text(Rr, Bo + 23, "time n", 14, SOFT, "end")
seg = lambda P: "M" + " L".join(f"{X(n):.1f} {Y(v):.1f}" for n, v, _ in P)
add(f'<path d="{seg(pts)}" fill="none" stroke="{INK}" stroke-width="3" stroke-linejoin="round"/>')
text(X(20), Y(0.86), "door A wins", 15, A, "middle", 'font-weight="bold"')
text(X(105), Y(0.10), "door B wins", 15, B, "middle", 'font-weight="bold"')
text(X(1250), Y(0.86), "door A wins", 15, A, "middle", 'font-weight="bold"')
add(f'<path d="M{X(4400) - 4:.1f} {Y(0.93):.1f} q14 60 2 120" fill="none" stroke="{SOFT}" stroke-width="2" stroke-dasharray="3 5"/>')
text(Rr - 8, Y(0.36), "in the theorem: and so on", 14, SOFT, "end", 'font-style="italic"')
text(L - 60, 624, "The formula behind the curve is exact. The two sets of return chances put into it are invented, to show three swings at small n.", 13, SOFT, "start")
add("</svg>")
open(D + "/two-doors.svg", "w").write("\n".join(o) + "\n")
