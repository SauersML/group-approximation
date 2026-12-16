"""The figures levels.svg, level-five.svg and open-book.svg for the page on the limit space.
Usage: draw4.py FOLDER   (writes the three files into FOLDER)"""
import math, sys
from draw1 import tiles, COL

FONT = 'font-family="Helvetica, Arial, sans-serif"'


def svg(W, H, body):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">'
            f'<rect width="{W}" height="{H}" fill="white"/>\n{body}\n</svg>\n')


def text(x, y, t, size=20, fill="#333", anchor="middle"):
    return f'<text x="{x:.0f}" y="{y:.0f}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" {FONT}>{t}</text>'


def flat(a, b, n, x0, y0, w, h, width, alpha, dots):
    out, by, pts = [], {}, set()
    for p, (u, v) in tiles(a, b, n):
        U = (x0 + w * u[0], y0 + h * (1 - u[1]))
        V = (x0 + w * v[0], y0 + h * (1 - v[1]))
        by.setdefault(p, []).append(f"M{U[0]:.1f} {U[1]:.1f}L{V[0]:.1f} {V[1]:.1f}")
        pts.add((round(U[0], 1), round(U[1], 1)))
        pts.add((round(V[0], 1), round(V[1], 1)))
    for p, l in by.items():
        c = "#333333" if p is None else COL[p]
        out.append(f'<path d="{"".join(l)}" stroke="{c}" stroke-width="{width}" stroke-opacity="{alpha}" '
                   f'fill="none" stroke-linecap="round"/>')
    if dots:
        out += [f'<circle cx="{x}" cy="{y}" r="{dots}" fill="#222"/>' for x, y in sorted(pts)]
    return "\n".join(out)


def levels(a, b):
    W, H, w, h = 1500, 1010, 640, 370
    b1 = []
    for n, (x, y, wd, dots) in enumerate(((70, 60, 4, 5), (790, 60, 4, 5), (70, 550, 2.6, 4), (790, 550, 1.4, 2.2))):
        b1.append(flat(a, b, n, x, y, w, h, wd, 0.95, dots))
        words = ("one edge", "5 pages, one edge each", "25 edges", "125 edges")[n]
        b1.append(text(x + w / 2, y + h + 42, f"level {n}: {words}"))
        b1.append(text(x - 28, y + h / 2 + 7, "E", 24))
        b1.append(text(x + w + 28, y + h / 2 + 7, "A", 24))
    return svg(W, H, "\n".join(b1))


def five(a, b, n):
    W, H = 1500, 960
    names = ("page 1", "page 2", "page 3", "page 4", "page 5")
    out = [flat(a, b, n, 30, 60, W - 60, H - 90, 0.5, 0.85, 0)]
    out.append(text(W / 2, 34, "the spine", 20))
    for i, t in enumerate(names):
        x = 110 + 150 * i if i < a else W - 110 - 150 * (a + b - 1 - i)
        out.append(text(x, 34, t, 20, COL[i]))
    return svg(W, H, "\n".join(out))


def book(a, b, n):
    W, H = 1500, 1000
    tilt, dist, scale = math.radians(27), 4.2, 500
    angles = [math.radians(t) for t in (192, 148, 106, 52, -12)]

    def cam(r, h, th):
        X, Y, Z = r * math.cos(th), h - 0.5, r * math.sin(th) - 0.35
        Y2, Z2 = Y * math.cos(tilt) + Z * math.sin(tilt), Z * math.cos(tilt) - Y * math.sin(tilt)
        f = dist / (dist + Z2)
        return W / 2 + scale * X * f, H * 0.50 - scale * Y2 * f

    segs = tiles(a, b, n)
    out = []
    order = sorted(range(a + b), key=lambda i: -math.sin(angles[i]))
    for i in order:
        th, L = angles[i], 1.12
        corners = [cam(0, -0.04, th), cam(L, -0.04, th), cam(L, 1.04, th), cam(0, 1.04, th)]
        P = " ".join(f"{x:.1f},{y:.1f}" for x, y in corners)
        out.append(f'<polygon points="{P}" fill="white" fill-opacity="0.42"/>')
        out.append(f'<polygon points="{P}" fill="{COL[i]}" fill-opacity="0.10" stroke="{COL[i]}" stroke-width="1.6"/>')
        d = []
        for _, (u, v) in segs:
            p, q = cam(L * 0.97 * (1 - u[0]), u[1], th), cam(L * 0.97 * (1 - v[0]), v[1], th)
            d.append(f"M{p[0]:.1f} {p[1]:.1f}L{q[0]:.1f} {q[1]:.1f}")
        out.append(f'<path d="{"".join(d)}" stroke="{COL[i]}" stroke-width="1.5" fill="none" stroke-linecap="round"/>')
    ends = sorted({round(p[1], 6) for _, s in segs for p in s if p[0] > 1 - 1e-9})
    top, bot = cam(0, 1.04, 0), cam(0, -0.04, 0)
    out.append(f'<line x1="{top[0]:.1f}" y1="{top[1]:.1f}" x2="{bot[0]:.1f}" y2="{bot[1]:.1f}" stroke="#222" stroke-width="2"/>')
    for h in ends:
        x, y = cam(0, h, 0)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5.5" fill="#222"/>')
    out.append(text(bot[0], bot[1] + 44, "the spine: here the pages are sewn together", 20))
    return svg(W, H, "\n".join(out))


if __name__ == "__main__":
    f = sys.argv[1].rstrip("/") + "/"
    open(f + "levels.svg", "w").write(levels(2, 3))
    open(f + "level-five.svg", "w").write(five(2, 3, 5))
    open(f + "open-book.svg", "w").write(book(2, 3, 3))
