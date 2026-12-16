"""Pictures of the graphs Delta_n for the alphabet X = Y u F, Y = {1..a}, F = {a+1..a+b}.
One tile = one edge with an E-end (left, x=0) and an A-end (right, x=1).
Page y: E-end stays left, squeezed into the y-th part of the left side; A-end on the spine x=1/2.
Page f: mirrored, A-end on the spine, E-end on the right side, squeezed into the f-th part.
Usage: draw1.py a b n out.svg [size]"""
import sys

COL = ["#0072B2", "#56B4E9", "#D55E00", "#E69F00", "#CC79A7", "#009E73", "#999999"]


def part(i, k, h):
    """i-th of k parts of [0,1], with small gaps, so that a Cantor set appears"""
    gap = 0.12 / k
    w = (1 - (k - 1) * gap) / k
    return i * (w + gap) + w * h


def maps(a, b):
    out = []
    for i in range(a):
        out.append(lambda x, h, i=i: (x / 2, (1 - x) * part(i, a, h) + x * h))
    for i in range(b):
        out.append(lambda x, h, i=i: (1 - x / 2, (1 - x) * part(i, b, h) + x * h))
    return out


def tiles(a, b, n):
    """list of (first page, polyline) for Delta_n; a tile is a straight edge"""
    ms = maps(a, b)
    segs = [(None, ((0.0, 0.5), (1.0, 0.5)))]
    for _ in range(n):
        new = []
        for p, m in enumerate(ms):
            for _, (u, v) in segs:
                new.append((p, (m(*u), m(*v))))
        segs = new
    return segs


def group(a, b, n, x0, y0, w, hh, width, alpha):
    s = []
    byp = {}
    for p, (u, v) in tiles(a, b, n):
        byp.setdefault(p, []).append(
            f"M{x0+w*u[0]:.1f} {y0+hh*(1-u[1]):.1f}L{x0+w*v[0]:.1f} {y0+hh*(1-v[1]):.1f}")
    for p, l in byp.items():
        c = "#222" if p is None else COL[p % len(COL)]
        s.append(f'<path d="{"".join(l)}" stroke="{c}" stroke-width="{width}" '
                 f'stroke-opacity="{alpha}" fill="none" stroke-linecap="round"/>')
    return "\n".join(s)


if __name__ == "__main__":
    a, b, n = map(int, sys.argv[1:4])
    out = sys.argv[4]
    W = int(sys.argv[5]) if len(sys.argv) > 5 else 1400
    H = int(W * 0.62)
    m = 30
    width = {0: 3, 1: 3, 2: 2.4, 3: 1.6, 4: 0.9, 5: 0.45, 6: 0.22}.get(n, 0.15)
    alpha = {5: 0.8, 6: 0.55}.get(n, 0.9)
    body = group(a, b, n, m, m, W - 2 * m, H - 2 * m, width, alpha)
    open(out, "w").write(
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}">'
        f'<rect width="{W}" height="{H}" fill="white"/>{body}</svg>')
