# Draws folded grids of parallelograms with the formula of Theorem 2: python3 folding_grids_picture.py OUTDIR
# finite-pieces-fold-the-whole-does-not.svg: pieces of the locked pattern, each folded as far as it goes.
# folding-grid-three-stages.svg: one grid, flat, half folded, and at its stop.
import math
import sys

BLUE, ORANGE = (150, 186, 220), (222, 120, 84)
rad = math.radians


def surface(gamma, rows, cols, g2, side):
    """corners of the grid: columns at +-gamma, row i at -rows[i], zigzag folded to +-g2 (degrees);
    row i tilts to side**i: with side = 1 the grid does not meet itself before the stop"""
    g, h = rad(gamma), rad(g2)
    a = []
    for i, t in enumerate(rows):
        t = rad(t)
        z2 = (1-math.sin(g)**2/math.sin(h)**2)*(1-math.cos(t)**2/math.cos(h)**2)
        a.append((math.cos(t)*math.cos(g)/math.cos(h), -math.sin(t)*math.sin(g)/math.sin(h),
                  side**i*math.sqrt(max(z2, 0))))
    b = [(math.cos(h), (-1)**j*math.sin(h), 0) for j in range(cols)]
    V, p = {}, (0, 0, 0)
    for i in range(len(a)+1):
        q = p
        for j in range(cols+1):
            V[i, j] = q
            if j < cols:
                q = tuple(q[k]+b[j][k] for k in range(3))
        if i < len(a):
            p = tuple(p[k]+a[i][k] for k in range(3))
    return V


def view(p, turn, slant):  # turn the paper, then look at it from above at a slant
    u, t = rad(turn), rad(slant)
    x, y = p[0]*math.cos(u)-p[1]*math.sin(u), p[0]*math.sin(u)+p[1]*math.cos(u)
    return x, y*math.sin(t)+p[2]*math.cos(t), -y*math.cos(t)+p[2]*math.sin(t)


def colour(n, base):
    k = .45+.6*abs(n[0]*.35-n[1]*.45+n[2]*.82)
    return "#%02x%02x%02x" % tuple(min(255, int(c*k)) for c in base)


def picture(name, panels, gamma, cols, orange, side, scale, turn, slant, gap):
    drawn, height = [], 0
    for rows, g2, text in panels:
        V = surface(gamma, rows, cols, g2, side)
        P = {k: view(p, turn, slant) for k, p in V.items()}
        xs, ys = [p[0] for p in P.values()], [p[1] for p in P.values()]
        height = max(height, scale*(max(ys)-min(ys)))
        drawn.append((rows, V, P, min(xs), max(xs), (min(ys)+max(ys))/2, text))
    H, x, o = height+110, gap/2, []
    for rows, V, P, x0, x1, ym, text in drawn:
        w = max(scale*(x1-x0), 150)
        left, tiles = x+(w-scale*(x1-x0))/2, []
        for i in range(len(rows)):
            for j in range(cols):
                c = [(i, j), (i+1, j), (i+1, j+1), (i, j+1)]
                e, f = [[V[k][m]-V[c[0]][m] for m in range(3)] for k in (c[1], c[3])]
                n = (e[1]*f[2]-e[2]*f[1], e[2]*f[0]-e[0]*f[2], e[0]*f[1]-e[1]*f[0])
                l = math.sqrt(sum(t*t for t in n))
                col = colour([t/l for t in n], ORANGE if orange(i, len(rows)) else BLUE)
                tiles.append((sum(P[k][2] for k in c)/4, c, col))
        for _, c, col in sorted(tiles, key=lambda t: t[0]):
            pts = " ".join("%.1f,%.1f" % (left+scale*(P[k][0]-x0), 20+height/2-scale*(P[k][1]-ym)) for k in c)
            o.append('<polygon points="%s" fill="%s"/>' % (pts, col))
        for k, line in enumerate(text.split("|")):
            o.append('<text x="%.0f" y="%.0f">%s</text>' % (x+w/2, H-50+26*k, line))
        x += w+gap
    W = x-gap/2
    head = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %.0f %.0f">' % (W, H),
            '<style>polygon{stroke:#26313d;stroke-width:1;stroke-linejoin:round}',
            'text{font:20px Helvetica,Arial,sans-serif;text-anchor:middle;fill:#222}</style>',
            '<rect width="%.0f" height="%.0f" fill="#fff"/>' % (W, H)]
    with open(name, "w") as h:
        h.write("\n".join(head+o+["</svg>"])+"\n")


def piece(m):
    return [45+45/(1+abs(i)) for i in range(-m, m+1)]


out = sys.argv[1]+"/"
picture(out+"finite-pieces-fold-the-whole-does-not.svg",
        [(piece(m), 45+45/(1+m), "%d rows|fold up to %g°" % (2*m+1, 45+45/(1+m))) for m in (1, 3, 8)]
        + [(piece(8), 45.0001, "all rows|locked at 45°")],
        45, 8, lambda i, n: i == n//2, 1, 30, -28, 56, 60)
R = [90, 68, 108, 50, 116, 80]
picture(out+"folding-grid-three-stages.svg",
        [(R, 35.0001, "flat|35°"), (R, 43, "half folded|43°"), (R, 50, "stop|50°")],
        35, 10, lambda i, n: i == 3, -1, 40, -14, 52, 70)
