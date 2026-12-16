# Draws a honeycomb floor with holes, three times: python3 holes_in_the_floor_picture.py OUT.svg
# many holes (flat), a dotted line of holes (folded like a book), one tile of the line put back (flat).
import math
import random
import sys

R3 = math.sqrt(3)
BLUE, ORANGE = (150, 186, 220), (222, 120, 84)
SCALE, TURN, SLANT = 14, math.radians(-24), math.radians(52)
# centres are (1.5*i, R3/2*j) with i + j odd; the line of edges is y = 0, the tiles on it have j = 0
TILES = [(i, j) for i in range(-7, 8) for j in range(-9, 10) if (i+j) % 2 and abs(1.5*i) < 10.6]
LINE = {t for t in TILES if t[1] == 0}


def place(x, y, fold):  # both half floors rise by the angle fold
    return x, y*math.cos(fold), abs(y)*math.sin(fold)


def view(p):
    x = p[0]*math.cos(TURN)-p[1]*math.sin(TURN)
    y = p[0]*math.sin(TURN)+p[1]*math.cos(TURN)
    return x, y*math.sin(SLANT)+p[2]*math.cos(SLANT), -y*math.cos(SLANT)+p[2]*math.sin(SLANT)


def colour(j, fold, base):
    s = 0 if j == 0 else math.copysign(1, j)
    n = (0, -s*math.sin(fold), math.cos(fold))
    k = .5+.5*abs(n[1]*-.5+n[2]*.86)
    return "#%02x%02x%02x" % tuple(min(255, int(c*k*1.08)) for c in base)


def panel(missing, fold, back, left):
    tiles = []
    for i, j in TILES:
        if (i, j) in missing:
            continue
        x, y = 1.5*i, R3/2*j
        c = [view(place(x+math.cos(math.pi/3*k), y+math.sin(math.pi/3*k), fold)) for k in range(6)]
        tiles.append((sum(p[2] for p in c), c, colour(j, fold, ORANGE if (i, j) == back else BLUE)))
    return ['<polygon points="%s" fill="%s"/>'
            % (" ".join("%.1f,%.1f" % (left+190+SCALE*p[0], 190-SCALE*p[1]) for p in c), col)
            for _, c, col in sorted(tiles, key=lambda t: t[0])]


random.seed(5)
inner = [t for t in TILES if abs(t[0]) < 6 and abs(t[1]) < 7]
many = set(random.sample(inner, 24))
back = (1, 0)
W, H = 1180, 440
out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d">' % (W, H),
       '<style>polygon{stroke:#26313d;stroke-width:1;stroke-linejoin:round}',
       'text{font:20px Helvetica,Arial,sans-serif;text-anchor:middle;fill:#222}</style>',
       '<rect width="%d" height="%d" fill="#fff"/>' % (W, H)]
for k, (missing, fold, tile, text) in enumerate([
        (many, 0, None, "many holes|locked"), (LINE, math.radians(32), None, "a dotted line of holes|folds"),
        (LINE-{back}, 0, back, "one tile put back|locked")]):
    out += panel(missing, fold, tile, 10+395*k)
    for m, line in enumerate(text.split("|")):
        out.append('<text x="%d" y="%d">%s</text>' % (200+395*k, 388+26*m, line))
with open(sys.argv[1], "w") as f:
    f.write("\n".join(out+["</svg>"])+"\n")
