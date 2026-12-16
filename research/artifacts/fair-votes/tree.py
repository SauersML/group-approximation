# draws the picture "few or almost all" on the free group with generators a, b
import os
here = os.path.dirname(os.path.abspath(__file__))
D = {"a": (1, 0), "A": (-1, 0), "b": (0, -1), "B": (0, 1)}
INV = {"a": "A", "A": "a", "b": "B", "B": "b"}
BLUE, ORANGE, GREEN, PURPLE, GREY = \
    "#0072B2", "#E69F00", "#009E73", "#CC79A7", "#b8b8b8"
DEPTH, LEN, Q = 6, 112.0, 0.5


def words():
    out = [("", 0.0, 0.0, None)]
    i = 0
    while i < len(out):
        w, x, y, _ = out[i]
        i += 1
        if len(w) == DEPTH:
            continue
        for s, (dx, dy) in D.items():
            if w and s == INV[w[-1]]:
                continue
            l = LEN * Q ** len(w)
            out.append((w + s, x + l * dx, y + l * dy, (x, y)))
    return out


W = words()


def panel(cx, cy, colour):
    lines, dots = [], []
    for w, x, y, p in W:
        c = colour(w)
        n = len(w)
        if p:
            lines.append((n, c, '<path d="M%.1f %.1fL%.1f %.1f" stroke="%s" '
                          'stroke-width="%.1f"/>' % (cx + p[0], cy + p[1],
                                                     cx + x, cy + y, c,
                                                     max(0.7, 2.6 - 0.4 * n))))
        r = max(0.9, 5.0 - 0.9 * n)
        dots.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="%s"/>'
                    % (cx + x, cy + y, r, c))
    return [t[2] for t in lines] + dots


def left(w):
    for pre, c in (("a", BLUE), ("ba", ORANGE), ("Ba", GREEN),
                   ("bba", PURPLE)):
        if w.startswith(pre):
            return c
    return GREY


def right(w):
    return GREY if w.startswith("A") else BLUE


def text(x, y, s, size=17, fill="#222", anchor="middle", weight="normal"):
    return ('<text x="%d" y="%d" font-size="%d" fill="%s" text-anchor="%s" '
            'font-weight="%s">%s</text>' % (x, y, size, fill, anchor,
                                            weight, s))


o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1040 640" '
     'font-family="Helvetica, Arial, sans-serif">',
     '<rect width="1040" height="640" fill="white"/>',
     text(520, 38, "The same yes-voters: hardly anybody, or almost everybody?",
          23, weight="bold")]
o += panel(265, 312, left)
o += panel(775, 312, right)
inv = '<tspan font-size="12" dy="-6">-1</tspan><tspan dy="6">%s</tspan>'
o += [text(472, 262, "A", 19, BLUE, weight="bold"),
      text(385, 172, "bA", 19, ORANGE, weight="bold"),
      text(388, 462, "b" + inv % "A", 19, GREEN, weight="bold"),
      text(330, 104, "bbA", 16, PURPLE, weight="bold"),
      text(935, 172, "a" + inv % "A", 19, BLUE, weight="bold")]
o += [text(265, 570, "The yes-voters A stand on the branch to the right."),
      text(265, 594, "Moved by b again and again, they never meet"),
      text(265, 618, "their old places: room for any number of copies."),
      text(775, 570, "Moved back by one step a, they fill everything"),
      text(775, 594, "except one branch. Copies of this set can miss"),
      text(775, 618, "branches that never meet: almost everybody.")]
o.append("</svg>")
open(os.path.join(here, "few_or_all.svg"), "w").write("\n".join(o) + "\n")
print(len(W), "points")
