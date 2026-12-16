# picture: two colours of the free group, both rare in their own windows
import os
here = os.path.dirname(os.path.abspath(__file__))
D = {"a": (1, 0), "A": (-1, 0), "b": (0, -1), "B": (0, 1)}
INV = {"a": "A", "A": "a", "b": "B", "B": "b"}
BLUE, ORANGE, DARK = "#0072B2", "#E69F00", "#222"
DEPTH, LEN, Q = 6, 118.0, 0.5
W, H = 1040, 640


def reduce(w):
    out = []
    for s in w:
        if out and out[-1] == INV[s]:
            out.pop()
        else:
            out.append(s)
    return "".join(out)


def pos(w):
    x = y = 0.0
    for i, s in enumerate(w):
        x += D[s][0] * LEN * Q ** i
        y += D[s][1] * LEN * Q ** i
    return x, y


def words():
    out, i = [""], 0
    while i < len(out):
        w = out[i]
        i += 1
        if len(w) < DEPTH:
            out += [w + s for s in D if not (w and s == INV[w[-1]])]
    return out


def colour(w):
    return BLUE if w[:1] in ("a", "A") else ORANGE


o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="%d" height="%d" fill="white"/>' % (W, H)]


def text(x, y, s, size=17, fill=DARK, weight="normal"):
    o.append('<text x="%.0f" y="%.0f" font-size="%d" fill="%s" text-anchor='
             '"middle" font-weight="%s">%s</text>' % (x, y, size, fill,
                                                      weight, s))


def panel(cx, cy, window, x0):
    for w in words():
        x, y = pos(w)
        n = len(w)
        if w:
            px, py = pos(w[:-1])
            o.append('<path d="M%.1f %.1fL%.1f %.1f" stroke="%s" '
                     'stroke-width="%.1f"/>' % (cx + px, cy + py, cx + x,
                                                cy + y, colour(w),
                                                max(0.6, 2.2 - 0.35 * n)))
    for w in words():
        x, y = pos(w)
        o.append('<circle cx="%.1f" cy="%.1f" r="%.1f" fill="%s"/>'
                 % (cx + x, cy + y, max(0.9, 4.6 - 0.8 * len(w)), colour(w)))
    counts = {}
    for f in window:
        w = reduce(f + x0)
        x, y = pos(w)
        counts[colour(w)] = counts.get(colour(w), 0) + 1
        o.append('<circle cx="%.1f" cy="%.1f" r="10" fill="none" stroke="%s" '
                 'stroke-width="3"/>' % (cx + x, cy + y, DARK))
    print(window, "from", x0, counts)


text(W / 2, 38, "Two colours, and each of them is rare", 23, weight="bold")
panel(265, 312, ["b", "bb", "bbb", "bbbb"], "BBa")
panel(775, 312, ["a", "aa", "aaa", "aaaa"], "AAb")
text(265, 578, "The window b, bb, bbb, ... never shows more than")
text(265, 602, "one blue point, wherever one stands.")
text(775, 578, "The window a, aa, aaa, ... never shows more than")
text(775, 602, "one orange point, wherever one stands.")
o.append("</svg>")
open(os.path.join(here, "two_rare_colours.svg"), "w").write("\n".join(o)
                                                            + "\n")
# check of the claim in the picture on all words up to length 5
ws = [w for w in words() if len(w) <= 5]
print(max(sum(colour(reduce("b" * k + w)) == BLUE for k in range(1, 9))
          for w in ws),
      max(sum(colour(reduce("a" * k + w)) == ORANGE for k in range(1, 9))
          for w in ws))
