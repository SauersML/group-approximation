# picture: Condorcet's circle on an endless street
import os
here = os.path.dirname(os.path.abspath(__file__))
C = {"a": "#0072B2", "b": "#E69F00", "c": "#009E73"}
R = ["abc", "bca", "cab"]
W, H = 1040, 520
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="%d" height="%d" fill="white"/>' % (W, H)]


def text(x, y, s, size=17, fill="#222", anchor="middle", weight="normal"):
    o.append('<text x="%.0f" y="%.0f" font-size="%d" fill="%s" text-anchor='
             '"%s" font-weight="%s">%s</text>' % (x, y, size, fill, anchor,
                                                  weight, s))


text(W / 2, 38, "One step along the street turns a into b, b into c, c into a",
     23, weight="bold")


def street(y, shift, label):
    text(20, y + 58, label, 16, anchor="start")
    for k in range(9):
        x = 190 + 90 * k
        r = R[(k + shift) % 3]
        for i, ch in enumerate(r):
            o.append('<rect x="%d" y="%d" width="44" height="30" rx="4" '
                     'fill="%s"/>' % (x - 22, y + 34 * i, C[ch]))
            text(x, y + 34 * i + 21, ch, 18, "white", weight="bold")
    for x in (150, 960):
        text(x, y + 60, "...", 26, "#888")
    o.append('<path d="M150 %dH970" stroke="#888" stroke-width="2"/>'
             % (y + 112))


street(66, 0, "the voters")
street(222, 1, "one step later")
x0 = 210
for i, (p, q) in enumerate(["ab", "bc", "ca"]):
    x = x0 + 300 * i
    for dx, ch in ((0, p), (150, q)):
        o.append('<circle cx="%d" cy="400" r="21" fill="%s"/>' % (x + dx,
                                                                  C[ch]))
        text(x + dx, 407, ch, 20, "white", weight="bold")
    o.append('<path d="M%d 400H%d" stroke="#444" stroke-width="3"/>'
             % (x + 27, x + 112))
    o.append('<path d="M%d 392L%d 400L%d 408Z" fill="#444"/>'
             % (x + 110, x + 124, x + 110))
    text(x + 74, 386, "2 of 3", 15)
text(W / 2, 462, "Each house ranks three options, the best one on top. Two of "
     "every three houses put a before b,")
text(W / 2, 486, "two of three b before c, two of three c before a. "
     "Who treats all houses and all options alike cannot choose.")
o.append("</svg>")
open(os.path.join(here, "street.svg"), "w").write("\n".join(o) + "\n")
