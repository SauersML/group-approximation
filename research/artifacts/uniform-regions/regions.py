"""Picture for the page on uniform regions: layers of a random tree."""
import os, random
here = os.path.dirname(os.path.realpath(__file__))
W, H = 900, 520
B, O, D, G = "#dbe8f3", "#fbe3d3", "#1b3a57", "#6f8ea6"
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="100%" height="100%" fill="#ffffff"/>']


def text(x, y, s, z=15, a="middle", c="#222"):
    o.append('<text x="%d" y="%d" font-size="%d" fill="%s" text-anchor="%s">'
             '%s</text>' % (x, y, z, c, a, s))


# left: layers, thickness in levels, one level = 9 px
blocks = [(2, 1), (3, 2), (2, 1), (3, 1), (2, 22), (3, 1), (2, 2), (3, 5),
          (2, 1), (3, 1), (2, 3), (3, 2), (2, 1), (3, 1)]
u, y, x0, x1 = 9.6, 50, 40, 400
for v, t in blocks:
    o.append('<rect x="%d" y="%.1f" width="%d" height="%.1f" fill="%s"/>'
             % (x0, y, x1 - x0, t*u, B if v == 2 else O))
    if t == 22:
        mid = y + t*u/2
    y += t*u
o.append('<circle cx="220" cy="%.1f" r="84" fill="#ffffff" fill-opacity="0.65"'
         ' stroke="%s" stroke-width="2"/>' % (mid, D))
o.append('<circle cx="220" cy="%.1f" r="5" fill="%s"/>' % (mid, D))
text(220, int(mid) - 22, "all places here")
text(220, int(mid) + 30, "have four links")
text(220, 34, "Layers of random thickness", 17)
text(220, int(y) + 26, "Thick layers are rare, but not rare enough")

# right: two vertices, one per kind of layer boundary


def vert(cx, cy, up, dn, cu, cd, lab):
    o.append('<rect x="%d" y="%d" width="230" height="75" fill="%s"/>'
             % (cx-115, cy-75, cu))
    o.append('<rect x="%d" y="%d" width="230" height="75" fill="%s"/>'
             % (cx-115, cy, cd))
    for k, s in ((up, -1), (dn, 1)):
        for i in range(k):
            x = cx + (i - (k-1)/2)*56
            o.append('<line x1="%d" y1="%d" x2="%.1f" y2="%d" stroke="%s" '
                     'stroke-width="2"/>' % (cx, cy, x, cy + s*55, G))
            o.append('<circle cx="%.1f" cy="%d" r="5" fill="%s"/>'
                     % (x, cy + s*55, D))
    o.append('<circle cx="%d" cy="%d" r="7" fill="%s"/>' % (cx, cy, D))
    text(cx + 128, cy + 5, lab, 15, "start")


text(680, 34, "One place and its links", 17)
vert(615, 125, 2, 2, B, B, "4 links")
vert(615, 285, 3, 2, O, B, "5 links")
vert(615, 445, 3, 3, O, O, "6 links")
o.append("</svg>")
open(os.path.join(here, "regions.svg"), "w").write("\n".join(o))
