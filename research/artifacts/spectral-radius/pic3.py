"""Draws greedy.svg: why no target number is jumped over. A toy, not the groups of the page.

Toy: level n = 1..8 has 2*3^(n-1) relations, each worth q^n with q = 0.29. So one relation of level n (q^n)
is worth less than all relations of level n+1 together (2*3^n q^(n+1)). Go through them in order and accept
each one that does not lift the sum above the target. The picture shows, on a logarithmic scale, both sizes
and the distance to the target that is left after each level.
"""
import math
import os
D = os.path.dirname(os.path.abspath(__file__))
INK, SOFT, W, B = "#222222", "#777777", "#2468a8", "#c8681e"
q, LEV = 0.29, 8
total = sum(2 * 3 ** (n - 1) * q ** n for n in range(1, LEV + 1))
target = 0.6180 * total
s, left, acc = 0.0, [], []
for n in range(1, LEV + 1):
    a = 0
    for i in range(2 * 3 ** (n - 1)):
        if s + q ** n <= target:
            s += q ** n
            a += 1
    acc.append(a)
    left.append(target - s)
    if a < 2 * 3 ** (n - 1):          # something was rejected on this level
        assert target - s < q ** n
one = [q ** n for n in range(1, LEV + 1)]
nxt = [2 * 3 ** n * q ** (n + 1) for n in range(1, LEV + 1)]
assert all(a < b for a, b in zip(one, nxt))
print("accepted", acc, "left", left)
X0, X1, Y0, Y1 = 120, 640, 400, 80
LO, HI = -6.0, 0.5
fx = lambda n: X0 + 30 + (X1 - X0 - 60) * (n - 1) / (LEV - 1)
fy = lambda v: Y0 - (Y0 - Y1) * (math.log10(v) - LO) / (HI - LO)
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 500" font-family="Helvetica, Arial, sans-serif" role="img" aria-labelledby="t d">',
     '<title id="t">One relation is always worth less than the whole next level</title>',
     '<desc id="d">Logarithmic chart over eight levels. The blue line, all relations of the next level together, stays above the orange line, one relation of this level. Black dots, the distance to the target that is left, start high and fall below the orange line as soon as a relation is rejected.</desc>',
     '<rect width="900" height="500" fill="#ffffff"/>']


def text(x, y, t, size=14, fill=INK, anchor="start", w="normal"):
    o.append(f'<text x="{x:.0f}" y="{y:.0f}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" font-weight="{w}">{t}</text>')


text(40, 38, "One relation is always worth less than the whole next level", 18, INK, "start", "bold")
for e in range(-6, 1):
    y = fy(10.0 ** e)
    o.append(f'<line x1="{X0}" x2="{X1}" y1="{y:.1f}" y2="{y:.1f}" stroke="#e6e6e6"/>')
    lab = "1" if e == 0 else "0." + "0" * (-e - 1) + "1"
    text(X0 - 10, y + 5, lab, 12, SOFT, "end")
for v, c in ((nxt, W), (one, B)):
    p = "M" + " L".join(f"{fx(n + 1):.1f} {fy(x):.1f}" for n, x in enumerate(v))
    o.append(f'<path d="{p}" fill="none" stroke="{c}" stroke-width="2.5"/>')
for n, x in enumerate(left):
    o.append(f'<circle cx="{fx(n + 1):.1f}" cy="{fy(x):.1f}" r="5.5" fill="{INK}" stroke="#ffffff" stroke-width="1.5"/>')
for n in range(1, LEV + 1):
    text(fx(n), Y0 + 24, str(n), 13, SOFT, "middle")
text((X0 + X1) / 2, Y0 + 46, "level (length of the relation)", 13, SOFT, "middle")
text(X1 + 8, fy(nxt[-1]) + 5, "all relations of the next level", 14, W, "start", "bold")
text(X1 + 8, fy(one[-1]) - 2, "one relation of this level", 14, B, "start", "bold")
text(X1 + 8, fy(left[-1]) + 14, "what is left to the target", 14, INK, "start", "bold")
text(40, 482, "A toy with invented numbers. Accept each relation unless it goes past the target: then what is left tends to 0.", 13, SOFT)
o.append("</svg>")
open(D + "/greedy.svg", "w").write("\n".join(o) + "\n")
