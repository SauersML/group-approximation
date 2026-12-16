"""Reidemeister-Schreier, transversal {1, g_1}, from Proposition 4.3 to Corollary 4.4 of arXiv:2509.05054v2, compared with the printed list.
Usage: python3 -I -S titz_witzel_cor44_check.py non-rf.tex"""
import re, sys
tex = open(sys.argv[1], encoding="utf8").read()
def block(mark, x):
    c = tex[tex.index(mark):]; c = c[c.index(r"\begin{align*}"):c.index(r"\end{align*}")]; out = []
    for s in re.split(r"[,&]|\\\\", c):   # commas are missing in places
        w = []
        for a, b, e in re.findall(x + r"_(?:\{(\d+)\}|(\d))\s*(?:\^\{?(-1|2)\}?)?", s): w += [(int(a or b), -1 if e == "-1" else 1)] * (2 if e == "2" else 1)
        if w: out.append(w)
    return out
P = block(r"presented by generators $g_1,\ldots,g_{15}$", "g"); C = block(r"presented by generators $h_2,\ldots,h_{15}$", "h")
two = [r for r in P if len(r) == 2]; four = [r for r in P if len(r) == 4]
inv = {}
for (a, _), (b, _) in two: inv[a], inv[b] = b, a
# g_1 g_i = h_i and g_i g_1 = (g_1 g_{i'})^-1 = h_{i'}^-1 where g_{i'} = g_i^-1; h_1 = 1
def rs(r, start):
    out = []; side = start
    for i, _ in r:
        out.append((i, 1) if side else (inv[i], -1)); side ^= 1
    return tuple(x for x in out if x[0] != 1)
def norm(w): return min(w[i:] + w[:i] for i in range(len(w)))
mine = [norm(rs(r, s)) for r in four for s in (1, 0)]                 # s = 0: the relator r; s = 1: its conjugate g_1 r g_1^-1
printed = [norm(tuple(w)) for w in C]
print(len(two), "relations of length 2,", len(four), "of length 4,", len(inv), "generators; Reidemeister-Schreier gives", len(mine), "relators,", len(set(mine)), "distinct")
print("printed but not obtained:", set(printed) - set(mine)); print("obtained but not printed:", set(mine) - set(printed)); print("printed twice:", {w for w in printed if printed.count(w) > 1})
