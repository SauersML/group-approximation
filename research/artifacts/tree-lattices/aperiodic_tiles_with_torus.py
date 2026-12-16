"""A strongly deterministic aperiodic Wang tile set T whose square complex contains an immersed torus.
Checks: (1) any two adjacent sides determine the tile; (2) the tiles occurring in the 2-adic model of a large window are all in T
and fit; (3) the four tiles of the torus are in T, distinct, and glue as stated;
(4) in every valid 5 x 3 and 3 x 5 patch the even cells carry tiles of T again, and these fit.  Usage: python3 -I -S aperiodic_tiles_with_torus.py"""
import itertools
L = "=<>"
def lab(p, q, z): return z if (p, q) == (0, 0) else "<" if (p, q) == (1, 0) else ">" if (p, q) == (0, 1) else "="
S = [(a, b, z) for a in (0, 1) for b in (0, 1) for z in L]          # column state (a,b,x), row state (c,d,y)
def core(sign):                                                      # quadruples (C below, C above, R left, R right)
    if sign == "=":
        for a, c, x in S: yield (a, c, x), (a, 1 - c, x), (c, a, x), (c, 1 - a, x)
    elif sign == "<":
        for (a, b, x), (c, d, y) in itertools.product(S, S):
            if b == 0: yield (a, b, x), (a, b, x), (c, d, y), (c, d, y)
            elif x == lab(d, c, y): yield (a, b, x), (a, b, lab(d, 1 - c, y)), (c, d, y), (c, d, y)
    else:
        for (a, b, x), (c, d, y) in itertools.product(S, S):
            if d == 0: yield (a, b, x), (a, b, x), (c, d, y), (c, d, y)
            elif y == lab(a, b, x): yield (a, b, x), (a, b, x), (c, d, y), (c, d, lab(1 - a, b, x))
def tile(p, q, s, Cb, Ct, Rl, Rr):                                   # sides (bottom, left, top, right)
    fl = fr = fb = ft = ""
    if (p, q) == (0, 0): fl = fr = fb = ft = s
    if (p, q) == (1, 0): fl, fr = lab(Cb[0], Cb[1], Cb[2]), lab(1 - Cb[0], Cb[1], Cb[2])
    if (p, q) == (0, 1): fb, ft = lab(Rl[1], Rl[0], Rl[2]), lab(Rl[1], 1 - Rl[0], Rl[2])
    return (p, 1 - q, Cb, fb), (1 - p, q, Rl, fl), (p, q, Ct, ft), (p, q, Rr, fr)
T = {}
for p, q in itertools.product((0, 1), repeat=2):
    for s in {(1, 1): "=", (1, 0): "<", (0, 1): ">", (0, 0): L}[p, q]:
        for k in core(s): T.setdefault(tile(p, q, s, *k), []).append((p, q, s) + k)
assert all(len(v) == 1 for v in T.values())
print("tiles", len(T), "; horizontal colours", len({t[i] for t in T for i in (0, 2)}), "; vertical colours", len({t[i] for t in T for i in (1, 3)}))
for i, j in ((0, 1), (1, 2), (2, 3), (3, 0)): assert len({(t[i], t[j]) for t in T}) == len(T)
print("any two adjacent sides determine the tile: yes")
par = {}
def find(x):
    while par.setdefault(x, x) != x: x = par[x]
    return x
def join(x, y): par[find(x)] = find(y)
for b, l, t, r in T:                                                 # ends of edges: h = horizontal, v = vertical; 0 = start, 1 = end
    join(("h", b, 0), ("v", l, 0)); join(("h", b, 1), ("v", r, 0)); join(("h", t, 0), ("v", l, 1)); join(("h", t, 1), ("v", r, 1))
V = {find(x) for x in list(par)}; print("vertices of X_T:", len(V))
for b, l, t, r in T:
    for e in (("h", b), ("h", t), ("v", l), ("v", r)): join(e + (0,), e + (1,))
assert len({find(x) for x in list(par)}) == 1; print("X_T is connected: yes")
X, Y, W = 0b1011001110001011010011 * 2 ** 9 + 311, 0b1100101101110100101101 * 2 ** 9 + 97, 96
v = lambda n: (n & -n).bit_length() - 1
sg = lambda i, j: "=" if v(i) == v(j) else "<" if v(i) < v(j) else ">"
def cross(i, j, e):
    """State of the column i at height j + e/2 (e = +-1, half a cell above or below the centre of the cell)."""
    n = v(i); m = 2 ** (n + 1); J = (2 * j + e + m) // (2 * m) * m; a, b = (i - 2 ** n) // m % 2, J // m % 2
    i0 = i - 2 ** n if a == 0 else i + 2 ** n; j0 = J if b == 0 else (J - m if 2 * j + e < 2 * J else J + m)
    return a, b, sg(i0, j0)
def cell(i, j):
    sw = lambda s: {"=": "=", "<": ">", ">": "<"}[s]
    row = lambda e: (lambda c, d, z: (c, d, sw(z)))(*cross(j, i, e))
    return tile(i % 2, j % 2, sg(i, j), cross(i, j, -1), cross(i, j, 1), row(-1), row(1))
G = {(i, j): cell(X + i, Y + j) for i in range(W) for j in range(W)}
assert all(t in T for t in G.values()); assert all(G[i, j][3] == G[i + 1, j][1] for i in range(W - 1) for j in range(W)); assert all(G[i, j][2] == G[i, j + 1][0] for i in range(W) for j in range(W - 1))
print("the 2-adic model:", W, "x", W, "window is tiled by T;", len(set(G.values())), "tiles occur")
R, C1, C2 = (0, 0, ">"), (0, 0, "="), (0, 0, "<")
t1, t2 = (tile(0, 1, ">", C, C, R, R) for C in (C1, C2)); s1, s2 = (tile(0, 0, ">", C, C, R, R) for C in (C1, C2))
assert len({t1, t2, s1, s2}) == 4 and {t1, t2, s1, s2} <= set(T)
for t, s in ((t1, s1), (t2, s2)): assert t[2] == s[0] and s[2] == t[0]
assert t1[1] == t2[1] and t1[3] == t2[3] and s1[1] == s2[1] and s1[3] == s2[3]
print("torus: columns (t1,s1) and mirrored (t2,s2), glued along equal left sides and equal right sides: yes"); print("both columns' tiles occur in the window:", [sum(x == y for y in G.values()) for x in (t1, s1, t2, s2)])
print("section 3, new parities, signs, states and flags, checked in all valid patches that start at an odd-odd cell:")
D = {t: v[0] for t, v in T.items()}                       # tile -> (p,q,s,Cb,Ct,Rl,Rr)
TL = list(T)
byLB = {(t[1], t[0]): t for t in TL}
def ext(cols, rows):
    """all valid patches of size cols x rows whose lower left cell has parity (1,1)"""
    P = [{(0, 0): t} for t in TL if D[t][0] == 1 and D[t][1] == 1]
    byL, byB = {}, {}
    for t in TL: byL.setdefault(t[1], []).append(t); byB.setdefault(t[0], []).append(t)
    for i in range(1, cols): P = [{**g, (i, 0): t} for g in P for t in byL.get(g[i - 1, 0][3], ())]
    for j in range(1, rows):
        P = [{**g, (0, j): t} for g in P for t in byB.get(g[0, j - 1][2], ())]
        for i in range(1, cols):
            Q = []
            for g in P:
                t = byLB.get((g[i - 1, j][3], g[i, j - 1][2]))
                if t: g[i, j] = t; Q.append(g)
            P = Q
    return P
def new(g, i, j):
    e = D[g[i, j]]; Pp = D[g[i + 1, j]][3][0]; Qq = D[g[i, j + 1]][5][0]
    n = (Pp, Qq, e[2]) + e[3:]
    return tile(*n), n
def chk(cols, rows):
    P = ext(cols, rows); bad = 0
    for g in P:
        cs = [(i, j) for i in range(1, cols - 1, 2) for j in range(1, rows - 1, 2)]
        N = {}
        for c in cs:
            t, n = new(g, *c); N[c] = t
            if t not in T or T[t][0] != n: bad += 1
        for (i, j) in cs:
            if (i + 2, j) in N and N[i, j][3] != N[i + 2, j][1]: bad += 1
            if (i, j + 2) in N and N[i, j][2] != N[i, j + 2][0]: bad += 1
    print(cols, "x", rows, "patches", len(P), "bad", bad)
chk(5, 3); chk(3, 5)
