"""Exact check of the identities in `simple-titz-witzel-groups-contain-f2-x-f2-proof`, items 2 and 3. Run: python3 -S f2f2_check.py (under 1 s)
Every element of a group that is simply transitive on a product of two trees is uniquely H.V with H, V reduced words in the horizontal and
vertical generators. push() moves vertical letters to the right of horizontal ones with the square relations. Capital letter = inverse."""
def group(relators, H, involutions):
    I = (lambda c: c) if involutions else str.swapcase; M = {}
    for h1, v1, h2, v2 in relators:                       # h1 v1 h2 v2 = 1, its cyclic conjugate and their inverses
        for k, w in (((v1, h2), (I(h1), I(v2))), ((v2, h1), (I(h2), I(v1))), ((I(v2), I(h2)), (h1, v1)), ((I(v1), I(h1)), (h2, v2))):
            assert M.setdefault(k, w) == w, "squares do not fit"
    def red(w):
        o = []
        for c in w:
            if o and o[-1] == I(c): o.pop()
            else: o.append(c)
        return "".join(o)
    def nf(w):
        h, v = "", ""
        for c in w:
            if c not in H: v = red(v + c); continue
            u = list(v)
            for i in reversed(range(len(u))): c, u[i] = M[u[i], c]
            h, v = red(h + c), red(u)
        return h, v
    return M, nf, lambda w: "".join(map(I, reversed(w)))
def commute(nf, inv, A, B): return all(nf(u + w + inv(u) + inv(w)) == ("", "") for u in A for w in B)
R = ("axax", "ayay", "azbz", "bxbx", "bycy", "cxcz"); M, nf, inv = group(R, "abc", True); assert len(M) == 9
eq = lambda s: len({nf(w) for w in s.replace(" ", "").split("=")}) == 1
P, Q = "xzxz", "yxzxzy"
assert all(map(eq, ("ax=xa","ay=ya","az=zb","bx=xb","bz=za","by=yc","cy=yb","cx=zc","cz=xc", f"a{P}={P}a", f"b{P}={P}b", f"c{P}={inv(P)}c", f"a{Q}={Q}a", f"b{Q}={inv(Q)}b", f"c{Q}={Q}c")))
assert commute(nf, inv, ("abab", "acac"), (P, Q)) and not commute(nf, inv, ("abab",), ("acac",)) and not commute(nf, inv, (P,), (Q,))
assert not eq(f"c{P}={P}c") and not eq("ab=ba")           # the test can fail
J = ("axay", "aXbY", "aYBX", "bxBY"); M, nf, inv = group(J, "abAB", False); assert len(M) == 16
table = """xa=AY xb=aY xA=bY xB=By ya=AX yb=bx yA=BX yB=aX Xa=by Xb=Ay XA=ay XB=BY Ya=Bx Yb=bX YA=ax YB=Ax
xaa=ABx xAB=bAx xbA=aax yaa=Aby yAb=BAy yBA=aay xabab=Abbbx xAbbb=bbAbx xbbAb=ababx yabab=AAAAy yAAAA=BaBay yBaBa=ababy""".split()
assert all(map(eq, table)), [s for s in table if not eq(s)]
assert commute(nf, inv, ("aa", "abab"), ("xxx", "yyy")) and not commute(nf, inv, ("aa",), ("abab",)) and not commute(nf, inv, ("xxx",), ("yyy",))
assert not commute(nf, inv, ("aa",), ("xx",)) and not commute(nf, inv, ("a",), ("xxx",))
print("all identities of items 2 and 3 hold; the control identities fail as they should")
