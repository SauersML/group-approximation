"""Finite checks for research/menger-curve-expanding-double-covering-of-itself-proof.md.   Usage: python3 double-covering-check.py
Rules on words in 0, 1 (x' is the other digit):  a(xw) = x'w,  t(xw) = x' b(w),  b(0w) = 0 c(w), b(1w) = 1 a(w),  c(0w) = 0 a(w), c(1w) = 1 t(w).
All of this can also be done by hand."""
EDGES = """
0000 0010 b
0000 1001 t
0001 0011 b
0001 0101 c
0001 1001 a
0010 1010 a
0011 0111 c
0101 1101 a
0101 1111 t
0111 1101 t
0111 1111 a
1001 1101 b
1010 1111 c
"""
FLIP = {"a": 1, "t": 1, "b": 0, "c": 0}
NEXT = {"a": ("", ""), "t": ("b", "b"), "b": ("c", "a"), "c": ("a", "t")}


def act(g, w):
    """the word g(w) and the section of g at w; "" is the identity"""
    out = ""
    for x in w:
        if g: x, g = str(int(x) ^ FLIP[g]), NEXT[g][int(x)]
        out += x
    return out, g


def section(g, h, x):
    """section of g h (h first) at the letter x, None if it is a generator or 1"""
    y, k = act(h, x)
    m = act(g, y)[1]
    return (m, k) if m and k and m != k else None


# (1.1) after four letters all sections of products of two different generators have length at most 1
pairs = {(g, h) for g in "abct" for h in "abct" if g != h}
for step in range(4): pairs = {q for g, h in pairs for x in "01" for q in [section(g, h, x)] if q}
assert not pairs
# (1.2) each generator changes one of the first three letters
assert all(act(g, format(k, "03b"))[0] != format(k, "03b") for g in "abct" for k in range(8))
# (4.1) the chain of the six tiles without the border d_b
chain = ["110", "100", "000", "001", "101", "111"]
assert all(act(g, u) == (v, "") for u, v, g in zip(chain, chain[1:], "babab"))
# (4.3) the edges, and K(3,3)
nb = {}
for l in EDGES.split("\n"):
    if l:
        u, v, g = l.split()
        assert act(g, u) == (v, "") and act(g, v) == (u, "")
        nb.setdefault(u, []).append(v); nb.setdefault(v, []).append(u)
ends = [v for v in nb if len(nb[v]) == 3]
links = set()
for u in ends:
    for v in nb[u]:
        last = u
        while len(nb[v]) == 2: last, v = v, [z for z in nb[v] if z != last][0]
        links.add((u, v))
A = ["0001", "1101", "1111"]; B = ["0101", "0111", "1001"]
assert sorted(ends) == sorted(A + B) and links == {(u, v) for u in A for v in B} | {(v, u) for u in A for v in B}
print("all checks passed:", len(nb), "words,", sum(map(len, nb.values())) // 2, "edges, K(3,3)")
