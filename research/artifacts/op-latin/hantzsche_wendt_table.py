"""Exact check of the 12-entry table in the Hantzsche-Wendt group.
An element is (signs, twice the translation), acting on R^3 by
v -> signs*v + translation."""
from collections import Counter

def mul(g, h):
    A, a = g
    B, b = h
    return (tuple(A[i]*B[i] for i in range(3)),
            tuple(a[i] + A[i]*b[i] for i in range(3)))

def inv(g):
    A, a = g
    return (A, tuple(-A[i]*a[i] for i in range(3)))

def w(*L):
    r = e
    for g in L:
        r = mul(r, g)
    return r

e = ((1, 1, 1), (0, 0, 0))
x = ((1, -1, -1), (1, 1, 0))
y = ((-1, 1, -1), (0, 1, 1))
X, Y = inv(x), inv(y)
assert w(x, x, y, x, x) == y and w(y, y, x, y, y) == x

rows = [e, w(X, Y), x, y]
cols = [e, w(y, x), x, w(Y, x, x)]
yx, y2x, xx, k = w(y, x), w(y, y, x), w(x, x), w(X, Y)
new = [[x, e, yx, None], [e, y2x, None, k],
       [k, None, x, xx], [None, yx, xx, y2x]]
old = [[mul(r, c) if new[i][j] else None for j, c in enumerate(cols)]
       for i, r in enumerate(rows)]
cells = [(i, j) for i in range(4) for j in range(4) if new[i][j]]
assert len(set(rows)) == 4 and len(set(cols)) == 4 and len(cells) == 12
assert Counter((i, old[i][j]) for i, j in cells) == \
       Counter((i, new[i][j]) for i, j in cells)
assert Counter((j, old[i][j]) for i, j in cells) == \
       Counter((j, new[i][j]) for i, j in cells)
print('changed cells:', sum(old[i][j] != new[i][j] for i, j in cells), 'of 12')

# XOR against addition: the pair identity for three bits
for p in (0, 1):
    for q in (0, 1):
        for r in (0, 1):
            assert p*q*r + (1-p)*(1-q)*(1-r) == 1-p-q-r+p*q+q*r+p*r
print('all checks passed')
