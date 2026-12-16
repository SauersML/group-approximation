"""Draws bracket-rule.svg and counts broken brackets in one square of order 30.

The square: K x Z_6, K = {0,...,4}. In the corner block the product is a
Latin square with unit 0 that is not a group; in all other blocks it is
x + y mod 5. Usage: python3 latin_corner_square.py OUT.svg
"""
import sys

# a loop of order 5 with unit 0 (not a group: 1*1 = 0, and 5 is odd)
C = [[0, 1, 2, 3, 4],
     [1, 0, 3, 4, 2],
     [2, 4, 0, 1, 3],
     [3, 2, 4, 0, 1],
     [4, 3, 1, 2, 0]]
m, h = 5, 6
n = m * h


def mul(u, v):
    x, i = u % m, u // m
    y, j = v % m, v // m
    z = C[x][y] if i == 0 and j == 0 else (x + y) % m
    return z + m * ((i + j) % h)


T = [[mul(u, v) for v in range(n)] for u in range(n)]
full = list(range(n))
assert all(sorted(r) == full for r in T)
assert all(sorted(T[u][v] for u in full) == full for v in full)
assert all(T[0][v] == v and T[v][0] == v for v in full)

bad = [[sum(T[T[a][b]][c] != T[a][T[b][c]] for c in full) for b in full]
       for a in full]
F = range(m)
total = sum(map(sum, bad))
print('all triples broken: %d of %d = %.4f' % (total, n**3, total / n**3))
print('F.. worst share: %.4f' % max(sum(bad[a]) / n**2 for a in F))
print('.F. worst share: %.4f' % max(
    sum(bad[a][b] for a in full) / n**2 for b in F))
print('F.F worst number of exceptions b: %d of %d' % (max(
    sum(T[T[a][b]][c] != T[a][T[b][c]] for b in full)
    for a in F for c in F), n))
print('FF. worst share: %.4f' % max(bad[a][b] / n for a in F for b in F))
print('pairs in the corner with a*b != a+b: %d' % sum(
    C[a][b] != (a + b) % m for a in F for b in F))
outside = [bad[a][b] for a in full for b in full if a >= m or b >= m]
print('outside the corner: at most %d of %d' % (max(outside), n))
print('values:', sorted({v for r in bad for v in r}))

STEPS = [(0, '#eef2f6', '0'), (1, '#8fb4d9', '2 to 4'),
         (5, '#0b3c6f', '27 or 28')]


def colour(v):
    c = STEPS[0][1]
    for lo, col, _ in STEPS:
        if v >= lo:
            c = col
    return c


s, x0, y0 = 13, 60, 62
W, H = x0 + n * s + 292, y0 + n * s + 34
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif" font-size="14" '
     'fill="#1b2733">' % (W, H),
     '<title>A Latin square with 30 rows, coloured by broken brackets</title>',
     '<rect width="%d" height="%d" fill="#ffffff"/>' % (W, H)]
for a in full:
    for b in full:
        o.append('<rect x="%d" y="%d" width="%d" height="%d" fill="%s"/>' % (
            x0 + b * s, y0 + a * s, s - 1, s - 1, colour(bad[a][b])))
o.append('<rect x="%.1f" y="%.1f" width="%d" height="%d" fill="none" '
         'stroke="#c2410c" stroke-width="2.5"/>' % (
             x0 - 1.5, y0 - 1.5, m * s + 2, m * s + 2))
o.append('<text x="%d" y="%d">the corner</text>' % (x0 - 2, y0 - 12))
o.append('<text x="%d" y="%d" text-anchor="middle">second letter b</text>' % (
    x0 + n * s / 2 + 60, y0 - 12))
o.append('<text transform="translate(%d %d) rotate(-90)" '
         'text-anchor="middle">first letter a</text>' % (
             x0 - 16, y0 + n * s / 2))
X = x0 + n * s + 26
o.append('<text x="%d" y="%d" font-weight="bold">For how many of the 30 '
         'letters c</text>' % (X, y0 + 14))
o.append('<text x="%d" y="%d" font-weight="bold">is (ab)c = a(bc) '
         'false?</text>' % (X, y0 + 33))
for k, (_, col, lab) in enumerate(STEPS):
    y = y0 + 52 + 28 * k
    o.append('<rect x="%d" y="%d" width="18" height="18" fill="%s" '
             'stroke="#9aa7b4" stroke-width="0.7"/>' % (X, y, col))
    o.append('<text x="%d" y="%d">%s</text>' % (X + 28, y + 14, lab))
lines = ['Of all brackets, %.1f percent are' % (100 * total / n**3),
         'wrong. With a larger square this',
         'share goes to 0.', '',
         'But for 12 of the 25 pairs in the',
         'corner nearly all c are wrong.', '',
         'In squares that hold a large',
         "enough piece of Brin's group 2V",
         'such pairs cannot be avoided.']
for k, l in enumerate(lines):
    o.append('<text x="%d" y="%d">%s</text>' % (X, y0 + 172 + 20 * k, l))
o.append('</svg>')
open(sys.argv[1], 'w').write('\n'.join(o) + '\n')
