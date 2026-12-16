"""Picture for the comb page, and a check of the exponent in the first moment.
Also a tiny exact check: expected number of (X, Y, cross half-edges) for small n
by the formula, against a count over random pairings."""
import math, os, random

here = os.path.dirname(os.path.realpath(__file__))


def lf(m):
    return math.lgamma(m + 1)


def ldf(m):                      # log of (m-1)!! for even m
    return lf(m) - (m/2)*math.log(2) - lf(m/2)


def expected(n):                 # partitions with no bad vertex
    k = n//2
    return math.exp(lf(n) - 2*lf(k) + n*math.log(3) + lf(k) + 2*ldf(n)
                    - ldf(3*n))


for n in (4, 8, 16, 64, 256):
    print(n, "expected number %.4g" % expected(n),
          "rate %.4f" % (math.log(expected(n))/n))
print("limit rate %.4f" % (0.5*math.log(2/3)))

random.seed(5)
from itertools import combinations
n, trials, tot = 8, 4000, 0
for _ in range(trials):
    h = [v for v in range(n) for _ in range(3)]
    random.shuffle(h)
    E = [(h[2*i], h[2*i+1]) for i in range(3*n//2)]
    for X in combinations(range(n), n//2):
        X = set(X)
        c = [0]*n
        for a, b in E:
            if (a in X) != (b in X):
                c[a] += 1
                c[b] += 1
        tot += all(t == 1 for t in c)
print("n = 8: mean over random pairings %.3f, formula %.3f"
      % (tot/trials, expected(8)))

# picture -------------------------------------------------------------------
W, H = 1000, 430
o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" '
     'font-family="Helvetica, Arial, sans-serif">' % (W, H),
     '<rect width="100%" height="100%" fill="#ffffff"/>']
G, O, D = "#a9bfd0", "#d9601a", "#1b3a57"


def line(p, q, c, w):
    o.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" '
             'stroke-width="%s" stroke-linecap="round"/>' % (*p, *q, c, w))


def dot(p, c, r=3.6):
    o.append('<circle cx="%.1f" cy="%.1f" r="%s" fill="%s"/>' % (*p, r, c))


def text(x, y, s, z=15):
    o.append('<text x="%d" y="%d" font-size="%d" fill="#222" '
             'text-anchor="middle">%s</text>' % (x, y, z, s))


def ring(cx, cy, r, k, i):
    a = 2*math.pi*i/k - math.pi/2
    return cx + r*math.cos(a), cy + r*math.sin(a)


k = 22
random.seed(11)
perm = list(range(k))
random.shuffle(perm)
A = [ring(170, 205, 62, k, i) for i in range(k)]
B = [ring(170, 205, 140, k, i) for i in range(k)]
for i in range(k):
    line(B[i], B[(i+1) % k], G, 1.6)
line(A[k-1], A[0], G, 1.6)
for i in range(k):
    line(A[i], B[perm[i]], O, 1.5)
for i in range(k-1):
    line(A[i], A[i+1], O, 3.4)
for p in A + B:
    dot(p, D)
n = 2*k
while True:
    h = [v for v in range(n) for _ in range(3)]
    random.shuffle(h)
    E = {tuple(sorted((h[2*i], h[2*i+1]))) for i in range(3*n//2)}
    if len(E) == 3*n//2 and all(a != b for a, b in E):
        break
C = [ring(500, 205, 140, n, i) for i in range(n)]
for a, b in E:
    line(C[a], C[b], G, 1.6)
for p in C:
    dot(p, D)


def tree(x, y, ang, spread, depth, L):
    if depth == 0:
        return
    for s in (-1, 1):
        a = ang + s*spread
        q = (x + L*math.cos(a), y + L*math.sin(a))
        line((x, y), q, G, 1.6)
        tree(*q, a, spread*0.62, depth-1, L*0.72)
        dot(q, D, 3)


c0 = (830, 205)
for j in range(3):
    a = 2*math.pi*j/3 - math.pi/2
    q = (c0[0] + 52*math.cos(a), c0[1] + 52*math.sin(a))
    line(c0, q, G, 1.6)
    tree(*q, a, 0.72, 3, 40)
    dot(q, D, 3)
dot(c0, O, 5)
text(170, 28, "Two rings, joined at random", 17)
text(500, 28, "Joined completely at random", 17)
text(830, 28, "The view from inside, in both", 17)
text(170, 380, "The orange tree is a comb:")
text(170, 400, "it reaches every place")
text(500, 380, "No spanning tree of a large one")
text(500, 400, "is even nearly a comb")
text(830, 380, "Around nearly every place")
text(830, 400, "both look like this")
o.append("</svg>")
open(os.path.join(here, "comb.svg"), "w").write("\n".join(o))
