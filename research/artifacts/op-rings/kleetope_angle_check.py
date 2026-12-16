# Random convex realizations of K^m(octahedron): test Lemma 1, Lemma 2 and the
# growth of the sum of ranks. Pure Python, small.
import random, math, sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
sub = lambda a, b: (a[0]-b[0], a[1]-b[1], a[2]-b[2])
dot = lambda a, b: a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
cross = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
norm = lambda a: math.sqrt(dot(a, a))
def ang(p, q, r):  # angle at q
    a, b = sub(p, q), sub(r, q)
    return math.atan2(norm(cross(a, b)), dot(a, b))
V = [(1, 0, 0), (-1, 0, 0), (0, 1.1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -.9)]
F = []
for a in (0, 1):
    for b in (2, 3):
        for c in (4, 5):
            t = (a, b, c)
            n = cross(sub(V[b], V[a]), sub(V[c], V[a]))
            F.append(t if dot(n, V[a]) > 0 else (a, c, b))
M = 5
edge = {}
def setf(t):
    for i in range(3):
        edge[(t[i], t[(i+1) % 3])] = t
for t in F: setf(t)
node = {}  # triangle -> (apex, children)
def plane(t):
    n = cross(sub(V[t[1]], V[t[0]]), sub(V[t[2]], V[t[0]]))
    l = norm(n); n = (n[0]/l, n[1]/l, n[2]/l)
    return n, dot(n, V[t[0]])
stage = [F]
for m in range(M):
    new = []
    for t in stage[-1]:
        w = [random.random()**random.choice([1, 3]) + 1e-3 for _ in range(3)]
        s = sum(w); w = [x/s for x in w]
        p = tuple(sum(w[i]*V[t[i]][j] for i in range(3)) for j in range(3))
        n, _ = plane(t)
        top = 1.0
        for i in range(3):
            o = edge[(t[(i+1) % 3], t[i])]
            n2, d2 = plane(o)
            g, r = d2-dot(n2, p), dot(n2, n)
            if r > 1e-12: top = min(top, g/r)
        h = top*random.uniform(.05, .95)
        V.append(tuple(p[j]+h*n[j] for j in range(3)))
        y = len(V)-1
        ch = [(t[0], t[1], y), (t[1], t[2], y), (t[2], t[0], y)]
        for c in ch: setf(c)
        node[t] = (y, ch)
        new += ch
    stage.append(new)
last = stage[-1]
total = [0.0]*len(V)
for t in last:
    for i in range(3):
        total[t[i]] += ang(V[t[i-1]], V[t[i]], V[t[(i+1) % 3]])
curv = [2*math.pi-x for x in total]
bad = 0
for (a, b), t in edge.items():
    if (b, a) in edge and t in set(last[:0]): bad += 1
print('vertices', len(V), 'smallest curvature', min(curv), 'sum/4pi', sum(curv)/4/math.pi)
kap = {}
def k(t):
    if t not in node: return 0.0
    if t not in kap:
        y, ch = node[t]
        kap[t] = curv[y]+sum(k(c) for c in ch)
    return kap[t]
L = lambda a, b: norm(sub(V[a], V[b]))
worst = 9; n1 = 0; small = 0; caseA = 0; viol = 0; caseB = 0; grow = 0
for st in stage[:-1]:
    for t in st:
        y, ch = node[t]; n1 += 1
        s = sum(ang(V[t[i]], V[y], V[t[(i+1) % 3]]) for i in range(3))
        worst = min(worst, s-2*math.pi+k(t))
        if k(t) <= math.pi/6:
            small += 1
            for i in range(3):
                x, b, c = t[i], t[(i+1) % 3], t[(i+2) % 3]
                if L(b, c) <= min(L(x, b), L(x, c)):
                    old = sorted((L(b, c), L(x, b), L(x, c)))
                    nw = sorted((L(b, c), L(y, b), L(y, c)))
                    if min(L(y, b), L(y, c)) >= L(b, c):
                        caseA += 1
                        if not (L(y, b) < L(x, b) and L(y, c) < L(x, c)): viol += 1
                    else: caseB += 1
                    if not (nw[0] <= old[0] and nw[1] <= old[1] and nw[0]+nw[1] < old[0]+old[1]): grow += 1
print('triangles', n1, 'smallest slack in Lemma 1', worst)
print('small curvature', small, 'case A', caseA, 'violations', viol, 'case B', caseB, 'rank failures', grow)
