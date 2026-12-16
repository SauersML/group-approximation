# Test of the tour construction on the lamplighter group Z/2 wr Z.
# Usage: python3 fill_test.py LEVEL SEED STOPS. The detours into the boxes and the windows are not tested.
# The gap is 3 here, so a box has 8 neighbours of each type (40 in the proof), and some runs find no reserved block.
# Element = (p, j): p = bit mask of lamps, j = height. a at height j flips bit j; t moves the height.
import random, sys
from collections import Counter, defaultdict
g = 3
h = [1]
for _ in range(3): h.append(2*h[-1] + g)
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
bid = 0
maxports = Counter()

def bits(a, b): return ((1 << (b-a)) - 1) << a
def sub(c, a, b):            # all columns c + bits in [a,b)
    c &= ~bits(a, b)
    return [c | (q << a) for q in range(1 << (b-a))]

def boxmove(p, j, p2, j2, lo, hi):   # path inside a box, from the vertex next to (p,j) to the one next to (p2,j2)
    a = lo if j < lo else hi-1
    b = lo if j2 < lo else hi-1
    path = [(p, a)]; cur = p; pos = a
    diff = p ^ p2
    assert diff & ~bits(lo, hi) == 0
    def go(to):
        nonlocal pos
        while pos != to:
            pos += 1 if to > pos else -1
            path.append((cur, pos))
    for i in ([*range(lo, hi)] if a == lo else [*range(hi-1, lo-1, -1)]):
        if diff >> i & 1:
            go(i); cur ^= 1 << i; path.append((cur, pos))
    go(b)
    return [('box', v) for v in path]

def tour(m, s, c, E, top):
    """block of level m, lowest height s, coset of c. E: list of rim elements. top: side of new stops.
    returns list of (stop, arc tokens to the next stop); stop = ('old',i) or ('new',vertex)"""
    global bid
    bid += 1; me = bid
    maxports[m] = max(maxports[m], len(E))
    H = h[m]
    if m == 0:
        cols = sub(c, s, s+1)
        stops = []
        for i, e in enumerate(E):
            assert e[1] == s and e[0] in cols
            stops += [('old', i, e), ('new', None, (random.choice(cols), s))]
        out = []
        for k, st in enumerate(stops):
            nx = stops[(k+1) % len(stops)]
            toks = [('v', st[2])]
            if k == len(stops)-1:
                toks += [('v', (p, s)) for p in cols if p != st[2][0]]
            if toks[-1][1] != nx[2]: toks.append(('v', nx[2]))
            out.append((('old', st[1]) if st[0] == 'old' else ('new', st[2]), toks))
        return me, out
    k = h[m-1]; lo, hi = s+k, s+k+g; up = hi
    allc = sub(c, s, s+H)
    low = lambda p: ('L', p & ~bits(s, s+k))
    upp = lambda p: ('U', p & ~bits(up, up+k))
    box = lambda p: p & ~bits(lo, hi)
    nb = lambda y: (sorted({low(p) for p in sub(y, lo, hi)}), sorted({upp(p) for p in sub(y, lo, hi)}))
    row = lambda z: lo-1 if z[0] == 'L' else hi          # height of the row facing the box
    base = lambda z: s if z[0] == 'L' else up
    blocks = sorted({low(p) for p in allc} | {upp(p) for p in allc})
    beta = defaultdict(list)
    for i, e in enumerate(E):
        z = low(e[0]) if (e[1] == s and H > 1) else upp(e[0])
        assert e[1] in (s, s+H-1)
        beta[z].append(i)
    T = {}          # block -> its tour
    nodes = {}      # node id -> cyclic list of (block, port vertex)
    port = {}       # (block, stop key) -> node id
    used = set(beta)
    newstop = {}
    glob = []
    for z, idx in beta.items():
        T[z] = tour(m-1, base(z), z[1], [E[i] for i in idx], z[0] == 'L')
        first = True
        for st, _ in T[z][1]:
            if st[0] != 'new': continue
        rs = [n for n, (st, _) in enumerate(T[z][1]) if st[0] == 'new']
        for n in rs:
            r = T[z][1][n][0][1]
            y = box(r[0])
            L, U = nb(y)
            fr = [x for x in L+U if x not in used]
            V = [x for x in (U if top else L) if x not in used]
            if len(V) < 1 or len(fr) < 3: sys.exit("no reserved block left (the constants are too small)")
            v = random.choice(V); used.add(v)
            u1, u2 = random.sample([x for x in fr if x != v], 2); used |= {u1, u2}
            nid = ('r', z, n)
            port[z, n] = nid
            lst = [(z, r)]
            for x in (u1, v, u2):
                p = random.choice([q for q in sub(y, lo, hi) if (low(q) if x[0] == 'L' else upp(q)) == x])
                pv = (p, row(x))
                lst.append((x, pv))
                T[x] = tour(m-1, base(x), x[1], [pv], (x[0] == 'U') if x == v else (x[0] == 'L'))
                port[x, 0] = nid
                if x == v:
                    assert T[x][1][1][0][0] == 'new'
                    newstop[x, 1] = T[x][1][1][0][1]
            nodes[nid] = lst
            if first: glob.append((nid, y)); first = False
    rest = [x for x in blocks if x not in used]
    plist = defaultdict(list)     # generic block -> list of (port vertex, node id)
    taken = set()
    restset = set(rest)
    def randport(x, y):
        return (random.choice([q for q in sub(y, lo, hi) if (low(q) if x[0] == 'L' else upp(q)) == x]), row(x))
    for nid, y in glob:
        L, U = nb(y)
        free = [x for x in L+U if x in restset and x not in taken]
        if not free: sys.exit("no free block left (the constants are too small)")
        x = random.choice(free); taken.add(x)
        pv = randport(x, y)
        nodes[nid].append((x, pv)); plist[x].append((pv, nid))
    # spanning tree of small degree on the rest
    seen = {rest[0]}; stack = [rest[0]]; deg = Counter()
    while stack:
        x = stack[-1]
        found = None
        if deg[x] < 4:
            ys = sorted({box(p) for p in sub(x[1], s if x[0] == 'L' else up, (s if x[0] == 'L' else up)+k)})
            random.shuffle(ys)
            for y in ys:
                L, U = nb(y)
                c2 = [w for w in L+U if w in restset and w not in seen]
                if c2: found = (y, random.choice(c2)); break
        if not found: stack.pop(); continue
        y, w = found
        nid = ('t', x, w)
        a, b = randport(x, y), randport(w, y)
        nodes[nid] = [(x, a), (w, b)]
        plist[x].append((a, nid)); plist[w].append((b, nid))
        deg[x] += 1; deg[w] += 1; seen.add(w); stack.append(w)
    assert len(seen) == len(rest), "tree not spanning"
    for x in rest:
        T[x] = tour(m-1, base(x), x[1], [q[0] for q in plist[x]], x[0] == 'L')
        for n, (st, _) in enumerate(T[x][1]):
            if st[0] == 'old': port[x, n] = plist[x][st[1]][1]
    # contour, iterative: start at stop E[0]
    z0 = low(E[0][0]) if (E[0][1] == s and H > 1) else upp(E[0][0])
    n0 = [n for n, (st, _) in enumerate(T[z0][1]) if st == ('old', beta[z0].index(0))][0]
    toks = []; cuts = []
    sys.setrecursionlimit(100000)
    def visit(x, n):     # go once around the tour of x, starting and ending at stop number n
        arcs = T[x][1]; N = len(arcs)
        toks.append(('begin', T[x][0], m-1))
        i = n
        while True:
            toks.extend(arcs[i][1])
            i = (i+1) % N
            if i == n: break
            stop(x, i)
        toks.append(('end', T[x][0], m-1))
    def stop(x, i):
        st = T[x][1][i][0]
        if (x, i) in port:
            nid = port[x, i]; lst = nodes[nid]
            j = [q for q, (w, pv) in enumerate(lst) if w == x][0]
            cur = lst[j]
            for d in range(1, len(lst)):
                w, pv = lst[(j+d) % len(lst)]
                toks.extend(boxmove(*cur[1], *pv, lo, hi))
                kk = [q for q, (st2, _) in enumerate(T[w][1]) if (w, q) in port and port[w, q] == nid][0]
                visit(w, kk)
                cur = (w, pv)
            toks.extend(boxmove(*cur[1], *lst[j][1], lo, hi))
        elif x in beta and st[0] == 'old':
            cuts.append((len(toks), ('old', beta[x][st[1]])))
        elif (x, i) in newstop:
            cuts.append((len(toks), ('new', newstop[x, i])))
    cuts.append((0, ('old', 0)))
    visit(z0, n0)
    out = []
    for q, (pos, st) in enumerate(cuts):
        end = cuts[q+1][0] if q+1 < len(cuts) else len(toks)
        out.append((st, toks[pos:end]))
    kinds = [st[0] for st, _ in out]
    assert kinds == ['old', 'new']*len(E), kinds
    for st, a in out:            # each arc contains the complete tour of a block of level m-1
        opened = set(); ok = False
        for tk in a:
            if tk[0] == 'begin' and tk[2] == m-1: opened.add(tk[1])
            if tk[0] == 'end' and tk[2] == m-1 and tk[1] in opened: ok = True
        assert ok, "arc without complete tour"
    return me, out

m = int(sys.argv[1]) if len(sys.argv) > 1 else 1
s5 = int(sys.argv[3]) if len(sys.argv) > 3 else 1
E = []
for _ in range(s5):
    E.append((random.randrange(1 << h[m]), random.choice([0, h[m]-1])))
_, out = tour(m, 0, 0, E, True)
w = []; kind = {}
for st, a in out:
    for tk in a:
        if tk[0] in ('v', 'box'):
            if w and w[-1] == tk[1]: continue
            w.append(tk[1]); kind[tk[1]] = tk[0]
bad = 0
for (p, j), (q, i) in zip(w, w[1:]+w[:1]):
    if not ((p == q and abs(i-j) == 1) or (i == j and p ^ q == 1 << j) or (p, j) == (q, i)): bad += 1
c = Counter(w)
blocksv = [v for v in c if kind[v] == 'v']
def level0(j, m, s=0):
    if m == 0: return j == s
    k = h[m-1]
    if j < s+k: return level0(j, m-1, s)
    if j < s+k+g: return False
    return level0(j, m-1, s+k+g)
want = sum(level0(j, m) for j in range(h[m])) << h[m]
print("level", m, "height", h[m], "stops", s5, "steps", len(w), "bad steps", bad,
      "block vertices", len(blocksv), "of", want,
      "max visits block/box", max(c[v] for v in blocksv), max(c[v] for v in c if kind[v] == 'box'),
      "ports", dict(maxports))
