# Honeycomb floor of rigid hexagons with some tiles taken out. A check, not a part of any proof.
# A tile is named by (p, q), its centre is p*(sqrt3, 0) + q*(sqrt3/2, 3/2).
# Clusters: three tiles that are all there around a corner are flat together.
# Chains: two missing tiles are linked if their centres have the distance sqrt3 or 3.
import itertools
import random
import sys

NEAR = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]             # in order around the tile
FAR = [(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]            # FAR[i] = NEAR[i] + NEAR[i+1]
add = lambda a, b: (a[0]+b[0], a[1]+b[1])
size = lambda a: max(abs(a[0]), abs(a[1]), abs(a[0]+a[1]))              # steps from the middle tile


def clusters(missing, n):
    """classes of the tiles that are there, in a window of n steps; tiles outside the window are all there"""
    top = {t: t for t in WINDOW[n] if t not in missing}

    def root(t):
        while top[t] != t:
            top[t] = top[top[t]]
            t = top[t]
        return t
    for t in list(top):
        for i in range(6):
            a, b = add(t, NEAR[i]), add(t, NEAR[(i+1) % 6])
            if a in top and b in top:
                top[root(a)] = root(t)
                top[root(b)] = root(t)
    return {t: root(t) for t in top}


def merged(missing, n):
    """join also two flat pieces that have two common edges on different lines; repeat"""
    c = clusters(missing, n)
    while True:
        lines = {}
        for t in c:
            for i in range(3):
                a = add(t, NEAR[i])
                if a in c and c[a] != c[t]:
                    m = add(t, a)                                       # twice the midpoint of the common edge
                    d = add(FAR[(i+1) % 6], (0, 0))                     # direction of this edge (that of a long link)
                    line = (i, m[0]*d[1]-m[1]*d[0])
                    lines.setdefault(frozenset((c[t], c[a])), set()).add(line)
        two = [p for p, l in lines.items() if len(l) > 1]
        if not two:
            return c
        x, y = two[0]
        c = {t: (x if r == y else r) for t, r in c.items()}


def enclosed(missing, t):
    """is there a closed chain that goes around the tile t an odd number of times?"""
    # ray from t: a little to the side of the direction (1, 0), so that it meets no centre
    def crosses(a, b):
        ya, yb = a[1]-t[1], b[1]-t[1]
        if (ya > 0) == (yb > 0):                                        # the ray runs just above the row of t
            return 0
        s = (1e-6-ya)/(yb-ya)
        return int((a[0]-t[0])+s*(b[0]-a[0])+1e-9 > 0)
    seen = {}
    for start in missing:
        if start in seen:
            continue
        seen[start] = 0
        todo = [start]
        while todo:
            a = todo.pop()
            for v in NEAR+FAR:
                b = add(a, v)
                if b in missing:
                    p = seen[a] ^ crosses(a, b)
                    if b not in seen:
                        seen[b] = p
                        todo.append(b)
                    elif seen[b] != p:
                        return True
    return False


WINDOW = {n: [(p, q) for p in range(-n, n+1) for q in range(-n, n+1) if size((p, q)) <= n] for n in (7, 9)}
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)

# 1. two tiles are in different clusters exactly if a chain of missing tiles separates them
pairs = apart = 0
for _ in range(150):
    share = random.choice([.15, .3, .4, .5])
    missing = {t for t in WINDOW[7] if size(t) <= 5 and random.random() < share}
    c = clusters(missing, 7)
    main = c[(7, 0)]
    for t in c:
        assert (c[t] != main) == enclosed(missing, t), (missing, t)
        pairs += 1
        apart += c[t] != main
print("1. 150 random floors, %d tiles, %d not in the main cluster, each of them and no other enclosed by a chain" % (pairs, apart))


# 2. few missing tiles: which sets loosen something?
def shape(s):  # the same set up to motions of the honeycomb
    turn = lambda t: (-t[1], t[0]+t[1])
    best = None
    for flip in (0, 1):
        u = [(t[1], t[0]) if flip else t for t in s]
        for _ in range(6):
            u = [turn(t) for t in u]
            m = min(u)
            w = tuple(sorted((t[0]-m[0], t[1]-m[1]) for t in u))
            best = w if best is None or w < best else best
    return best


linked = {1: {((0, 0),)}}                                               # sets that hang together by links
for k in range(2, 6):
    linked[k] = {shape(s+(add(t, v),)) for s in linked[k-1] for t in s for v in NEAR+FAR if add(t, v) not in s}


def loose(s):
    m = (round(sum(t[0] for t in s)/len(s)), round(sum(t[1] for t in s)/len(s)))
    s = {add(t, (-m[0], -m[1])) for t in s}
    c = merged(s, 9)
    return [t for t in c if c[t] != c[(9, 0)]]


def ring(s):
    """is some tile that is there enclosed by a closed chain? if so, also one next to a missing tile"""
    s = set(s)
    return any(enclosed(s, t) for t in {add(a, v) for a in s for v in NEAR}-s)


rings = {k: [s for s in linked[k] if ring(s)] for k in range(1, 6)}
print("2. sets of 1 to 5 missing tiles that hang together: %s shapes, with a tile inside: %s"
      % ([len(linked[k]) for k in range(1, 6)], [len(rings[k]) for k in range(1, 6)]))
for k in (3, 4):
    for s in rings[k]:
        print("   %d tiles around something: %s, loose tiles: %d" % (k, s, len(loose(s))))
extra = [t for s in rings[3] for t in itertools.product(range(-6, 10), repeat=2) if t not in s and loose(s+(t,))]
print("   the ring of three and any fourth tile nearby: %d loosen something" % len(extra))
five = [(s, len(loose(s))) for s in rings[5] if loose(s)]
print("3. 5 missing tiles that hang together, and something is loose: (tiles, number of loose tiles)", five)
