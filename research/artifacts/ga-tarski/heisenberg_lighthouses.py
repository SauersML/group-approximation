# Heisenberg group: (x,y,z)(x',y',z') = (x+x', y+y', z+z'+x*y'); generators a=(1,0,0), b=(0,1,0)
R = 26
dist = {(0, 0, 0): 0}; cur = [(0, 0, 0)]
for r in range(1, R + 1):
    nx = []
    for x, y, z in cur:
        for g in ((x + 1, y, z), (x - 1, y, z), (x, y + 1, z + x), (x, y - 1, z - x)):
            if g not in dist: dist[g] = r; nx.append(g)
    cur = nx
print("ball", R, len(dist))
# 1. every ball meets every vertical line in an interval, and the distance along a line first falls, then rises
col = {}
for (x, y, z), d in dist.items(): col.setdefault((x, y), {})[z] = d
bad = 0
for c in col.values():
    zs = sorted(c)
    if zs[-1] - zs[0] + 1 != len(zs): bad += 1; continue
    v = [c[z] for z in zs]; i = v.index(min(v))
    if any(v[k] < v[k + 1] for k in range(i)) or any(v[k] > v[k + 1] for k in range(i, len(v) - 1)): bad += 1
print("vertical lines", len(col), "bad", bad)
# 2. the formula p + |y| + 2*ceil((v - p*y+)/p) for p >= 1, v >= p*y+, |y| + k <= p; flat part; no smaller distance outside the ball
n = wrong = flat = fw = 0
for p in range(1, R + 1):
    for y in range(-R, R + 1):
        yp = max(y, 0); lo = min(p * y, 0)
        for v in range(lo, p * yp + 1):
            if p + abs(y) <= R: flat += 1; fw += dist.get((p, y, v)) != p + abs(y)
        for v in range(p * yp, p * yp + R * p + 1):
            k = -((p * yp - v) // p)
            if abs(y) + k > p: break
            f = p + abs(y) + 2 * k
            if f <= R: n += 1; wrong += dist.get((p, y, v)) != f
            else: wrong += (p, y, v) in dist
print("formula checked", n, "wrong", wrong, "| flat part checked", flat, "wrong", fw)
# 3. how many x in B(r) see a step: d(1,x) != d(1,xz)
for r in (8, 12, 16, 20, 24):
    B = [g for g, d in dist.items() if d <= r]
    s = sum(dist.get((x, y, z + 1), 99) != dist[(x, y, z)] for x, y, z in B)
    print("r", r, "|B|", len(B), "|B|/r^4 %.3f" % (len(B) / r**4), "noticed steps", s, "/r^3 %.3f" % (s / r**3))
