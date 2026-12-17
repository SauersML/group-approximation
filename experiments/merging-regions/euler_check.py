"""Check of the exact Euler characteristic of merging regions, rate 1 for every adjacent pair.
Plane: hexagons on a torus; counts regions and holes directly. Space: truncated octahedra on a torus; counts strata with their distinct regions."""
import math, random, sys


def process(nb, times, rng, look):
    """Runs the process; calls look(labels) at the given times."""
    n = len(nb)
    lab, members = list(range(n)), {i: [i] for i in range(n)}
    adj = {i: set(nb[i]) for i in range(n)}
    pairs = [(i, j) for i in range(n) for j in nb[i] if i < j]
    t, k = 0.0, 0
    while k < len(times):
        m = sum(len(v) for v in adj.values()) // 2
        dt = rng.expovariate(m) if m else 1e9
        while k < len(times) and t + dt > times[k]:
            look(k, lab, members, m)
            k += 1
        if k == len(times):
            return
        t += dt
        keys, weights = list(adj), [len(v) for v in adj.values()]
        a = rng.choices(keys, weights)[0]
        b = rng.choice(sorted(adj[a]))
        if len(members[a]) > len(members[b]):
            a, b = b, a
        for x in members[a]:
            lab[x] = b
        members[b] += members.pop(a)
        for c in adj.pop(a):
            adj[c].discard(a)
            if c != b:
                adj[c].add(b)
                adj[b].add(c)


def plane(m, runs, times, rng):
    idx = lambda x, y: x % m * m + y % m
    nb = [[idx(x + a, y + b) for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1))] for x in range(m) for y in range(m)]
    N, res = m * m, [[] for _ in times]

    def look(k, lab, members, pairs):
        holes = 0
        for r, cells in members.items():
            seen, parts = set(cells), 0
            for s in range(N):
                if s in seen:
                    continue
                parts += 1
                stack = [s]
                seen.add(s)
                while stack:
                    for y in nb[stack.pop()]:
                        if y not in seen:
                            seen.add(y)
                            stack.append(y)
            holes += parts - 1
        res[k].append((len(members) - holes) / N)
    for _ in range(runs):
        process(nb, times, rng, look)
    return [(t, r, math.exp(-3 * t)) for t, r in zip(times, res)]


def space(m, runs, times, rng):
    pts = [(x, y, z) for x in range(2 * m) for y in range(2 * m) for z in range(2 * m) if x % 2 == y % 2 == z % 2]
    num = {p: i for i, p in enumerate(pts)}
    steps = [s for s in ((a, b, c) for a in range(-2, 3) for b in range(-2, 3) for c in range(-2, 3))
             if sorted(map(abs, s)) in ([0, 0, 2], [1, 1, 1])]
    nb = [[num[tuple((p[i] + s[i]) % (2 * m) for i in range(3))] for s in steps] for p in pts]
    S = [set(v) for v in nb]
    N = len(pts)
    P = [(i, j) for i in range(N) for j in nb[i] if i < j]
    T = [(i, j, k) for i, j in P for k in S[i] & S[j] if j < k]
    Q = [(i, j, k, l) for i, j, k in T for l in S[i] & S[j] & S[k] if k < l]
    print(f"cells {N}, pairs {len(P) / N}, triples {len(T) / N}, quadruples {len(Q) / N} per cell")
    res, late = [[] for _ in times], [[] for _ in times]

    def look(k, lab, members, pairs):
        R = -N + 0.0
        L = 0
        for sign, strata in ((1, P), (-1, T), (1, Q)):
            for s in strata:
                c = len({lab[i] for i in s})
                R += sign * c
                L += sign * (c - 1) if c >= 3 else 0
        res[k].append(R / N)
        late[k].append(L / N)
    for _ in range(runs):
        process(nb, times, rng, look)
    f = lambda t: math.exp(-t) * (1 - 6 / 5 * (1 - math.exp(-5 * t)))
    return [(t, r, f(t)) for t, r in zip(times, res)], [(t, r, -6 * math.exp(-6 * t)) for t, r in zip(times, late)]


rng = random.Random(int(sys.argv[1]))
runs = int(sys.argv[2])
flat = plane(30, runs, [0.1, 0.3, 0.6, 0.9], rng)
total, three = space(8, runs, [0.1, 0.2, 0.358, 0.6, 1.0, 1.5], rng)
for name, rows in (("plane, regions minus holes", flat), ("space, all regions", total), ("space, part where three or more regions meet", three)):
    for t, r, want in rows:
        mean = sum(r) / len(r)
        err = math.sqrt(sum((x - mean) ** 2 for x in r) / (len(r) - 1) / len(r))
        print(f"{name}, t {t}: measured {mean:+.5f} +- {err:.5f}, formula {want:+.5f}, z {(mean - want) / err:+.2f}")
