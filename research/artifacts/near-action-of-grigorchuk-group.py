"""A near action of Grigorchuk's group that grows faster than the group.

Tiles: T_n is the set of words of length n in 0, 1 (a path with 2^n points).
The letter a changes the first letter of the word.  b, c, d act on 1^k 0 x w by
b = (a, c), c = (a, d), d = (1, b); they are not defined at the two open ends
1^n and 1^(n-1) 0 of T_n.
X: a tree in which each node has four edges, each edge is a tile; the four open
ends that meet at a node are permuted by {1,b,c,d} without fixed points.
Edges of depth j carry the tile T_nu(j).

Test: the defining relations of Lysenok, sigma^i((ad)^4) and
sigma^i((adacac)^4), move only points near tiles that are short in comparison
with the relation.  Usage: python3 near-action-of-grigorchuk-group.py
"""
import collections

NEXT = {'b': 'c', 'c': 'd', 'd': 'b'}
V = ['1', 'b', 'c', 'd']


def mul(u, v):
    if u == '1': return v
    if v == '1': return u
    if u == v: return '1'
    return [s for s in 'bcd' if s not in (u, v)][0]


def tile(n):
    """partial action on words of length n; None at open ends"""
    act = {s: {} for s in 'abcd'}
    for i in range(2 ** n):
        w = format(i, '0%db' % n)
        act['a'][w] = ('1' if w[0] == '0' else '0') + w[1:]
        k = 0
        while k < n and w[k] == '1': k += 1
        for s in 'bcd':
            if k >= n - 1:
                act[s][w] = None
                continue
            t = s
            for _ in range(k): t = NEXT[t]
            x = w[k + 1]
            if t != 'd': x = '1' if x == '0' else '0'
            act[s][w] = w[:k + 1] + x + w[k + 2:]
    return act


def build(nu):
    """nu: list of tile sizes by depth. Points are (edge, word)."""
    act = {s: {} for s in 'abcd'}
    depth = {}
    tiles = {n: tile(n) for n in set(nu)}
    nodes = [[] for _ in range(1)]
    level = [0]
    edge = 0
    size = {}
    for j, n in enumerate(nu):
        new = []
        for node in level:
            while len(nodes[node]) < 4:
                e = edge; edge += 1
                size[e] = n; depth[e] = j + 1
                for s in 'abcd':
                    for w, y in tiles[n][s].items():
                        act[s][(e, w)] = None if y is None else (e, y)
                p, q = (e, '1' * n), (e, '1' * (n - 1) + '0')
                nodes[node].append(p)
                nodes.append([q])
                new.append(len(nodes) - 1)
        level = new
    for ends in nodes:
        if len(ends) == 4:
            for i, u in enumerate(V):
                for s in 'bcd':
                    act[s][ends[i]] = ends[V.index(mul(s, u))]
        else:                       # leaves of the finite piece: loops
            for x in ends:
                for s in 'bcd': act[s][x] = x
    for s in 'abcd':
        assert sorted(act[s].values()) == sorted(act[s].keys())
        assert all(act[s][act[s][x]] == x for x in act[s])
    for x in act['b']:
        assert act['b'][act['c'][act['d'][x]]] == x
    return act, size, depth, nodes


def sigma(w):
    return w.translate(str.maketrans({'a': 'aca', 'b': 'd', 'c': 'b', 'd': 'c'}))


def moved(act, w):
    out = []
    for x in act['a']:
        y = x
        for s in reversed(w): y = act[s][y]
        if y != x: out.append(x)
    return out


def balls(act, start):
    dist = {start: 0}
    todo = collections.deque([start])
    while todo:
        x = todo.popleft()
        for s in 'abcd':
            y = act[s][x]
            if y not in dist:
                dist[y] = dist[x] + 1; todo.append(y)
    return dist


def main():
    # 1. T_n is a path between its open ends
    for n in range(1, 9):
        t = tile(n)
        x, seen, last = '1' * n, 1, 'V'
        while True:
            if last == 'V': y = t['a'][x]; last = 'a'
            else:
                if t['b'][x] is None: break
                y = [t[s][x] for s in 'bcd' if t[s][x] != x][0]; last = 'V'
            x = y; seen += 1
        assert x == '1' * (n - 1) + '0' and seen == 2 ** n
    print('tiles T_1..T_8 are paths with 2^n points between the open ends')
    # 2. relations on trees of tiles of one size, and of growing size
    rel = []
    u, v = 'ad' * 4, 'adacac' * 4
    for i in range(5):
        rel.append(('s%d((ad)^4)' % i, u)); rel.append(('s%d((adacac)^4)' % i, v))
        u, v = sigma(u), sigma(v)
    for nu in ([1, 1, 1], [2, 2, 2], [3, 3, 3], [4, 4, 4], [5, 5, 5], [6, 6, 6],
               [1, 2, 3, 4], [2, 3, 4, 5]):
        act, size, depth, nodes = build(nu)
        line = []
        for name, w in rel:
            if len(w) > 420: continue
            m = moved(act, w)
            line.append('%s len %d: %d, largest tile %s' % (
                name, len(w), len(m), max([size[x[0]] for x in m], default='-')))
        print('nu =', nu, 'points', len(act['a']))
        for l in line: print('   ', l)
    # 3. growth
    act, size, depth, nodes = build([1, 1, 2, 2, 2, 3, 3])
    dist = balls(act, nodes[0][0])
    assert len(dist) == len(act['a'])
    c = collections.Counter(dist.values())
    tot, row = 0, []
    for r in range(0, max(c) + 1):
        tot += c[r]
        if r % 4 == 0: row.append((r, tot))
    print('growth of a finite piece:', row)


if __name__ == '__main__':
    main()
