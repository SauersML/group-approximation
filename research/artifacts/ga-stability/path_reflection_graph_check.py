"""Finite check for research/path-reflections-with-gap-given-dihedral-proof.md, step 4.

Three involutions Q, R1, R2 on positions 0..11 with signs on loops. Checks that every
unordered pair of different positions is connected, by moves {i,j} -> {X(i),X(j)}, with a
pair of loops of opposite sign of the same involution. Positions 0, 1 carry unknown
unitary labels for R1, R2 (moves allowed, no sign). Positions 2, 3 are not used for R2.
Also checks that each position occurs exactly once per involution and that the edges with
entry 1 connect all positions. Pure Python, runs in milliseconds.
"""
from collections import deque

N = 12
EDGES = {
    "Q": [(0, 4), (1, 5), (3, 9), (6, 7), (10, 11)],
    "R1": [(2, 4), (5, 11), (6, 8), (7, 9)],
    "R2": [(4, 11), (5, 8), (6, 10), (7, 9)],
}
LOOPS = {"Q": {2: -1, 8: -1}, "R1": {3: 1, 10: -1}, "R2": {}}
UNKNOWN = {"Q": [], "R1": [0, 1], "R2": [0, 1]}
EXCLUDED = {"Q": [], "R1": [], "R2": [2, 3]}
LABELLED = {("R2", 6, 10), ("R2", 7, 9)}

image = {}
for x in EDGES:
    im = {}
    for i, j in EDGES[x]:
        im[i], im[j] = j, i
    for i in list(LOOPS[x]) + UNKNOWN[x]:
        assert i not in im
        im[i] = i
    assert sorted(list(im) + EXCLUDED[x]) == list(range(N)), x
    image[x] = im

depth = {}
queue = deque()
for x in EDGES:
    for i, a in LOOPS[x].items():
        for j, b in LOOPS[x].items():
            if i < j and a != b:
                depth[(i, j)] = 0
                queue.append((i, j))
start = sorted(depth)
while queue:
    i, j = queue.popleft()
    for x in EDGES:
        if i in image[x] and j in image[x]:
            p = tuple(sorted((image[x][i], image[x][j])))
            if p not in depth:
                depth[p] = depth[(i, j)] + 1
                queue.append(p)

parent = list(range(N))


def find(i):
    while parent[i] != i:
        i = parent[i]
    return i


for x in EDGES:
    for i, j in EDGES[x]:
        if (x, i, j) not in LABELLED:
            parent[find(i)] = find(j)

print("starting pairs", start)
print("pairs reached", len(depth), "of", N * (N - 1) // 2, "longest path", max(depth.values()))
print("components of the graph of edges with entry 1:", len({find(i) for i in range(N)}))
assert len(depth) == N * (N - 1) // 2
assert len({find(i) for i in range(N)}) == 1
print("ok")
