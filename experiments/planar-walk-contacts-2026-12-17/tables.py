"""Print the tables of README.md from the raw outputs contacts.txt, crossing.txt and crossing2.txt."""
import collections
import math
import pathlib

HERE = pathlib.Path(__file__).resolve().parent


def lines(name):
    return [line.split() for line in (HERE / name).read_text().splitlines() if line]


def share(counter, v):
    """Per cent of the samples that need at least v contacts."""
    return 100 * sum(c for u, c in counter.items() if u >= v) / sum(counter.values())


print("1. contacts.c: mean least number of contacts to reach a typical point of a walk with 4^k steps")
total = collections.defaultdict(lambda: [0, 0.0])
for p in lines("contacts.txt"):
    if p[0] == "R" and p[2] == "0":
        total[int(p[1])][0] += int(p[3])
        total[int(p[1])][1] += int(p[3]) * float(p[4])
for k in sorted(total):
    print("   k = %2d  walks %6d  mean %6.2f" % (k, total[k][0], total[k][1] / total[k][0]))

print("\n2. crossing.c: N paths, L = 2^k, per cent of samples with more than v contacts")
law = collections.defaultdict(collections.Counter)
for p in lines("crossing.txt"):
    for word in p[4:]:
        v, c = map(int, word.split(":"))
        law[int(p[1]), int(p[2])][v] += c
VALUES = (1, 2, 4, 6, 8, 16, 32, 64, 128)
print("   N  k  samples" + "".join("%7d" % v for v in VALUES) + "   median")
for (n, k), c in sorted(law.items()):
    half, seen = sum(c.values()) / 2, 0
    for median in sorted(c):
        seen += c[median]
        if seen >= half:
            break
    print("  %2d %2d %8d" % (n, k, sum(c.values())) + "".join("%7.2f" % share(c, v + 1) for v in VALUES) + "%9d" % median)

print("\n3. crossing2.c: one path, windows of length 1 and 1/2; x = 1 + log(P(1/2)/P(1)) / (pi/2)")
one, half_window = collections.defaultdict(collections.Counter), collections.defaultdict(collections.Counter)
for p in lines("crossing2.txt"):
    target, start = (one, 5) if p[0] == "F" else (half_window, 4)
    for word in p[start:]:
        v, c = map(int, word.split(":"))
        target[int(p[2])][v] += c
# The short window lies in the long one, so a of the b samples: the error of log(a/b) is sqrt(1/a - 1/b).
print("   k  at least v   length 1 %   length 1/2 %      x   error")
for k in sorted(one):
    for v in (3, 5, 7, 9):
        a, b = (sum(c for u, c in t[k].items() if u >= v) for t in (one, half_window))
        print("  %2d %10d %12.3f %14.3f %8.2f %6.2f" % (
            k, v, share(one[k], v), share(half_window[k], v),
            1 + math.log(b / a) / (math.pi / 2), math.sqrt(1 / a - 1 / b) / (math.pi / 2)))

print("\n4. crossing2.c: samples with at least v contacts in the window of length 1, by the number of passes over it")
print("   k  passes  samples" + "".join("%8d" % v for v in (5, 7, 9)))
passes = collections.defaultdict(collections.Counter)
for p in lines("crossing2.txt"):
    if p[0] == "F":
        for word in p[5:]:
            v, c = map(int, word.split(":"))
            passes[int(p[2]), int(p[4])][v] += c
for (k, n), c in sorted(passes.items()):
    print("  %2d %7d %8d" % (k, n, sum(c.values())) + "".join("%8d" % sum(m for u, m in c.items() if u >= v) for v in (5, 7, 9)))
