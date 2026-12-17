"""2 W chi / S^2 = d log(S e^t) / d log(chi), from means over runs of neighbour-mass (files m-*.txt in the given folder)."""
import collections, glob, math, sys
R = collections.defaultdict(lambda: collections.defaultdict(list))
for f in sorted(glob.glob(sys.argv[1] + "/m-*.txt")):
    for line in open(f):
        if line.startswith("#med"):
            w = line.split()
            R[int(w[1]), int(w[2])][float(w[4])].append((int(w[3]), float(w[9]), float(w[10])))
for (d, n), T in sorted(R.items()):
    N = n ** d
    runs = min(len(v) for v in T.values())
    print(f"\n# d {d} n {n} runs {runs}: t, chi, chi/N, S/chi, 2 W chi / S^2 since the line before, the same from two halves of the runs")
    seeds = sorted(set.intersection(*(set(a for a, _, _ in v) for v in T.values())))
    parts = [seeds, seeds[::2], seeds[1::2]]
    def mean(t, part):
        v = [(c, s) for a, c, s in T[t] if a in part]
        return sum(c for c, _ in v) / len(v), sum(s for _, s in v) / len(v)
    last = None
    for t in sorted(T):
        now = [mean(t, set(p)) if p else None for p in parts]
        if last is None or math.log(now[0][0] / last[1][0][0]) >= 0.34:
            out = []
            for p, q in zip(now, last[1] if last else now):
                if last and p and q and p[0] > q[0] and p[1] > 0 and q[1] > 0:
                    out.append(f"{(math.log(p[1] / q[1]) + t - last[0]) / math.log(p[0] / q[0]):.3f}")
                else:
                    out.append("-")
            c, s = now[0]
            print(f"{t:.3f} {c:12.2f} {c / N:.6f} {s / c:8.2f}  {'  '.join(out)}")
            last = (t, now)
