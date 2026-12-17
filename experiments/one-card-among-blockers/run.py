"""Builds ball.c and tree.c, runs them four at a time and prints text tables.

python3 run.py test    a few minutes: cases with a known answer, two methods
python3 run.py full    about an hour: h(u) for twelve values of u, then the count
                       for a full deck on 3-regular graphs (see README.md)
"""
import math
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = tempfile.mkdtemp()
OUT = os.environ.get("OUT", BIN)

GAP = 1 - 2 * math.sqrt(2) / 3  # gap of one card on 3-regular Ramanujan graphs
H1 = math.log(2) / 3


def build(name):
    exe = os.path.join(BIN, name)
    subprocess.run(["gcc", "-O3", "-march=native", "-o", exe,
                    os.path.join(HERE, name + ".c"), "-lm"], check=True)
    return exe


def call(args):
    done = subprocess.run([str(a) for a in args], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{args}: {done.stderr}")
    return done.stdout


def balls(exe, jobs):
    """jobs: (u, r, time, seed, steps). Prints and returns the rows."""
    print("     u   r    time steps       h_r     error   moves     own", flush=True)
    rows = []
    with ThreadPoolExecutor(4) as pool, open(os.path.join(OUT, "ball.txt"), "a") as f:
        for text in pool.map(lambda j: call([exe, *j]), jobs):
            f.write(text)
            f.flush()
            x = text.split()
            rows.append((float(x[0]), int(x[1]), int(x[2]), int(x[3]), *map(float, x[4:])))
            print("%6.3f %3d %7d %5d  %8.5f  %8.5f  %6.4f  %6.4f" % rows[-1], flush=True)
    return rows


def slopes(exe, u, depth, tmax, samples):
    """Mean of H(t+1) - H(t) over samples, with standard error, on a fixed tree."""
    h, leaf = {}, {}
    with ThreadPoolExecutor(4) as pool:
        parts = pool.map(lambda i: call([exe, u, depth, tmax, samples // 4, 100 + i]), range(4))
        for i, text in enumerate(parts):
            for line in text.splitlines():
                _, k, t, x, _, m = line.split()
                h[i, int(k), int(t)] = float(x)
                leaf.setdefault(int(t), []).append(float(m))
    keys = sorted({(i, k) for i, k, _ in h})
    print(f"fixed tree, u = {u}, depth {depth}, {len(keys)} samples")
    print("   t   H(t)-H(t-1)     error   mass on the last two levels")
    for t in range(2, tmax + 1):
        d = [h[i, k, t] - h[i, k, t - 1] for i, k in keys]
        mean = sum(d) / len(d)
        var = sum((x - mean) ** 2 for x in d) / max(1, len(d) - 1)
        print("%4d    %8.5f    %8.5f   %.1e"
              % (t, mean, math.sqrt(var / len(d)), sum(leaf[t]) / len(leaf[t])), flush=True)


def energy(y):
    """Proved lower bound for the energy per card and gap in layer k = yN."""
    best = 0.0
    for i in range(1, 400):
        c = math.exp(-0.025 * i)
        best = max(best, (1 - 2 * c - (1 - c) * y) / -math.log(c))
        for j in range(1, 40):
            k = 0.05 * j
            b = 4 * k / 27 + 1.62 * c + math.sqrt(2 * c) * (math.sqrt(1 + 1 / k) + math.sqrt(1 / k))
            best = max(best, (y - b) / (2 * y) / -math.log(c))
    return best


def count(points):
    """points: list of (u, h). Compares what is missing with what the energy gives."""
    points = [(0.0, 0.0)] + sorted(points)

    def h(u):
        for (a, x), (b, z) in zip(points, points[1:]):
            if u <= b:
                return x + (z - x) * (u - a) / (b - a)
        return points[-1][1]

    grid = 2000
    hs = [h((i + 0.5) / grid) for i in range(grid)]
    print("    y   missing  allowed (sigma = 1/2)   best sigma   allowed - missing there")
    worst = math.inf
    for y in (0.7, 0.75, 0.8, 0.85, 0.9, 0.95, 1.0):
        e = energy(y) * y
        first = round((1 - y) * grid)

        def missing(sigma):
            return sum(max(0.0, 1 - sigma * x / GAP) for x in hs[first:]) / grid

        rows = [(2 * (1 - g / 100) * e - missing(g / 100), g / 100) for g in range(20, 96)]
        margin, sigma = max(rows)
        worst = min(worst, margin)
        print("%5.2f   %.4f   %.4f                    %.2f        %+.4f"
              % (y, missing(0.5), e, sigma, margin), flush=True)
    print("smallest margin: %+.4f  ->  %s" % (worst, "enough" if worst > 0 else "NOT enough"))


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "test"
    ball, tree = build("ball"), build("tree")
    if mode == "test":
        print(f"exact: h(1) = log(2)/3 = {H1:.5f}; moves = 1; own = u")
        rows = balls(ball, [(1, 6, 4000, 1, 20), (1, 8, 4000, 1, 20), (1, 10, 4000, 1, 20),
                            (1, 10, 4000, 1, 40), (0.3, 8, 40000, 2, 20), (0.3, 10, 40000, 2, 20),
                            (0.05, 8, 40000, 3, 20), (0.05, 10, 40000, 3, 20)])
        bad = [r for r in rows if abs(r[6] - 1) > 0.05 or abs(r[7] - r[0]) > 0.05]
        slopes(tree, 1, 17, 14, 4)
        slopes(tree, 0.3, 17, 14, 200)
        print("moves and own clocks:", "WRONG" if bad else "right")
        print("u = 1: difference from log(2)/3 at r = 10: %+.5f" % (rows[2][4] - H1))
    elif mode == "full":
        us = (0.02, 0.035, 0.05, 0.075, 0.1, 0.13, 0.16, 0.2, 0.25, 0.3, 0.5, 1)
        jobs = [(u, r, t, 10 * i + r, 20) for i, u in enumerate(us)
                for r, t in ((10, 200000), (12, 200000), (14, 60000))]
        jobs.append((0.1, 12, 200000, 999, 40))
        rows = balls(ball, jobs)[:-1]
        for r in (10, 12, 14):
            mine = [x for x in rows if x[1] == r]
            print(f"\nradius {r}: with the measured h")
            count([(x[0], x[4]) for x in mine])
            print(f"radius {r}: with h minus two standard errors")
            count([(x[0], x[4] - 2 * x[5]) for x in mine])
    else:
        sys.exit("test or full")


main()
