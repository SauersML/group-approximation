"""Builds tree_entropy2.c and runs it for seven values of u, spread over all processors.

python3 two_sides.py test             a few seconds: shallow tree, few samples, only to see that everything runs
python3 two_sides.py full [minutes]   4000 samples for each u; starts nothing new after the given minutes (default 300)

The samples come in parts of 100 with different seeds. All values of u advance side by side, so an early stop still
leaves the same number of samples for each. Every raw line is kept, one file for each part, in the folder $OUT;
its first line names the columns. The tables below are only a summary. What the numbers mean: two-sides.md.
"""
import math
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.environ.get("OUT") or tempfile.mkdtemp()
COLUMNS = "u sample t s H D D12 D10 D8 D6 D4 top10 top6 leaf".split()
LONG, SHORT, TEST = (5, 65, 5), (3, 63, 3), (10, 60, 10)                # s, tmax, every
CASES = [(0.05, LONG), (0.075, LONG), (0.1, LONG), (0.13, LONG), (0.2, SHORT), (0.3, SHORT), (1, TEST)]


def part(exe, case, depth, samples, seed, deadline):
    """One call of the program: (case, seed, lines), or None if it is too late to start."""
    if time.time() > deadline:
        return None
    u, (s, tmax, every) = case
    done = subprocess.run([str(a) for a in (exe, u, depth, s, tmax, every, samples, seed)], capture_output=True, text=True)
    with open(os.path.join(OUT, f"raw-u{u}-seed{seed}.txt"), "w") as f:
        f.write("# " + " ".join(COLUMNS) + f" | depth {depth} seed {seed}\n" + done.stdout)
    if done.returncode:
        print(f"u {u} seed {seed}: exit {done.returncode} {done.stderr.strip()}", flush=True)
    return case, seed, [[float(x) for x in line.split()] for line in done.stdout.splitlines()]


def mean(x):
    m = sum(x) / len(x)
    return m, math.sqrt(sum((y - m) ** 2 for y in x) / max(1, len(x) - 1) / len(x))


def table(case, parts):
    u, (s, _, _) = case
    rows = {(seed, int(r[1]), int(r[2])): r for seed, lines in parts for r in lines}
    times = sorted({t for _, _, t in rows})
    samples = sorted({(a, k) for a, k, _ in rows})
    samples = [x for x in samples if all((*x, t) in rows for t in times)]
    print(f"\nu = {u}, s = {s}, {len(samples)} samples; mean and standard error")
    print("   t   slope of H         D/s                D12/s              D10/s              D8/s               top10    top6     leaf")
    for a, t in zip([None] + times, times):
        cells = []
        if a is None:
            cells.append(" " * 17)
        else:
            cells.append("%8.5f %8.5f" % mean([(rows[(*x, t)][4] - rows[(*x, a)][4]) / (t - a) for x in samples]))
        for c in (5, 6, 7, 8):
            cells.append("%8.5f %8.5f" % mean([rows[(*x, t)][c] / s for x in samples]))
        for c in (11, 12, 13):
            cells.append("%.1e" % mean([rows[(*x, t)][c] for x in samples])[0])
        print("%4d  " % t + "  ".join(cells), flush=True)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "test"
    if mode == "test":
        depth, samples, seeds, minutes = 13, 2, 2, 5.0
    elif mode == "full":
        depth, samples, seeds, minutes = 16, 100, 40, float(sys.argv[2]) if len(sys.argv) > 2 else 300.0
    else:
        sys.exit("test or full")
    exe = os.path.join(tempfile.mkdtemp(), "tree_entropy2")
    subprocess.run(["gcc", "-O3", "-march=native", "-o", exe, os.path.join(HERE, "tree_entropy2.c"), "-lm"], check=True)
    start = time.time()
    jobs = [(exe, case, depth, samples, 1000 * i + seed, start + 60 * minutes) for seed in range(1, seeds + 1) for i, case in enumerate(CASES)]
    got = {case: [] for case in CASES}
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for n, r in enumerate(pool.map(lambda j: part(*j), jobs), 1):
            if r:
                got[r[0]].append(r[1:])
            if n % len(CASES) == 0:
                print(f"{n} of {len(jobs)} parts, {time.time() - start:.0f} s", flush=True)
    left = len(jobs) - sum(map(len, got.values()))
    print(f"parts not started because of the time limit: {left}")
    print(f"Exact for u = 1: log(2)/3 = {math.log(2) / 3:.5f}. Upper side of h(u): slope of H, D/s. Lower side: D12/s, D10/s, D8/s, only where three times t, at least 10 apart, agree.")
    for case in CASES:
        if got[case]:
            table(case, got[case])


main()
