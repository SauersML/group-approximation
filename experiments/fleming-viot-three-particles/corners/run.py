"""Three particles, corners from 15 to 135 degrees: certified tables and box program, range by range.
   python3 run.py CORES HOURS [FROM TO]      FROM, TO in thousandths of a degree, 15000 and 135000 if left out
Order: from 90 degrees down to 15, then 90 to 135.  A range that is not proved is halved.  Every range uses the certified tables of its two ends (tables.py), which are deleted when no range needs them.
A range counts only if the box program read two certified tables and left no box unproved in the parts W, B and A."""
import os, re, subprocess, sys, threading, time, queue
CORES, HOURS = int(sys.argv[1]), float(sys.argv[2]); FROM, TO = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (15000, 135000); T0 = time.time(); END = T0 + 3600 * HOURS; TAB = os.environ.get("TABDIR", "tab"); os.makedirs(TAB, exist_ok=True); path = lambda A: "%s/%d.bin" % (TAB, A)
P = [(15, .0375, .0565, .0356), (20, .0336, .0437, .0550), (30, .0331, .0281, .1127), (45, .0331, .0163, .2341), (60, 0, .0207, .4376), (75, 0, .03, .8), (90, 0, .05, 1.2), (120, 0, .1, 2), (180, 0, .1, 4)]
W = [(15, .03), (20, .1), (30, .2), (36, .4), (45, .6), (60, 1), (75, 2.5), (90, 5), (180, 9)]      # widths that were seen to work, degrees


def between(T, d):
    for (x, *u), (y, *v) in zip(T, T[1:]):
        if x <= d <= y: s = (d - x) / (y - x); return [round(a + s * (b - a), 5) for a, b in zip(u, v)]


lock = threading.Lock(); say = lambda *a: print(*a, flush=True)
uses, made, tlock, badtab = {}, {}, {}, set(); todo = queue.PriorityQueue(); left = [0]; done, bad = [], []


def put(lo, hi):                                                            # with lock held
    for A in (lo, hi): uses[A] = uses.get(A, 0) + 1; tlock.setdefault(A, threading.Lock())
    todo.put((lo >= 90000, -lo if lo < 90000 else lo, hi)); left[0] += 1


def free(lo, hi):                                                           # with lock held
    for A in (lo, hi):
        uses[A] -= 1
        if uses[A] == 0 and A in made and os.path.exists(path(A)): os.remove(path(A)); del made[A]


def table(A):
    with tlock[A]:
        if A in made: return True
        t = time.time(); p = subprocess.run([sys.executable, "tables.py", str(A), path(A)], capture_output=True, text=True); m = re.search(r"error of every number < (\S+)", p.stdout)
        if p.returncode == 0 and m and float(m[1]) < 1e-8: made[A] = 1; say("table %.3f ok, error < %s, %.0f s" % (A / 1000, m[1], time.time() - t)); return True
        badtab.add(A); say("table %.3f BAD" % (A / 1000), p.stdout[-200:], p.stderr[-300:]); return False


def box(lo, hi):
    cam = between(P, (lo + hi) / 2000); t = time.time(); name = "%.3f to %.3f, c a mu %s" % (lo / 1000, hi / 1000, cam)
    try: p = subprocess.run(["./widec", "%.3f" % (lo / 1000), "%.3f" % (hi / 1000)] + [str(x) for x in cam], capture_output=True, text=True, timeout=max(5, min(3000, END - t)), env=dict(os.environ, TAB=TAB))
    except subprocess.TimeoutExpired: say("no   %s: time" % name); return False
    L = p.stdout.splitlines(); one = lambda q: sum(l.startswith(q) and "not proved 0," in l for l in L) == 1
    good = p.returncode == 0 and sum(l.startswith("certified table") for l in L) == 2 and one("part W") and one("part B") and one("part A") and "FAIL" not in p.stdout
    say("%s  %s, %.0f s: %s" % ("PROVED" if good else "no   ", name, time.time() - t, " | ".join(l.strip()[:150] for l in L if (l.startswith("part") if good else "FAIL" in l))[:480] + p.stderr[-200:])); return good


def work():
    while True:
        with lock:
            if left[0] == 0: return
        try: a, _, hi = todo.get(timeout=1); lo = -_ if not a else _
        except queue.Empty: continue
        late = time.time() > END - 60; good = not late and table(lo) and table(hi) and box(lo, hi)
        with lock:
            if good: done.append((lo, hi))
            elif late or hi - lo < 10 or badtab & {lo, hi}: bad.append((lo, hi))
            else: m = (lo + hi) // 2; m = m - m % 5 if hi - lo > 20 else m; put(lo, m); put(m, hi)
            free(lo, hi); left[0] -= 1


def cut(x, end):
    while x < end:
        y = x + int(200 * between(W, x / 1000)[0]) * 5; y = end if y > end - .3 * (y - x) else y; put(x, y); x = y


with lock: cut(FROM, min(TO, 90000)); cut(max(FROM, 90000), TO)
say("%d ranges to begin with" % left[0]); T = [threading.Thread(target=work) for _ in range(CORES)]; [t.start() for t in T]; [t.join() for t in T]
done.sort(); bad.sort(); say("RANGES", " ".join("%d-%d" % r for r in done)); say("NOT PROVED", bad)
I = []
for lo, hi in done:
    if I and I[-1][1] == lo: I[-1][1] = hi
    else: I.append([lo, hi])
say("%d ranges, %.0f s in all" % (len(done), time.time() - T0)); say("PROVED: the gain is positive in every state for all openings in", ", ".join("[%.3f, %.3f]" % (a / 1000, b / 1000) for a, b in I) or "nothing", "degrees")
say("COMPLETE" if I == [[FROM, TO]] and not bad else "not complete")
