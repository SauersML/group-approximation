# f on subsets of {0..5} with f(complement) = f + 1, and for every S and every
# pairing P1,P2,P3 of the six points: f(S+P1), f(S+P2), f(S+P3) not all equal.
# Prediction (step 2 of the proof): on each parity class f(S) = const + [i in S],
# so 12 * 12 = 144 solutions, all of this form.
import sys
sys.setrecursionlimit(10000)
FULL = 63


def pairings(pts):
    if not pts:
        return [[]]
    a = pts[0]
    out = []
    for b in pts[1:]:
        rest = [p for p in pts if p not in (a, b)]
        out += [[(1 << a) | (1 << b)] + r for r in pairings(rest)]
    return out


PAIR = pairings(list(range(6)))
assert len(PAIR) == 15


def rep(s):
    return (s, 0) if s < (s ^ FULL) else (s ^ FULL, 1)


cons = set()
for S in range(64):
    for p in PAIR:
        cons.add(tuple(sorted(rep(S ^ q) for q in p)))
byvar = {}
for c in cons:
    for v, _ in c:
        byvar.setdefault(v, []).append(c)


def ok(f, v):
    for c in byvar[v]:
        vals = [f[x] ^ e if x in f else None for x, e in c]
        if None not in vals and len(set(vals)) == 1:
            return False
    return True


def solve(order):
    sols = []

    def go(k, f):
        if k == len(order):
            sols.append(dict(f))
            return
        v = order[k]
        for b in (0, 1):
            f[v] = b
            if ok(f, v):
                go(k + 1, f)
            del f[v]
    go(0, {})
    return sols


total = 1
for par in (0, 1):
    order = [s for s in range(32) if bin(s).count("1") % 2 == par]
    sols = solve(order)
    form = [all(f[s] == (e ^ ((s >> i) & 1)) for s in order)
            for f in sols for i in range(6) for e in (0, 1)]
    print("parity", par, "solutions", len(sols), "of the predicted form",
          sum(form))
    total *= len(sols)
print("total", total)

# three colours: f odd on subsets of {0,1,2}; exactly one point flips at each S
good = 0
for m in range(16):
    f = {}
    for s in range(4):
        f[s] = (m >> s) & 1
        f[7 ^ s] = f[s] ^ 1
    if all(len({f[S ^ 1], f[S ^ 2], f[S ^ 4]}) == 2 for S in range(8)):
        good += 1
        assert all(sum(f[S ^ (1 << i)] != f[S] for i in range(3)) == 1
                   for S in range(8))
print("three colours: solutions", good)
