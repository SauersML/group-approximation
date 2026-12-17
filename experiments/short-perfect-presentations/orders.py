"""Orders of all perfect groups with a presentation of length 14 or 15, and the
check that all are trivial up to length 13. No elimination, no other shortcut:
left out are only relators of length < 2, relators of length 2 with two
generators, and two relators equal up to cyclic order and inversion.
Coset enumeration over the trivial subgroup, so the index is the order.

The functions come from perfect_enum.py (everything before its last line).
"""
import os
import sys
import time
from itertools import combinations, product

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "perfect_enum.py")) as f:
    source = f.read().rstrip()
assert source.endswith("\nmain()")
exec(source[:-len("main()")])

T0 = time.time()
LIMIT = 50.0


def run(n, S):
    syms = list(symmetries(n))
    W, R = {}, {}

    def get(L):
        if L not in W:
            W[L] = [w for w in words(n, L) if L > 2 or w[0] == w[1]]
            for w in W[L]:
                R[w] = row(w, n)
        return W[L]

    def normal(rels):
        return min(tuple(sorted((canon(tuple(s[x] for x in w)) for w in rels),
                                key=lambda w: (len(w), w))) for s in syms)

    seen, orders, groups, undecided = set(), {}, {}, []
    for m in range(n, S // 2 + 1):
        for ls in parts(S, 2, m):
            if sum(1 for l in ls if l >= 3) < n:
                continue
            sizes = sorted(set(ls))
            c0 = ls.count(sizes[0])
            firsts = [w for w in get(sizes[0])
                      if w == min(canon(tuple(s[x] for x in w)) for s in syms)]
            rest = [list(combinations(get(sizes[0]), c0 - 1))]
            rest += [list(combinations(get(L), ls.count(L))) for L in sizes[1:]]
            for r1 in firsts:
                for tail in product(*rest):
                    if time.time() - T0 > LIMIT:
                        return None
                    rels = [r1] + [w for t in tail for w in t]
                    if len(set(rels)) < len(rels):
                        continue
                    if not perfect([R[w] for w in rels], n):
                        continue
                    key = normal(rels)
                    if key in seen:
                        continue
                    seen.add(key)
                    t = None
                    for maxc in (300, 3000, 20000):
                        t = cosets(n, key, [], maxc)
                        if t is not None:
                            break
                    if t is None:
                        undecided.append(key)
                        continue
                    o = len(t)
                    orders[o] = orders.get(o, 0) + 1
                    if o > 1:
                        groups.setdefault(o, []).append(key)
    return len(seen), orders, groups, undecided


for n, S in ((2, 10), (2, 11), (3, 9), (3, 10), (2, 12), (3, 11), (2, 13), (3, 12)):
    r = run(n, S)
    if r is None:
        print("n", n, "S", S, "STOPPED by the time limit")
        break
    total, orders, groups, undecided = r
    print("length", n + S, "n", n, "S", S, "perfect up to symmetry", total,
          "orders", sorted(orders.items()), "undecided", len(undecided))
    for o in sorted(groups):
        for key in groups[o]:
            print("   order", o, ":", show(key))
    for key in undecided[:20]:
        print("   undecided:", show(key))
    sys.stdout.flush()
print("seconds", round(time.time() - T0, 1))
