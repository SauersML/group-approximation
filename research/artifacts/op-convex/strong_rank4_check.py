"""Check of the table strong_rank4_orders.txt and of the pair rule in rank 4.

The table has one block for each matroid of rank 4 on {0,...,7}: a line
"H h_1 h_2 ..." with its hyperplanes as bit masks, then 256 orders, highest
element first, for s = 0,...,255 (value of s at the element v = bit v of s).
For each block this program
  1. checks that the hyperplanes are those of a matroid of rank 4: no one
     contains another, and every independent triple lies in exactly one
     (independence of a triple is defined by the lines, which are the
     intersections of the hyperplanes through a pair);
  2. tests the definition of a strong order map for every independent set E
     and all values on the complement.
Then it tests the rule for four pairs for the uniform matroid and for the direct
sum of four pairs of parallel elements.  (A weak test; the rule is proved in the
text, and only the table is needed from this program.)
Usage: strong_rank4_check.py TABLE [first last]
"""
import sys
from itertools import combinations

FULL = 255


def rank_table(hyps):
    rk = [0] * 256
    for s in range(1, 256):
        c, k = FULL, 0
        for h in hyps:
            if h & s == s:
                c &= h
                k += 1
        n = bin(s).count("1")
        if n == 1:
            rk[s] = 1
        elif k == 0:
            rk[s] = 4
        elif k == 1:
            rk[s] = 3
        else:
            rk[s] = 2
    return rk


def is_matroid(rk):
    """rank axioms: unit increase and submodularity in local form"""
    if rk[0] != 0 or rk[FULL] != 4:
        return False
    for s in range(256):
        for a in range(8):
            if s >> a & 1:
                continue
            x = rk[s | 1 << a]
            if not rk[s] <= x <= rk[s] + 1:
                return False
            for b in range(a + 1, 8):
                if s >> b & 1:
                    continue
                y = rk[s | 1 << b]
                if x == y == rk[s] and rk[s | 1 << a | 1 << b] != rk[s]:
                    return False
    return True


def strong(orders, rk):
    ind = [sum(1 << v for v in c) for k in range(1, 5)
           for c in combinations(range(8), k)]
    ind = [e for e in ind if rk[e] == bin(e).count("1")]
    for e in ind:
        seen = set()
        for s, o in enumerate(orders):
            key = s & ~e
            if key in seen:
                continue
            up, good = 0, True
            for j in o:
                b = 1 << j
                if e & b:
                    a = up | (e & ~b)
                    if rk[a | b] != rk[a]:
                        good = False
                        break
                up |= b
            if good:
                seen.add(key)
        if len(seen) != 1 << (8 - bin(e).count("1")):
            return False
    return True


def blocks(path):
    cur = None
    for row in open(path):
        w = row.split()
        if not w:
            continue
        if w[0] == "H":
            if cur:
                yield cur
            cur = (tuple(map(int, w[1:])), [])
        else:
            cur[1].extend(tuple(int(c) for c in x) for x in w)
    if cur:
        yield cur


def pair_orders(pairs):
    """the rule of the text for four pairs; value x_i in Z_4 at pair i"""
    out = []
    for s in range(256):
        x, t = [], []
        for e, f in pairs:
            p, q = s >> e & 1, s >> f & 1
            x.append(2 * p + q)
            t.append(f if p ^ q else e)
        i = sum(x) % 4
        two = (i + 1) % 4 if x[i] in (0, 1) else (i + 2) % 4
        rest = [k for k in range(4) if k not in (i, two)]
        top = [t[k] for k in rest] + [t[two], t[i]]
        out.append(tuple(top + [v for v in range(8) if v not in top]))
    return out


def main():
    lo, hi = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 \
        else (0, 10 ** 9)
    good = bad = 0
    for q, (h, o) in enumerate(blocks(sys.argv[1])):
        if not lo <= q < hi:
            continue
        rk = rank_table(h)
        ok = is_matroid(rk) and len(o) == 256 and \
            all(sorted(x) == list(range(8)) for x in o) and strong(o, rk)
        good += ok
        bad += not ok
        if not ok:
            print("FAILURE in block", q)
    print("blocks correct:", good, "wrong:", bad, flush=True)
    # pair rule: uniform matroid, and the one with only the 16 bases
    prs = [(0, 1), (2, 3), (4, 5), (6, 7)]
    o = pair_orders(prs)
    uni = [min(4, bin(s).count("1")) for s in range(256)]
    par = [sum(1 for e, f in prs if s >> e & 1 or s >> f & 1)
           for s in range(256)]
    print("pair rule:", strong(o, uni), strong(o, par))


if __name__ == "__main__":
    main()
