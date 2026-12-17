import hashlib
import itertools
import signal
import sys
import time

import numpy as np

from rank_large import P, centred, entry, full_column_rank, independent_rows, monomials, rank, selftest

N = 4
PAIRS = list(itertools.combinations(range(N), 2))
SYM = list(itertools.combinations_with_replacement(range(N), 2))
GAMMA = [(a, k, l) for a in range(N) for k, l in PAIRS]
QUAD = list(itertools.combinations_with_replacement(range(24), 2))
SIGMA = [(d, a, k, l) for d, a in SYM for k, l in PAIRS]
ROWS = [t + p for t in itertools.combinations(range(N), 3) for p in PAIRS]
FORMS = {"mod5": ((1, 0, 3, 2), (1, 4, 2, 3), 5), "mod3": ((1, 0, 2, 3), (1, 2, 0, 0), 3),
         "mod4": ((1, 0, 3, 2), (1, 3, 2, 2), 4), "mod2": ((0, 1, 2, 3), (0, 0, 1, 1), 2),
         "none": ((0, 1, 2, 3), (0, 0, 0, 0), 1)}

def curvature(tag, w, m, mu):
    u = {}
    for x, y in itertools.product(SYM, SYM):
        if (sum(w[i] for i in x + y) - mu) % m == 0:
            u[x, y] = entry("F", tag, *x, *y)

    def f(b, i, c, j):
        return u.get(((min(b, i), max(b, i)), (min(c, j), max(c, j))), 0)
    r = np.zeros((N,) * 4, dtype=np.int64)
    for b, c, i, j in itertools.product(range(N), repeat=4):
        r[b, c, i, j] = (f(b, i, c, j) + f(c, j, b, i) - f(b, j, c, i) - f(c, i, b, j)) % P
    assert not ((r + r.transpose(1, 0, 2, 3)) % P).any()
    assert not ((r - r.transpose(2, 3, 0, 1)) % P).any()
    assert not ((r + r.transpose(1, 2, 0, 3) + r.transpose(2, 0, 1, 3)) % P).any()
    return r

def basis(dual):
    out = {}
    for k, l in PAIRS:
        x = np.zeros((N, N), dtype=np.int64)
        x[dual[k], l], x[dual[l], k] = 1, -1
        out[k, l] = x
    return out

def first(r, bas):
    acts = {}
    for key, x in bas.items():
        t = np.zeros((N,) * 4, dtype=np.int64)
        for slot in range(4):
            t -= np.moveaxis(np.tensordot(x, r, axes=(0, slot)), 0, slot)
        acts[key] = t % P
    out = np.zeros((len(ROWS), len(GAMMA)), dtype=np.int64)
    for p, (a, b, c, i, j) in enumerate(ROWS):
        for q, (x, k, l) in enumerate(GAMMA):
            t = acts[k, l]
            out[p, q] = ((x == a) * t[b, c, i, j] + (x == b) * t[c, a, i, j] + (x == c) * t[a, b, i, j]) % P
    return out

def halves(dual, bas):
    where = {q: i for i, q in enumerate(QUAD)}
    at = {g: i for i, g in enumerate(GAMMA)}
    sig = {s: 300 + i for i, s in enumerate(SIGMA)}
    half = (P + 1) // 2
    out = np.zeros((N, N, 6, 360), dtype=np.int64)

    def low(x):
        return {(k, l): int(x[dual[k], l]) for k, l in PAIRS}
    for d, a in itertools.product(range(N), repeat=2):
        for (k, l), x in bas.items():
            for (k2, l2), y in bas.items():
                g, h = at[d, k, l], at[a, k2, l2]
                for kl, v in low(-(x @ y - y @ x)).items():
                    out[d, a, PAIRS.index(kl), where[min(g, h), max(g, h)]] += half * v
        for (k, l), x in bas.items():
            for c in range(N):
                for e, f, sign in ((d, a, 1), (a, d, -1)):
                    if x[c, f]:
                        for s, kl in enumerate(PAIRS):
                            g, h = at[e, k, l], at[(c,) + kl]
                            out[d, a, s, where[min(g, h), max(g, h)]] += half * sign * int(x[c, f])
        for s, kl in enumerate(PAIRS):
            out[d, a, s, sig[(min(d, a), max(d, a)) + kl]] += 1
    anti = (out + out.transpose(1, 0, 2, 3))[:, :, :, :300] % P
    assert not anti.any()
    return out % P

def matrix(one, hv, keep):
    where = {q: i for i, q in enumerate(QUAD)}
    top = np.zeros((24 * len(keep), 360), dtype=np.int64)
    for u in range(24):
        for p, r in enumerate(keep):
            for g in range(24):
                top[u * len(keep) + p, where[min(u, g), max(u, g)]] = one[r, g]
    low = [one[keep] @ hv[d].reshape(24, 360) % P for d in range(N)]
    return np.concatenate([top] + low)

def setting(form, mus, seed):
    dual, w, m = FORMS[form]
    bas = basis(dual)
    rs = [curvature("%s %s %d" % (form, seed, s), w, m, mu) for s, mu in enumerate(mus)]
    ones = [first(r, bas) for r in rs]
    keep = independent_rows(np.concatenate(ones, axis=1))
    hv = halves(dual, bas)
    ms = [matrix(o, hv, keep) for o in ones]
    wr = [sum(w[i] for i in ROWS[r]) for r in keep]
    wg = [sum(w[i] for i in g) for g in GAMMA]
    rq = np.array([(x + g) % m for g in wg for x in wr] + [(w[d] + x) % m for d in range(N) for x in wr])
    cq = np.array([(wg[a] + wg[b]) % m for a, b in QUAD] + [sum(w[i] for i in s) % m for s in SIGMA])
    for x, mu in zip(ms, mus):
        assert not x[(rq[:, None] - cq[None, :] - mu) % m != 0].any()
    h = hashlib.sha256(b"".join(r.astype("<i8").tobytes() for r in rs)).hexdigest()[:16]
    return rs, ones, ms, rq, cq, m, len(keep), h

def singles():
    for form in FORMS:
        m = FORMS[form][2]
        for mu in range(m):
            for seed in ("a", "b"):
                rs, ones, ms, _, _, _, k, h = setting(form, (mu,), seed)
                print("form=%s weight=%d seed=%s tensors=%s equations=%d rank(1)=%d rank M=%d of 360"
                      % (form, mu, seed, h, k, rank(ones[0]), rank(ms[0])), flush=True)

def degree(form, mus, k, seed, first_class, last_class):
    _, ones, ms, rq, cq, m, ke, h = setting(form, mus, seed)
    name = "form=%s weights=%s seed=%s k=%d p=%d" % (form, mus, seed, k, P)
    ranks = [rank(x) for x in ms]
    print("%s tensors=%s rows=%d columns=360 single ranks=%s" % (name, h, ms[0].shape[0], ranks), flush=True)
    if min(ranks) < 360:
        print("%s: a single tensor is bad, stop" % name, flush=True)
        return
    ms, q = [centred(x) for x in ms], len(mus)
    low = [(x, sum(e * mu for e, mu in zip(x, mus)) % m) for x in monomials(q, k)]
    high = [(x, sum(e * mu for e, mu in zip(x, mus)) % m) for x in monomials(q, k + 1)]
    done, good, columns = 0, 0, 0
    for cl in range(m)[first_class:last_class]:
        start, off, nc = time.time(), {}, 0
        for x, c in high:
            off[x] = nc
            nc += int(np.count_nonzero(cq == (cl - c) % m))
        nr = sum(int(np.count_nonzero(rq == (cl - c) % m)) for _, c in low)
        a, at = np.zeros((nr, nc), dtype=np.int8), 0
        for x, c in low:
            rr = np.flatnonzero(rq == (cl - c) % m)
            for s in range(q):
                cc = np.flatnonzero(cq == (cl - c - mus[s]) % m)
                if len(rr) and len(cc):
                    up = off[x[:s] + (x[s] + 1,) + x[s + 1:]]
                    a[at:at + len(rr), up:up + len(cc)] = ms[s][np.ix_(rr, cc)]
            at += len(rr)
        ok = full_column_rank(a)
        del a
        done, good, columns = done + 1, good + ok, columns + nc
        print("%s class=%d rows=%d columns=%d %s seconds=%.1f"
              % (name, cl, nr, nc, "onto" if ok else "NOT onto", time.time() - start), flush=True)
    whole = done == m
    assert not whole or columns == 360 * len(high)
    print("%s: %d of %d classes onto%s" % (name, good, m, ", COMPLETE" if whole and good == m else ""), flush=True)

def pencil():
    for form in ("mod5", "mod4", "mod3", "mod2"):
        m = FORMS[form][2]
        for mus in itertools.combinations_with_replacement(range(m), 2):
            for k in (4, 12):
                degree(form, mus, k, "a", 0, m)

def main():
    signal.alarm(3000)
    print("python %s numpy %s p=%d" % (sys.version.split()[0], np.__version__, P), flush=True)
    if sys.argv[1] == "singles":
        singles()
    elif sys.argv[1] == "pencil":
        selftest()
        pencil()
    else:
        selftest()
        form, mus = sys.argv[2].split(":")
        a = sys.argv[4:] + ["a", "0", "99"][len(sys.argv) - 4:]
        degree(form, tuple(int(x) for x in mus.split(",")), int(sys.argv[3]), a[0], int(a[1]), int(a[2]))

if __name__ == "__main__":
    main()
