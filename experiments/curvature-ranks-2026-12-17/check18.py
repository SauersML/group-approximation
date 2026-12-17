# Dimension 9: the five pairs built only from the formula printed on the merged page, tested with the
# linear algebra of check17.py; their check sums are compared with the author's output.
# usage: check18.py ranks_first.out     (check17.py in the same folder)
import hashlib, itertools, os, re, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
P = 2147483629
def number(text): return int.from_bytes(hashlib.sha256(text.encode()).digest()[:8], "big") % P
def tables(n, m, w):
    u = np.zeros((n,) * 4, dtype=np.int64); t = np.zeros((n,) * 5, dtype=np.int64)
    for k in itertools.product(range(n), repeat=4):
        b, i, c, j = (int(w[x]) for x in k)
        if b + i + c + j == m:
            u[k] = number("1 U %d %d %d %d %d %d" % (n, m, *sorted((b, i)), *sorted((c, j))))
    for k in itertools.product(range(n), repeat=5):
        a, b, i, c, j = (int(w[x]) for x in k)
        if a + b + i + c + j == m:
            t[k] = number("1 T %d %d %d %d %d %d %d" % (n, m, *sorted((a, b, i)), *sorted((c, j))))
    h = hashlib.sha256()                                    # keys in increasing order
    for k in itertools.product(range(n), repeat=4):
        if u[k] and k[0] <= k[1] and k[2] <= k[3]: h.update(("U %d %d %d %d %d\n" % (*(w[x] for x in k), u[k])).encode())
    for k in itertools.product(range(n), repeat=5):
        if t[k] and k[0] <= k[1] <= k[2] and k[3] <= k[4]: h.update(("T %d %d %d %d %d %d\n" % (*(w[x] for x in k), t[k])).encode())
    return u, t, h.hexdigest()
src = open(os.path.join(HERE, "check17.py")).read()
def swap(old, new):
    global src
    assert src.count(old) == 1, old; src = src.replace(old, new)
swap("u = rng.integers(0, P, (n,) * 4); u = (u + u.transpose(1, 0, 2, 3)) % P; u = (u + u.transpose(0, 1, 3, 2)) % P\n",
     "u, t, h = tables(n, m, w); sums[m] = h\n")
swap("t = rng.integers(0, P, (n,) * 5)\n", "pass\n")
swap("t = sum(t.transpose(p + (3, 4)) for p in itertools.permutations(range(3))) % P\n", "pass\n")
swap("t = (t + t.transpose(0, 1, 2, 4, 3)) % P; t = np.where", "t = np.where")
swap("run(7, [2, 3]); run(9, [1, 2, 3, 4, 5])", "run(9, [1, 2, 3, 4, 5])")
sums = {}
exec(src, dict(globals()))
out = open(sys.argv[1]).read()
printed = {int(a): b for a, b in re.findall(r"^n=9 m=(\d+) .*tensors=([0-9a-f]+)", out, re.M)}
print("check sums equal to the author's output:", {m: printed[m] == sums[m] for m in sums})
