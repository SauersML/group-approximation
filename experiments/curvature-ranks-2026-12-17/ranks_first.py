import hashlib
import itertools
import os
import random
import resource
import signal
import sys
import time
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
P = 2147483629

def is_prime(q):
    if q < 2:
        return False
    d = 2
    while d * d <= q:
        if q % d == 0:
            return False
        d += 1
    return True

def rank_mod(rows, ncols):
    a = np.zeros((len(rows), ncols), dtype=np.int64)
    for r, row in enumerate(rows):
        for c, v in row.items():
            a[r, c] = v % P
    rank = 0
    for c in range(ncols):
        nz = np.nonzero(a[rank:, c])[0]
        if len(nz) == 0:
            continue
        piv = rank + int(nz[0])
        if piv != rank:
            a[[rank, piv]] = a[[piv, rank]]
        inv = pow(int(a[rank, c]), P - 2, P)
        a[rank, c:] = a[rank, c:] * inv % P
        below = rank + 1 + np.nonzero(a[rank + 1:, c])[0]
        if len(below):
            f = a[below, c].copy()
            a[below, c:] = (a[below, c:] - f[:, None] * a[rank, c:][None, :] % P) % P
        rank += 1
        if rank == len(rows):
            break
    return rank

def rank_without(rows, ncols, gone):
    keep = {c: k for k, c in enumerate((c for c in range(ncols) if c not in gone))}
    return rank_mod([{keep[c]: v for c, v in row.items() if c in keep} for row in rows], len(keep))

class Example:

    def __init__(self, n, m, seed):
        k = n // 2
        self.I = [w for w in range(-k, k + 1) if w != 0 or n % 2 == 1]
        assert len(self.I) == n
        self.inI = set(self.I)
        self.n, self.m, self.seed = (n, m, seed)
        self.rng = random.Random('%d/%d/%d' % (n, m, seed))
        self.u, self.t = ({}, {})

    def entry(self, kind, key):
        text = ' '.join(map(str, (self.seed, kind, self.n, self.m) + key))
        return int.from_bytes(hashlib.sha256(text.encode()).digest()[:8], 'big') % P

    def tensor_hash(self):
        h, I, m = (hashlib.sha256(), self.I, self.m)
        pairs = list(itertools.combinations_with_replacement(I, 2))
        for b, i in pairs:
            for c in I:
                j = m - b - i - c
                if j in self.inI and c <= j:
                    h.update(('U %d %d %d %d %d\n' % (b, i, c, j, self.U(b, i, c, j))).encode())
        for a, b, i in itertools.combinations_with_replacement(I, 3):
            for c in I:
                j = m - a - b - i - c
                if j in self.inI and c <= j:
                    h.update(('T %d %d %d %d %d %d\n' % (a, b, i, c, j, self.T(a, b, i, c, j))).encode())
        return h.hexdigest()

    def U(self, b, i, c, j):
        if b + i + c + j != self.m:
            return 0
        key = (min(b, i), max(b, i), min(c, j), max(c, j))
        if key not in self.u:
            self.u[key] = self.entry('U', key)
        return self.u[key]

    def T(self, a, b, i, c, j):
        if a + b + i + c + j != self.m:
            return 0
        key = tuple(sorted((a, b, i))) + (min(c, j), max(c, j))
        if key not in self.t:
            self.t[key] = self.entry('T', key)
        return self.t[key]

    def R(self, b, c, i, j):
        if b + c + i + j != self.m or b == c or i == j:
            return 0
        U = self.U
        return (U(b, i, c, j) + U(c, j, b, i) - U(b, j, c, i) - U(c, i, b, j)) % P

    def S(self, a, b, c, i, j):
        if a + b + c + i + j != self.m or b == c or i == j:
            return 0
        T = self.T
        return (T(a, b, i, c, j) + T(a, c, j, b, i) - T(a, b, j, c, i) - T(a, c, i, b, j)) % P

    def act(self, row, var, nu, q, b, c, i, j, tag):
        for slot, old in enumerate((b, c, i, j)):
            k = nu + q + old
            if k not in self.inI or -k == old:
                continue
            args = [b, c, i, j]
            args[slot] = k
            r = self.R(*args)
            if r == 0:
                continue
            l = -k
            key, sign = ((tag, l, old), 1) if l < old else ((tag, old, l), -1)
            col = var[key]
            row[col] = (row.get(col, 0) + sign * r) % P

    def g3_row(self, var, nu, a, b, c, i, j):
        row = {}
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            k = x + nu
            if k in self.inI:
                s = self.S(k, y, z, i, j)
                if s:
                    col = var['E', k, x]
                    row[col] = (row.get(col, 0) + s) % P
            self.act(row, var, nu, x, y, z, i, j, x)
        return row

    def g3_all_rows(self, nu):
        I = self.I
        var = {}
        for x in I:
            if x + nu in self.inI:
                var['E', x + nu, x] = len(var)
        for x in I:
            for l, b in itertools.combinations(I, 2):
                if x + l + b == -nu:
                    var[x, l, b] = len(var)
        rows = []
        for a, b, c in itertools.combinations(I, 3):
            for i in I:
                j = self.m - nu - a - b - c - i
                if j in self.inI and i < j:
                    row = self.g3_row(var, nu, a, b, c, i, j)
                    if row:
                        rows.append(row)
        return (var, rows)

    def g3_block(self, nu):
        I = self.I
        var = {}
        for x in I:
            if x + nu in self.inI:
                var['E', x + nu, x] = len(var)
        for x in I:
            for l, b in itertools.combinations(I, 2):
                if x + l + b == -nu:
                    var[x, l, b] = len(var)
        if not var:
            return (0, 0)
        want = len(var) - (1 if nu == 0 else 0)
        target = self.m - nu
        rows, seen = ([], set())

        def add(a, b, c, i, j):
            key = (a, b, c, i, j)
            if key in seen:
                return
            seen.add(key)
            row = self.g3_row(var, nu, a, b, c, i, j)
            if nu == 0:
                assert sum((row.get(var['E', x, x], 0) for x in I)) % P == 0
            if row:
                rows.append(row)
        rank = 0
        if self.n > 12:
            for trial in range(4):
                goal = len(rows) + int(1.25 * len(var)) + 40
                for _ in range(400 * goal):
                    if len(rows) >= goal:
                        break
                    a, b, c = sorted(self.rng.sample(I, 3))
                    i = self.rng.choice(I)
                    j = target - a - b - c - i
                    if j in self.inI and i < j:
                        add(a, b, c, i, j)
                rank = rank_mod(rows, len(var))
                if rank >= want:
                    return (len(var), rank)
        for a, b, c in itertools.combinations(I, 3):
            for i in I:
                j = target - a - b - c - i
                if j in self.inI and i < j:
                    add(a, b, c, i, j)
        return (len(var), rank_mod(rows, len(var)))

    def level(self):
        k, blocks = (max(self.I), [])
        for nu in range(-3 * k, 3 * k + 1):
            var, rows = self.g3_all_rows(nu)
            if var:
                blocks.append((nu, var, rows, [c for v, c in var.items() if v[0] == 'E']))
        if all((rank_mod(rows, len(var)) == len(var) - (nu == 0) for nu, var, rows, _ in blocks)):
            return self.n
        best = -1
        for r in range(self.n):
            for nu, var, rows, ecols in blocks:
                for gone in itertools.combinations(ecols, max(len(ecols) - r, 0)):
                    if rank_without(rows, len(var), gone) < len(var) - len(gone):
                        return best
            best = r
        return best

    def g3(self):
        k, unknowns, total, why = (max(self.I), 0, 0, '')
        for nu in sorted(range(-3 * k, 3 * k + 1), key=abs):
            size, rank = self.g3_block(nu)
            unknowns += size
            total += rank
            if size and rank != size - (nu == 0):
                why = why or 'G3 fails at weight %d (%d unknowns, rank %d)' % (nu, size, rank)
                if self.n > 12:
                    break
        return (why, unknowns, total)

    def g2(self):
        I, k = (self.I, max(self.I))
        for s in I:
            for nu in range(-2 * k, 2 * k + 1):
                var = {}
                for l, b in itertools.combinations(I, 2):
                    if l + b == -nu:
                        var[0, l, b] = len(var)
                if not var:
                    continue
                rows, rank = ([], 0)
                quads = [(b, c, i, self.m - nu - b - c - i) for b, c in itertools.combinations(I, 2) for i in I]
                self.rng.shuffle(quads)
                goal = 2 * len(var) + 10
                for b, c, i, j in quads:
                    if j not in self.inI or i >= j or (s in (b, c) and s in (i, j)):
                        continue
                    row = {}
                    self.act(row, var, nu, 0, b, c, i, j, 0)
                    if row:
                        rows.append(row)
                    if len(rows) == goal:
                        rank = rank_mod(rows, len(var))
                        if rank == len(var):
                            break
                        goal *= 2
                if rank < len(var):
                    rank = rank_mod(rows, len(var)) if rows else 0
                if rank < len(var):
                    return 'G2 fails for s = %d at weight %d: %d unknowns, rank %d' % (s, nu, len(var), rank)
        return ''

    def selftest(self):
        r, I = (self.rng, self.I)
        for _ in range(300):
            a, b, c, i = (r.choice(I) for _ in range(4))
            j = self.m - b - c - i
            if j in self.inI:
                R = self.R
                assert (R(b, c, i, j) + R(c, b, i, j)) % P == 0
                assert R(b, c, i, j) == R(i, j, b, c)
                assert (R(b, c, i, j) + R(c, i, b, j) + R(i, b, c, j)) % P == 0
            j = self.m - a - b - c - i
            if j in self.inI:
                S = self.S
                assert (S(a, b, c, i, j) + S(b, c, a, i, j) + S(c, a, b, i, j)) % P == 0
                assert S(a, b, c, i, j) == S(a, i, j, b, c)
                assert (S(a, b, c, i, j) + S(a, c, i, b, j) + S(a, i, b, c, j)) % P == 0

class ConstantCurvature(Example):

    def R(self, b, c, i, j):
        g = lambda x, y: 1 if x + y == 0 else 0
        return (g(b, i) * g(c, j) - g(b, j) * g(c, i)) % P

def test_action(n):
    ex = ConstantCurvature(n, 0, 1)
    I = ex.I
    for nu in range(-2 * max(I), 2 * max(I) + 1):
        var = {}
        for l, b in itertools.combinations(I, 2):
            if l + b == -nu:
                var[0, l, b] = len(var)
        for b, c in itertools.combinations(I, 2):
            for i, j in itertools.combinations(I, 2):
                if b + c + i + j == -nu:
                    row = {}
                    ex.act(row, var, nu, 0, b, c, i, j, 0)
                    assert not any(row.values()), (nu, b, c, i, j, row)

def line(ex, start, g3text, why2):
    print('n=%d m=%d p=%d %s G2: %s tensors=%s seconds=%.1f' % (ex.n, ex.m, P, g3text, why2 or 'full rank %d for every s' % (ex.n * (ex.n - 1) // 2), ex.tensor_hash(), time.time() - start), flush=True)

def by_ranks(n, seed):
    test_action(n)
    levels, g2good = ({}, [])
    for m in range(1, 4 * (n // 2)):
        start = time.time()
        ex = Example(n, m, seed)
        ex.selftest()
        why2 = ex.g2()
        levels[m] = ex.level()
        _, unknowns, rank = ex.g3()
        if not why2:
            g2good.append(m)
        line(ex, start, 'G3: unknowns=%d rank=%d level=%d' % (unknowns, rank, levels[m]), why2)
    need = {r: (n - r + 2) // 2 for r in range(n)}
    need[n] = 1
    have = {r: sum((1 for v in levels.values() if v >= r)) for r in need}
    ok = all((have[r] >= need[r] for r in need)) and len(g2good) >= (n + 2) // 2
    print('n=%d by ranks: %s; needed %s, found %s; G2 needed %d, found %d' % (n, 'PROVED' if ok else 'NOT PROVED', need, have, (n + 2) // 2, len(g2good)), flush=True)
    return ok

def strong(n, seed):
    test_action(n)
    begin, need, good = (time.time(), (n + 2) // 2, [])
    for m in range(1, 4 * (n // 2)):
        start = time.time()
        ex = Example(n, m, seed)
        ex.selftest()
        why2 = ex.g2()
        why3, unknowns, rank = ex.g3()
        line(ex, start, 'G3: unknowns=%d rank=%d %s' % (unknowns, rank, why3 or 'good'), why2)
        if not why2 and (not why3):
            good.append(m)
        if len(good) >= need:
            break
    ok = len(good) >= need
    print('n=%d: %s; good positive weights %s, needed %d; seconds=%.1f' % (n, 'PROVED' if ok else 'NOT PROVED', good, need, time.time() - begin), flush=True)
    return ok

def main():
    args = sys.argv[1:]
    opts = {'--seed': 1, '--minutes': 40}
    for name in opts:
        if name in args:
            k = args.index(name)
            opts[name] = int(args[k + 1])
            del args[k:k + 2]
    ranks = '--ranks' in args
    dims = [int(x) for x in args if x != '--ranks']
    resource.setrlimit(resource.RLIMIT_AS, (3 * 10 ** 9, 3 * 10 ** 9))
    signal.alarm(60 * opts['--minutes'])
    assert is_prime(P)
    print('python %s numpy %s' % (sys.version.split()[0], np.__version__), flush=True)
    bad = [n for n in dims if not (by_ranks if ranks else strong)(n, opts['--seed'])]
    sys.exit('not proved: %s' % bad if bad else 0)
if __name__ == '__main__':
    main()
