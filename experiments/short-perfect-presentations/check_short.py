"""Settle every presentation of a perfect group of a given length.

usage: python3 check_short.py LENGTH [LENGTH ...]

Length = number n of generators + total length S of the relators. A perfect group
needs n relators of length >= 3 that are independent mod 2, so LENGTH >= 4n.
Letters are 0..2n-1, x ^ 1 is the inverse of x.

Listed are all sets of different cyclically reduced relators, each up to cyclic order
and inversion, one of the shortest ones also up to signed permutations of the
generators. Left out are only relators of length 1, and of length 2 with two different
generators: they give a shorter presentation. No generator is eliminated.

Each perfect presentation gets a coset enumeration over the trivial subgroup, so the
number of cosets is the order. If it does not close within the limits, a transitive
action on 2 to 7 points is searched and checked. What is left is printed as open.

Second program, written separately from perfect_enum.py. Lengths up to 16 take about
ten seconds together, length 17 about a minute.
"""
import sys
import time
from itertools import permutations, product

START = time.time()
MAX_SECONDS = 570
LIMITS = (1000, 10000)


def cyclic_words(n, length):
    out = []

    def grow(word):
        if len(word) == length:
            if length == 1 or word[0] != word[-1] ^ 1:
                out.append(tuple(word))
            return
        for x in range(2 * n):
            if not word or word[-1] != x ^ 1:
                grow(word + [x])

    grow([])
    return out


def canon(word):
    inverse = tuple(x ^ 1 for x in reversed(word))
    return min(w[i:] + w[:i] for w in (word, inverse) for i in range(len(word)))


def symmetries(n):
    for perm in permutations(range(n)):
        for signs in product((0, 1), repeat=n):
            yield [2 * perm[x // 2] + ((x & 1) ^ signs[x // 2]) for x in range(2 * n)]


def orbit_reps(words, syms):
    return sorted({min(canon(tuple(s[x] for x in w)) for s in syms) for w in words})


def row(word, n):
    r = [0] * n
    for x in word:
        r[x // 2] += -1 if x & 1 else 1
    return r


def perfect(rows, n):
    """The rows span Z^n: integer elimination, all pivots 1."""
    rows = [list(r) for r in rows]
    for col in range(n):
        while True:
            live = [r for r in rows if r[col]]
            if not live:
                return False
            pivot = min(live, key=lambda r: abs(r[col]))
            if len(live) == 1:
                break
            for r in live:
                if r is not pivot:
                    q = r[col] // pivot[col]
                    for j in range(n):
                        r[j] -= q * pivot[j]
        if abs(pivot[col]) != 1:
            return False
        rows = [r for r in rows if r is not pivot]
    return True


def order(n, relators, limit):
    k = 2 * n
    table = [[None] * k]
    p = [0]

    def rep(c):
        while p[c] != c:
            p[c] = p[p[c]]
            c = p[c]
        return c

    def coincide(a, b):
        queue = []

        def merge(u, v):
            u, v = rep(u), rep(v)
            if u != v:
                lo, hi = min(u, v), max(u, v)
                p[hi] = lo
                queue.append(hi)

        merge(a, b)
        i = 0
        while i < len(queue):
            g = queue[i]
            i += 1
            for x in range(k):
                d = table[g][x]
                if d is None:
                    continue
                table[g][x] = None
                if table[d][x ^ 1] == g:
                    table[d][x ^ 1] = None
                m, v = rep(g), rep(d)
                if table[m][x] is not None:
                    merge(v, table[m][x])
                elif table[v][x ^ 1] is not None:
                    merge(m, table[v][x ^ 1])
                else:
                    table[m][x] = v
                    table[v][x ^ 1] = m

    def define(c, x):
        d = len(table)
        table.append([None] * k)
        p.append(d)
        table[c][x] = d
        table[d][x ^ 1] = c

    def scan(c, w):
        f, b, i, j = c, c, 0, len(w) - 1
        while True:
            while i <= j and table[f][w[i]] is not None:
                f = table[f][w[i]]
                i += 1
            if i > j:
                if f != b:
                    coincide(f, b)
                return
            while j >= i and table[b][w[j] ^ 1] is not None:
                b = table[b][w[j] ^ 1]
                j -= 1
            if j < i:
                coincide(f, b)
                return
            if j == i:
                table[f][w[i]] = b
                table[b][w[i] ^ 1] = f
                return
            define(f, w[i])

    c = 0
    while c < len(table):
        if len(table) > limit:
            return None
        for w in relators:
            if p[c] != c:
                break
            scan(c, w)
        if p[c] == c:
            for x in range(k):
                if table[c][x] is None:
                    define(c, x)
        c += 1
    return sum(1 for c in range(len(table)) if p[c] == c)


def action(n, relators, most):
    """A transitive action on 2..most points as a table, or None."""
    k = 2 * n
    table = [[None] * k for _ in range(most)]

    def clash(used):
        for w in relators:
            for c in range(used):
                f, i = c, 0
                while i < len(w) and table[f][w[i]] is not None:
                    f = table[f][w[i]]
                    i += 1
                if i == len(w):
                    if f != c:
                        return True
                    continue
                b, j = c, len(w) - 1
                while j > i and table[b][w[j] ^ 1] is not None:
                    b = table[b][w[j] ^ 1]
                    j -= 1
                if i == j and table[b][w[j] ^ 1] is not None:
                    return True
        return False

    def fill(used):
        for c in range(used):
            for x in range(k):
                if table[c][x] is not None:
                    continue
                for d in range(min(used + 1, most)):
                    if table[d][x ^ 1] is None:
                        table[c][x] = d
                        table[d][x ^ 1] = c
                        now = max(used, d + 1)
                        size = 0 if clash(now) else fill(now)
                        if size:
                            return size
                        table[c][x] = None
                        table[d][x ^ 1] = None
                return 0
        return used if used > 1 else 0

    size = fill(1)
    return [line[:] for line in table[:size]] if size else None


def is_nontrivial_action(n, relators, table):
    """Every letter permutes the points, every relator fixes them, some letter moves one."""
    points = range(len(table))
    for x in range(2 * n):
        if any(table[table[c][x]][x ^ 1] != c for c in points):
            return False
    for w in relators:
        for c in points:
            d = c
            for x in w:
                d = table[d][x]
            if d != c:
                return False
    return any(table[c][x] != c for c in points for x in range(2 * n))


def show(word):
    return "".join("aAbBcCdDeEfF"[x] for x in word)


def run(n, total):
    """All perfect presentations with n generators and total relator length exactly total."""
    syms = list(symmetries(n))
    classes = {}
    # n relators have length >= 3, so none is longer than this:
    for length in range(2, total - 3 * (n - 1) + 1):
        words = cyclic_words(n, length)
        if length == 2:
            words = [w for w in words if w[0] == w[1]]
        classes[length] = sorted({canon(w) for w in words})
    everything = [w for length in sorted(classes) for w in classes[length]]
    rows = {w: row(w, n) for w in everything}
    orders, degrees, special, still_open = {}, {}, [], []

    def settle(relators):
        for limit in LIMITS:
            size = order(n, relators, limit)
            if size is not None:
                orders[size] = orders.get(size, 0) + 1
                if size > 1:
                    special.append((relators, "order %d" % size))
                return
        table = action(n, relators, 7)
        if table and is_nontrivial_action(n, relators, table):
            degrees[len(table)] = degrees.get(len(table), 0) + 1
            special.append((relators, "acts on %d points" % len(table)))
        else:
            still_open.append(relators)

    def extend(chosen, start, left):
        if time.time() - START > MAX_SECONDS:
            sys.exit("TIME LIMIT, incomplete")
        if left == 0:
            if len(chosen) >= n and perfect([rows[w] for w in chosen], n):
                settle(chosen)
            return
        for i in range(start, len(everything)):
            w = everything[i]
            if len(w) > left:
                break
            if w != chosen[0]:
                extend(chosen + [w], i + 1, left - len(w))

    for length in sorted(classes):
        first = next(i for i, w in enumerate(everything) if len(w) == length)
        for w in orbit_reps(classes[length], syms):
            extend([w], first, total - length)
    print("length", n + total, "n", n, "S", total,
          "perfect", sum(orders.values()) + sum(degrees.values()) + len(still_open),
          "orders", sorted(orders.items()),
          "not closed but acting on N points", sorted(degrees.items()),
          "open", [[show(w) for w in r] for r in still_open])
    if len(special) <= 20:
        for relators, what in special:
            print("   ", ", ".join(show(w) for w in relators), ":", what)
    sys.stdout.flush()


def main():
    a, A, b, B = 0, 1, 2, 3
    assert order(2, [(a, a), (b, b, b), (a, b, a, b)], 1000) == 6
    assert order(2, [(a, a), (b, b, b), (a, b) * 5], 5000) == 60
    assert order(2, [(a, a, B, A, B), (b, b, b, b, A, B, A)], 5000) == 120
    for length in map(int, sys.argv[1:]):
        for n in range(2, length // 4 + 1):
            run(n, length - n)
    print("finished,", round(time.time() - START, 1), "seconds")


if __name__ == "__main__":
    main()
