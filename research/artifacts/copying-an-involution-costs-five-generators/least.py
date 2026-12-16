"""TESTS IN SMALL CASES, NOT A PROOF.  How many letters does copying cost in the group of contracting-group-that-is-not-amenable.md?

G = <Q, m(Q)>, Q = Alt(X); m(q) is m(q) behind Y (N letters), q behind F (M letters; on the page M = N).  D(g) = g behind every y in Y.

PREDICTION, by hand, written before the first run (16 December 2026).
Conjugates: p m(r) p^-1 is m(r) behind p(Y) and r behind p(F).  A word with k letters from m(Q) and trivial root is a product of k of these.
 (P1) k = 1 is impossible.  k = 2 works exactly if c^2 = 1 and N is even.  With Y = Y1 u Y2 (halves):
        D(c)    = [c behind Y1 u T, m(c) behind A] [c behind Y2 u T, m(c) behind A]         (the squares behind A and T vanish)
        D(m(c)) = [m(c) behind Y1 u T, c behind B] [m(c) behind Y2 u T, c behind B]
      That is q m(c) q m(c) q, 5 letters, both times.  LEAST NUMBER: 5.
 (P2) k = 3, 7 letters: if N is even and r c^-1 r^-1 = c for some r in Q (sets 1, 2, 1; elements r, c, c^-1 r^-1), or if c^3 = 1 and 3 | N.
      So 7 is least for c^2 != 1, N even, c conjugate to its inverse.
 (P3) Repeated copying: only involutions are needed, all inner letters can be chosen as involutions, and D^l(s) has at most
      const * 4^l letters.  So the theorem would hold for even N > 16, N = 18, and with M = N/2 for |X| >= 2N = 36.
Level 2 of the tree cannot decide this: there m(c) behind Y is invisible.  So the search below uses the exact word problem of G.

Run: python3 -S least.py 1|2|3|4|5|6|7   (parts 4 to 7 were added after the first run)
Later note: for amenability (P3) see three-marked-letters-are-not-amenable, which needs no cheap copies."""
import itertools, random, sys, time
from functools import lru_cache
random.seed(7); bad = 0


def say(ok, *words):
    global bad
    bad += not ok; print('ok   ' if ok else 'FAILS', *words, flush=True)


mul = lambda p, q: tuple([p[i] for i in q])            # p after q
def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p): r[j] = i
    return tuple(r)
def even(p):
    seen, odd = set(), 0
    for i in range(len(p)):
        c = 0
        while i not in seen: seen.add(i); i = p[i]; c += 1
        odd += c > 0 and c % 2 == 0
    return odd % 2 == 0
def order(p):
    k, q, one = 1, p, tuple(range(len(p)))
    while q != one: q = mul(p, q); k += 1
    return k


# ---------------------------------------------------------------- automorphisms as permutations of all words of length d
class Tree:
    def __init__(self, N, M, n): self.N, self.M, self.n = N, M, n; self.Y, self.F = range(N), range(N, N+M); self.one = tuple(range(n))
    def root(self, q, d): b = self.n ** (d-1); return [q[x] * b + w for x in range(self.n) for w in range(b)]
    def behind(self, parts, d):                        # parts: letter -> permutation of the words of length d-1
        b = self.n ** (d-1); return [x * b + (parts[x][w] if x in parts else w) for x in range(self.n) for w in range(b)]
    def m(self, q, d):
        if d == 0: return [0]
        if d == 1: return list(range(self.n))
        a, b = self.m(q, d-1), self.root(q, d-1); parts = {y: a for y in self.Y}; parts.update({f: b for f in self.F}); return self.behind(parts, d)
    def D(self, g, d): return self.behind({y: g for y in self.Y}, d)
    def value(self, word, d):                          # word = [(0, q) or (1, r) for m(r)], the last letter acts first
        out = list(range(self.n ** d)); cache = {}
        for l in reversed(word):
            if l not in cache: cache[l] = (self.m if l[0] else self.root)(l[1], d)
            g = cache[l]; out = [g[i] for i in out]
        return out
    def lift(self, A, B):                              # an even permutation with Y -> A, F -> B
        A, B = sorted(A), sorted(B); q = A + B + [x for x in range(self.n) if x not in A and x not in B]
        if not even(q): q[0], q[1] = q[1], q[0]
        assert even(q) and set(q[:self.N]) == set(A); return tuple(q)


def part_1():
    for N in (2, 3, 4):
        n = 3 * N; t = Tree(N, N, n); Y, F, R = list(range(N)), list(range(N, 2*N)), list(range(2*N, n)); good = True; runs = {2: 40, 3: 12, 4: 3}[N]
        z, z1, z2 = t.lift(Y, R), t.lift(R, Y), t.lift(F, Y)
        for _ in range(runs):
            a, b = [t.lift(*(lambda s: (s[:N], s[N:2*N]))(random.sample(range(n), n))) for _ in 'ab']
            g = random.sample(range(n), n); g = tuple(g) if even(g) else tuple([g[1], g[0]] + g[2:]); a = mul(g, a)
            c = mul(mul(a, b), mul(inv(a), inv(b))); z3 = mul(inv(z1), z2)
            w8 = [(1, a), (0, z), (1, b), (0, inv(z)), (1, inv(a)), (0, z), (1, inv(b)), (0, inv(z))]
            w9 = [(0, z1), (1, a), (0, z3), (1, b), (0, inv(z3)), (1, inv(a)), (0, z3), (1, inv(b)), (0, inv(z2))]
            good &= t.value(w8, 4) == t.D(t.m(c, 3), 4) and t.value(w9, 4) == t.D(t.root(c, 3), 4)
        say(good, '(1.1), N = %d, |X| = %d: 8 letters for D(m(c)), 9 for D(c), on all %d words of length 4, %d random pairs a, b' % (N, n, n**4, runs))
        w9[1] = (1, inv(a)) if a != inv(a) else (1, b)
        say(t.value(w9, 4) != t.D(t.root(c, 3), 4), '      and one wrong letter is noticed')


# ---------------------------------------------------------------- the exact word problem, and the search for the least k
class Words:
    def __init__(self, N, M, n):
        self.Y, self.F, self.n, self.one = set(range(N)), set(range(N, N+M)), n, tuple(range(n)); self.memo = {}
        self.Q = [p for p in itertools.permutations(range(n)) if even(p)]
    def trivial(self, word):
        w = []
        for k, q in word:
            if w and w[-1][0] == k: q = mul(w.pop()[1], q)
            if q != self.one: w.append((k, q))         # (after a cancellation the neighbours meet at the next letter)
        w = tuple(w)
        if any(a[0] == b[0] for a, b in zip(w, w[1:])): return self.trivial(w)
        if not w: return True
        r = self.one
        for k, q in w:
            if k == 0: r = mul(r, q)
        if r != self.one or len(w) == 1: return False
        if w not in self.memo:
            ok = True
            for x in range(self.n):
                s, u = [], x
                for k, q in reversed(w):
                    if k == 0: u = q[u]
                    elif u in self.Y: s.append((1, q))
                    elif u in self.F: s.append((0, q))
                if not self.trivial(s[::-1]): ok = False; break
            self.memo[w] = ok
        return self.memo[w]


def solvable(need, patterns, points):                  # nonnegative numbers of patterns with sum = need; exactly `points` patterns, or any number (None)
    @lru_cache(None)
    def go(need, i, left):
        if not any(need) and not left: return True
        if i == len(patterns) or left == 0: return False
        p = patterns[i]; new = tuple(a - b for a, b in zip(need, p))
        return go(need, i+1, left) or (min(new) >= 0 and go(new, i, None if left is None else left - 1))
    return go(need, 0, points)


@lru_cache(None)
def letters(k, inside, outside, N, M):
    """least number of letters if the letters of Y may have the patterns `inside`, the others `outside`; None if impossible.
    A pattern says for each of the k conjugates: 1 = in p(Y), 2 = in p(F), 0 = in neither.  X may be as large as one likes."""
    best = None
    count = lambda p: tuple([int(a == 1) for a in p] + [int(a == 2) for a in p])
    def possible(ins, outs):
        out = [count(p) for p in outs if any(p)]; ins = [count(p) for p in ins]; total = (N,) * k + (M,) * k; seen = set()
        for choice in itertools.combinations_with_replacement(ins, N):
            v = tuple(t - sum(c) for t, c in zip(total, zip(*choice)))
            if min(v) >= 0 and v not in seen:
                seen.add(v)
                if not any(v) or solvable(v, tuple(out), None): return True
        return False
    if not possible(inside, outside): return None
    first, last = [[p for p in inside if p[j] == 1] for j in (0, k-1)]
    both = [p for p in first if p[k-1] == 1]
    if both and k > 1 and possible(both, [p for p in outside if p[0] == p[k-1]]): return 2*k - 1
    if (first and possible(first, outside)) or (last and possible(last, outside)): return 2*k
    return 2*k + 1


def least(W, c, marked, k, sizes):
    """least number of letters with exactly k letters from m(Q), for D(c) or D(m(c)); all choices of r_1..r_k, for each (N, M) in sizes"""
    target = [(1, inv(c))] if marked else [(0, inv(c))]; roots = {W.one} if marked else {W.one, c}
    best = dict.fromkeys(sizes); pats = list(itertools.product((0, 1, 2), repeat=k)); nontrivial = [q for q in W.Q if q != W.one]
    for rs in itertools.product(nontrivial, repeat=k-1):
        subs = {W.one}
        for r in rs: subs |= {mul(s, r) for s in subs}
        for last in {mul(inv(s), t) for s in subs for t in roots} - {W.one}:      # some letter lies in the last p(F), and its root must fit
            r = rs + (last,); prod = {(): W.one}; ins, outs = [], []
            for p in pats:
                key = tuple(i for i in range(k) if p[i] == 2)
                if key not in prod: prod[key] = mul(prod[key[:-1]] if key[:-1] in prod else W.one, r[key[-1]]) if len(key) < 2 or key[:-1] in prod else None
                q = prod[key]
                if q is None:
                    q = W.one
                    for i in key: q = mul(q, r[i])
                    prod[key] = q
                if q not in roots: continue
                word = [(int(a == 1), r[i]) for i, a in enumerate(p) if a]
                if q == W.one and W.trivial(word): outs.append(p)
                if W.trivial(word + target): ins.append(p)
            if not ins: continue
            for s in sizes:
                l = letters(k, tuple(ins), tuple(outs), *s)
                if l and (best[s] is None or l < best[s]): best[s] = l
    return best


def part_2():
    N, M, n = 2, 2, 5; W = Words(N, M, n); start = time.process_time()
    say(W.trivial([(0, (1, 0, 3, 2, 4)), (1, W.Q[7]), (0, (1, 0, 3, 2, 4)), (1, inv(W.Q[7]))]), 'word problem: a permutation that keeps Y and F commutes with m(Q)')
    stab = [g for g in itertools.permutations(range(n)) if {g[y] for y in W.Y} == W.Y and {g[f] for f in W.F} == W.F]
    left, reps = set(W.Q) - {W.one}, []
    while left: c = min(left); reps.append(c); left -= {mul(mul(g, c), inv(g)) for g in stab}
    sizes = [(1, 1), (2, 2), (3, 3), (4, 4), (2, 1), (4, 2), (6, 6)]; table = {}
    for c in reps:
        for marked in (0, 1):
            for k in (1, 2, 3):
                for s, l in least(W, c, marked, k, tuple(sizes)).items():
                    key = (order(c), marked, s); table.setdefault(key, {}).setdefault(c, []).append(l)
    print('      all c in A_5 up to symmetry (%d), all r_1..r_k in A_5, k <= 3; "-" = no word with k <= 3, so at least 7 letters' % len(reps))
    for o in (2, 3, 5):
        for marked in (0, 1):
            row, good = [], True
            for s in sizes:
                v = {min([l for l in x if l] or [99]) for x in table[o, marked, s].values()}
                want = 5 if o == 2 and s[0] % 2 == 0 else 7 if s[0] % 2 == 0 or (o == 3 and s[0] % 3 == 0) else 99
                good &= v == {want}; row.append('N=%d,M=%d: %s' % (s[0], s[1], '/'.join('-' if x == 99 else str(x) for x in sorted(v))))
            say(good, 'order %d, %s:  ' % (o, 'D(m(c))' if marked else 'D(c)   '), ';  '.join(row))
    print('      %.1f CPU seconds' % (time.process_time() - start))


# ---------------------------------------------------------------- repeated copying with involutions
def as_involutions(q):                                 # q as a product of few even involutions
    one = tuple(range(len(q)))
    if q == one: return []
    if mul(q, q) == one: return [q]
    for tries in range(100000):
        extra = [] if tries < 300 else [rand_involution(len(q))]; p = q
        for e in extra: p = mul(p, e)
        a = list(one); seen = set()                    # reflect every cycle of p: a p a = p^-1
        for i in range(len(q)):
            if i in seen: continue
            cyc = [i]
            while p[cyc[-1]] != i: cyc.append(p[cyc[-1]])
            seen |= set(cyc); s = random.randrange(len(cyc))
            for j, x in enumerate(cyc): a[x] = cyc[(s - j) % len(cyc)]
        a = tuple(a); b = mul(a, p)
        if even(a) and even(b) and mul(b, b) == one: return [x for x in (a, b) if x != one] + extra
def rand_involution(n):
    while True:
        s = random.sample(range(n), n); q = list(range(n)); k = 2 * random.randrange(1, n // 4 + 1)
        for i in range(k): q[s[2*i]], q[s[2*i+1]] = s[2*i+1], s[2*i]
        return tuple(q)


def copy(t, word):
    """word = [q0, (i1, q1), (i2, q2), ...] stands for q0 m(i1) q1 m(i2) q2 ...; all i and all inner q are even involutions.  Returns such a word for D(word)."""
    N, M, n = t.N, t.M, t.n; Y1, Y2, O = list(range(N//2)), list(range(N//2, N)), list(range(N, n))
    A = O[:N]; TB = O[N:N+M-N//2]; B = A[:M]; TA = TB + A[M:]; assert len(TB) == M - N//2 and len(TA) == N//2
    frames = {0: [(A, Y1+TB), (A, Y2+TB)], 1: [(Y1+TA, B), (Y2+TA, B)]}
    seq = [(0, i) for i in as_involutions(word[0])]
    for j, (i, q) in enumerate(word[1:]):
        seq.append((1, i)); seq += [(0, x) for x in as_involutions(q)]
    conj, end, old = [], 1, None
    for kind, i in seq:
        a = 1 - end if kind == old or old is None else end
        conj += [(frames[kind][a], i), (frames[kind][1-a], i)]; end, old = 1-a, kind
    p = t.lift(*conj[0][0]); out = [p]; X = [set(t.Y), set(t.F), set(range(N+M, n))]
    for j, (_, i) in enumerate(conj):
        if j + 1 == len(conj): out.append((i, inv(p))); break
        back = inv(p); new = [{back[x] for x in s} for s in conj[j+1][0]]; new.append(set(range(n)) - new[0] - new[1])
        q = list(range(n)); swaps = 0
        for u in range(3):
            for v in range(u):
                P, R = sorted(X[u] & new[v]), sorted(X[v] & new[u]); assert len(P) == len(R), 'the letter cannot be an involution'
                for x, y in zip(P, R): q[x], q[y] = y, x; swaps += 1
        if swaps % 2:
            x, y = next(sorted(X[u] & new[u])[:2] for u in range(3) if len(X[u] & new[u]) > 1); q[x], q[y] = y, x
        q = tuple(q); assert even(q) and mul(q, q) == t.one; out.append((i, q)); p = mul(p, q)
    return out


def flat(t, word):
    out = [(0, word[0])]
    for i, q in word[1:]: out += [(1, i), (0, q)]
    return [l for l in out if l[1] != t.one]


def part_3():
    for N, M, n, deep in [(2, 2, 5, 4), (2, 2, 6, 3), (4, 4, 10, 2), (4, 2, 8, 3), (6, 3, 12, 1)]:
        t = Tree(N, M, n); i = rand_involution(n)
        for marked in (0, 1):
            word = [t.one, (i, t.one)] if marked else [i]; counts, ms, good = [], [], True
            for l in range(1, deep + 5):
                word = copy(t, word); f = flat(t, word); counts.append(len(f)); ms.append(len(word) - 1)
                if l <= deep:
                    d = l + 1 + marked; g = t.m(i, 2) if marked else t.root(i, 1)
                    if n ** (d+1) * len(f) < 6e6: d += 1; g = t.m(i, 3) if marked else t.root(i, 2)
                    for e in range(d - l + 1, d + 1): g = t.D(g, e)
                    good &= t.value(f, d) == g
            good &= counts[0] == 5 and all(b <= 4*a + 14 for a, b in zip(ms, ms[1:]))
            say(good, 'N=%d, M=%d, |X|=%d: D^l(%s), l = 1..%d: letters %s; as permutations checked for l <= %d' % (N, M, n, 'm(i)' if marked else 'i', deep+4, counts, deep))
    t = Tree(2, 2, 6); c = (1, 2, 0, 3, 4, 5); word = copy(t, [(1, 0, 3, 2, 4, 5)]); word = [word[0]] + [(c, q) for _, q in word[1:]]
    say(t.value(flat(t, word), 3) != t.D(t.root(c, 2), 3), 'the same word with an element of order 3 in the place of the involution does not copy')


def part_4():
    """The easy version, added after parts 1-3 had run.  M = N even, |X| >= 5N/2, halves Y = Y1 u Y2, F = F1 u F2, and R1, R2, disjoint from Y, F.
    z1 = (Y1 F1)(Y2 R1), z2 = (Y2 F1)(Y1 R1), w1 = (Y2 R1), w2 = (Y1 R1); w1, w2 times a transposition inside F if N/2 is odd.
    For every involution i of Q:  D(i) = z1 m(i) z1z2 m(i) z2  and  D(m(i)) = w1 m(i) w1 w2 m(i) w2;  z1, z2, z1z2, w1, w2 are involutions in Q."""
    def swap(n, *pairs):
        q = list(range(n))
        for P, R in pairs:
            for x, y in zip(P, R): q[x], q[y] = y, x
        return tuple(q)
    for N, n, d, runs in [(2, 5, 5, 20), (2, 6, 4, 20), (4, 10, 4, 6), (4, 12, 3, 10), (6, 15, 3, 6), (18, 45, 3, 1)]:
        t = Tree(N, N, n); h = N // 2; Y1, Y2, F1, R1 = [list(range(a, a+h)) for a in (0, h, N, 2*N)]; f = [([N], [N+1])] if h % 2 else []
        z1, z2, w1, w2 = swap(n, (Y1, F1), (Y2, R1)), swap(n, (Y2, F1), (Y1, R1)), swap(n, (Y2, R1), *f), swap(n, (Y1, R1), *f); z3 = mul(z1, z2)
        good = all(even(q) and order(q) == 2 for q in (z1, z2, z3, w1, w2))
        for _ in range(runs):
            i = rand_involution(n); good &= t.value([(0, z1), (1, i), (0, z3), (1, i), (0, z2)], d) == t.D(t.root(i, d-1), d)
            good &= t.value([(0, w1), (1, i), (0, w1), (0, w2), (1, i), (0, w2)], d) == t.D(t.m(i, d-1), d)
        say(good, 'all letters involutions: D(i) in 5, D(m(i)) in 6 letters; N = %d, |X| = %d, all %d words of length %d' % (N, n, n**d, d))


def part_5():
    """The case of the drawing, added later: N = M = 18, |X| = 45.  D^l(i) for l = 1, 2 as permutations of all words of length 3, and the number of letters."""
    t = Tree(18, 18, 45); i = rand_involution(45); word, counts, good = [i], [], True
    for l in range(1, 7):
        word = copy(t, word); counts.append(len(flat(t, word)))
        if l <= 2:
            g = t.root(i, 3 - l)
            for e in range(4 - l, 4): g = t.D(g, e)
            good &= t.value(flat(t, word), 3) == g
    say(good and counts[0] == 5, 'N = 18, |X| = 45: letters for D^l(i), l = 1..6:', counts, ' places:', [18 ** l for l in range(1, 7)], ' (l = 1, 2 checked on all words of length 3)')


def swap_blocks(n, *pairs):
    q = list(range(n))
    for P, R in pairs:
        for x, y in zip(P, R): q[x], q[y] = y, x
    return tuple(q)


def easy_words(t, i, z1, z2, w1, w2, d):
    good = t.value([(0, z1), (1, i), (0, mul(z1, z2)), (1, i), (0, z2)], d) == t.D(t.root(i, d-1), d)
    return good and t.value([(0, w1), (1, i), (0, w1), (0, w2), (1, i), (0, w2)], d) == t.D(t.m(i, d-1), d)


def part_6():
    """Added later: four blocks Y1, Y2, F, R of N/2 letters each, so |F| = N/2 and |X| = 2N (or more).  (a) the words with 5 and 6 letters,
    z1 = (Y1 F)(Y2 R), z2 = (Y2 F)(Y1 R), w1 = (Y2 R), w2 = (Y1 R), the last two times a transposition inside F if N/2 is odd;
    (b) the square: the swaps (Y1 Y2), (Y1 F), (Y2 F), times a transposition inside R if N/2 is odd, connect the four arrangements; (c) D^l(i), l = 1, 2."""
    for N, n, d, runs in [(4, 8, 4, 10), (4, 9, 4, 6), (6, 12, 4, 3), (18, 36, 3, 2)]:
        t = Tree(N, N//2, n); b = N // 2; Y1, Y2, F, R = [list(range(a, a+b)) for a in (0, b, N, N+b)]; f, r = [[([B[0]], [B[1]])] if b % 2 else [] for B in (F, R)]
        z1, z2, w1, w2 = swap_blocks(n, (Y1, F), (Y2, R)), swap_blocks(n, (Y2, F), (Y1, R)), swap_blocks(n, (Y2, R), *f), swap_blocks(n, (Y1, R), *f)
        good = all(even(q) and order(q) == 2 for q in (z1, z2, mul(z1, z2), w1, w2)) and all(easy_words(t, rand_involution(n), z1, z2, w1, w2, d) for _ in range(runs))
        say(good, 'four blocks, N = %d, |X| = %d: D(i) in 5 and D(m(i)) in 6 letters, all involutions, all %d words of length %d' % (N, n, n**d, d))
        V = {'1': (F+R, Y1), '2': (F+R, Y2), "1'": (Y1+R, F), "2'": (Y2+R, F)}; ok = True
        for u, v, P, S in [('1', '2', Y1, Y2), ("1'", "2'", Y1, Y2), ('1', "1'", Y1, F), ('2', "2'", Y2, F)]:
            w = swap_blocks(n, (P, S), *r); ok &= even(w) and order(w) == 2 and all({w[x] for x in V[u][e]} == set(V[v][e]) and {w[x] for x in V[v][e]} == set(V[u][e]) for e in (0, 1))
        say(ok, '      the four sides of the square are even involutions')
    t = Tree(18, 9, 36); i = rand_involution(36); word, counts, good = [i], [], True
    for l in range(1, 7):
        word = copy(t, word); counts.append(len(flat(t, word)))
        if l <= 2:
            g = t.root(i, 3 - l)
            for e in range(4 - l, 4): g = t.D(g, e)
            good &= t.value(flat(t, word), 3) == g
    say(good, 'N = 18, |X| = 36: letters of Q u m(Q) for D^l(i), l = 1..6:', counts, ' (l = 1, 2 checked on all words of length 3)')


def part_7():
    """Added later, for a note of ga-cite-exist: five letters 1..5, Y = {1,2}, F = {3,4}, z1 = (13)(25), z2 = (23)(15), w1 = (25)(34), w2 = (15)(34),
    all 15 involutions of Alt(5); then ten letters, two copies of this side by side, Q = Alt(5) x Alt(5), all 255 elements of order 2."""
    S = lambda *c: swap_blocks(5, *[([a-1], [b-1]) for a, b in c]); zs = S((1, 3), (2, 5)), S((2, 3), (1, 5)), S((2, 5), (3, 4)), S((1, 5), (3, 4))
    I = [q for q in itertools.permutations(range(5)) if even(q) and order(q) <= 2]; two = lambda g, h: g + tuple([x + 5 for x in h]); one = tuple(range(5))
    say(all(q in I for q in zs + (mul(zs[0], zs[1]),)) and len(I) == 16, 'five letters: z1, z2, z1z2, w1, w2 are even involutions')
    t = Tree(2, 2, 5); say(all(easy_words(t, i, *zs, 4) for i in I if i != one), 'five letters: both words, all 15 involutions, all 625 words of length 4')
    t = Tree(4, 4, 10); t.Y, t.F = [0, 1, 5, 6], [2, 3, 7, 8]; zz = [two(z, z) for z in zs]
    say(all(easy_words(t, two(g, h), *zz, 3) for g in I for h in I if (g, h) != (one, one)), 'ten letters, Y = {1,2} twice, F = {3,4} twice: both words, all 255 elements of order 2, all 1000 words of length 3')


{'1': part_1, '2': part_2, '3': part_3, '4': part_4, '5': part_5, '6': part_6, '7': part_7}[sys.argv[1]]()
print('ALL OK' if not bad else '%d FAILURES' % bad)
