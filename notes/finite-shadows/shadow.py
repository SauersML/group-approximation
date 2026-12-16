"""TESTS IN SMALL CASES, NOT A PROOF.  Yes-or-no test for notes/finite-shadows/shadows.tex (commit aa8383d42).

The note: S = <a,b,c | c commutes with x_t = b^t a b^-t, t = 2^i, i in E>, S in W finitely presented, F free on w, p, q, w', p', q',
 (1) relators of W, commutators of p, q with the w's (both halves), (2) ap(a'p')^-1, bq(b'q')^-1, (3) delta = c c'^-1,
P = {(u,v) : u v^-1 in R}.  Claim: (y,y) -> alpha(y), words (1),(2) -> 1, (delta,1) -> rho_(2^j) in D_n = S_3 wr Z/n, n = 2^(j+1),
extends to P if and only if j is not in E.

Here E is finite.  Then S has finitely many relations, so W = S is allowed: this is the note's own list of words, with no stand-in.
PREDICTION: yes exactly for j not in E.   How each answer is made certain, without the note's argument:
 NO  (j in E): an explicit word in the generators of P that is trivial in F x F (checked by free reduction) and has a value != 1 in D_n.
 YES (j not in E): explicit permutations with phases (cube roots of 1), not the note's amalgam.  Basis: pairs (chi, psi), chi = +-e_k, psi in (Z/3)^n.
      v in V: phase chi(v);  c: phase psi(rho_(2^j));  a, b: tau_0, sigma on psi;  p, q: tau_0, sigma on chi;
      second half: the same after the change of basis psi -> psi - chi.
      Checked: (1) and (2) become 1, delta becomes rho_(2^j), and every generator acts on V as alpha says.  Then Phi(u,v) = pi(u v^-1) alpha(v)
      is the extension; this last step is also tried on random words.
NOT TESTED: infinite E, where W comes from Higman's theorem.          Pure Python.  Run: python3 -S shadow.py"""
import itertools, random, time
random.seed(3); bad = 0


def say(ok, *words):
    global bad
    bad += not ok; print('ok   ' if ok else 'FAILS', *words, flush=True)


# ---------------------------------------------------------------- words: lists of (letter, +1 or -1)
inv = lambda w: [(g, -e) for g, e in reversed(w)]
W = lambda s: [(x.rstrip('-'), -1 if x.endswith('-') else 1) for x in s.split()]
prime = lambda w: [(g + "'", e) for g, e in w]
def reduce_(w):
    out = []
    for g, e in w:
        if out and out[-1] == (g, -e): out.pop()
        else: out.append((g, e))
    return out
gens = ['a', 'b', 'c', 'p', 'q', "a'", "b'", "c'", "p'", "q'"]
x_ = lambda t: [('b', 1)] * t + [('a', 1)] + [('b', -1)] * t


def the_list(E):
    r = {}
    for half in (list, prime):
        h = '' if half is list else "'"
        for i in E: r['c,x', i, h] = half(W('c') + x_(2**i) + W('c-') + inv(x_(2**i)))
        for k in 'pq':
            for w in 'abc': r[k, w, h] = half(W(f'{k} {w} {k}- {w}-'))
    r['ap'] = W("a p p'- a'-"); r['bq'] = W("b q q'- b'-"); r['delta'] = W("c c'-"); return r


# ---------------------------------------------------------------- D_n: permutations of the 3n cards; card m of place i is 3i+m
pm = lambda g, h: tuple([g[i] for i in h])
def pi_(g):
    r = [0] * len(g)
    for i, j in enumerate(g): r[j] = i
    return tuple(r)
sigma = lambda n: tuple([(i + 3) % (3*n) for i in range(3*n)])
def tau(n, k): r = list(range(3*n)); r[3*k+1], r[3*k+2] = 3*k+2, 3*k+1; return tuple(r)
def rho(n, v):                                         # the product of the rho_k^(v_k)
    return tuple([3*k + (m + v[k]) % 3 for k in range(n) for m in range(3)])
unit = lambda n, k: tuple([int(i == k) for i in range(n)])
def alpha(n): one = tuple(range(3*n)); return {g: tau(n, 0) if g[0] == 'p' else sigma(n) if g[0] == 'q' else one for g in gens}
def value(im, w, one):
    out = one
    for g, e in w: out = pm(out, im[g] if e == 1 else pi_(im[g]))
    return out


# ---------------------------------------------------------------- NO: a relation of P that the choice breaks
def relation(t):
    """a word in d_y = (y,y) and e_r = (r,1), made of (1), (2) only, that equals (X delta X^-1 delta^-1, 1); uses the relator [c, x_t] with 2^i = t"""
    i = t.bit_length() - 1; out = []; d = lambda w: [(('d', g), e) for g, e in w]
    BQ, AP = W('b q'), W('a p'); X = BQ * t + AP + inv(BQ) * t; w = X + W("c c'-"); start = list(w)
    def put(k, old, new, e):                           # replace old by new at place k; e = P-word for (old new^-1, 1)
        nonlocal w
        assert w[k:k+len(old)] == old; out.extend(d(w[:k]) + e + d(inv(w[:k]))); w = w[:k] + new + w[k+len(old):]
    E = lambda name, s=1: [(('e', name), s)]
    def swap(k):                                       # neighbours, one of them p or q, the other one of a, b, c
        l1, l2 = w[k], w[k+1]; first = l1[0][0] in 'pq'; (P, e), (g, f) = (l1, l2) if first else (l2, l1); name = (P[0], g[0], g[1:])
        if (e, f) == (1, 1): z = E(name)
        elif (e, f) == (-1, 1): z = d([(P, -1)]) + E(name, -1) + d([(P, 1)])
        elif (e, f) == (1, -1): z = d([(g, -1)]) + E(name, -1) + d([(g, 1)])
        else: z = d([(P, -1), (g, -1)]) + E(name) + d([(g, 1), (P, 1)])
        put(k, [l1, l2], [l2, l1], z if first else inv(z))
    def pass_(k, h, sign):                             # X c^sign -> c^sign X at place k, for the half h ('' or "'")
        moves = []; m = len(X)
        for r in range(m):                             # bring p, q to the right of a, b
            for s in range(k, k + m - 1 - r):
                if w[s][0][0] in 'pq' and w[s+1][0][0] in 'ab': swap(s); moves.append(s)
        half = m // 2; c = [('c' + h, sign)]; x = [(g + h, e) for g, e in x_(t)]
        for s in range(k + m - 1, k + half - 1, -1): swap(s)
        z = E(('c,x', i, h), -1) if sign == 1 else d(inv([('c' + h, 1)])) + E(('c,x', i, h)) + d([('c' + h, 1)])
        put(k, x + c, c + x, z)
        for s in reversed(moves): swap(s + 1)
    def exchange(k, back):                             # X -> X' (or back)
        for r in range(2*t + 1):
            name, U = ('ap', AP) if r == t else ('bq', BQ); V = prime(U); s = -1 if back else 1
            old, new = (V, U) if back else (U, V)
            if r <= t: put(k + 2*r, old, new, E(name, s))
            else: put(k + 2*r, inv(old), inv(new), d(inv(old)) + E(name, -s) + d(old))
    pass_(0, '', 1); exchange(1, False); pass_(1, "'", -1); exchange(2, True)
    assert w == W("c c'-") + X; return out, X


def no(E, j):
    n = 2 ** (j+1); t = 2 ** j; R = the_list(E); word, X = relation(t); used = {g[1] for g, e in word if g[0] == 'e'}; d = lambda w: [(('d', g), e) for g, e in w]
    whole = word + inv(d(X) + [(('e', 'delta'), 1)] + d(inv(X)) + [(('e', 'delta'), -1)])
    first = [y for (k, g), e in whole for y in ([(g, e)] if k == 'd' else R[g] if e == 1 else inv(R[g]))]; second = [(g, e) for (k, g), e in whole if k == 'd']
    one = tuple(range(3*n)); im = {('d', g): v for g, v in alpha(n).items()}; im.update({('e', r): one for r in R}); im['e', 'delta'] = rho(n, unit(n, t))
    v = value(im, whole, one)
    return used <= set(R) and not reduce_(first) and not reduce_(second) and v != one and v == rho(n, [2 * x for x in unit(n, t)]), len(whole)


# ---------------------------------------------------------------- YES: permutations with phases
class Phases:
    def __init__(self, j):
        self.n = n = 2 ** (j+1); self.at = at = 2 ** j; m = 3 ** n; self.size = 2 * n * m; pw = [3**i for i in range(n)]
        psi = list(itertools.product(range(3), repeat=n)); psi = [p[::-1] for p in psi]             # psi[number], number = sum psi_i 3^i
        flip = [x + ((-p[0]) % 3 - p[0]) for x, p in enumerate(psi)]; turn = [(x % pw[n-1]) * 3 + x // pw[n-1] for x in range(m)]
        self.chi = [(k, s) for k in range(n) for s in (1, 2)]; cf = [self.chi.index((k, 3 - s if k == 0 else s)) for k, s in self.chi]; ct = [self.chi.index(((k+1) % n, s)) for k, s in self.chi]
        C, same, zero = range(2*n), list(range(m)), [0] * self.size
        both = lambda f, g: [f[c] * m + y for c in C for y in g]
        self.one = (list(range(self.size)), zero)
        g = {'a': (both(list(C), flip), zero), 'b': (both(list(C), turn), zero), 'c': (self.one[0], [p[at] for c in C for p in psi]), 'p': (both(cf, same), zero), 'q': (both(ct, same), zero)}
        shear = []                                     # (chi, psi) -> (chi, psi - chi)
        for c, (k, s) in enumerate(self.chi): shear += [c * m + x + ((p[k] - s) % 3 - p[k]) * pw[k] for x, p in enumerate(psi)]
        back = self.inverse((shear, zero))
        for y in 'abcpq': g[y + "'"] = self.mul(back, self.mul(g[y], (shear, zero)))
        self.g = {}; self.m = m
        for y in gens: self.g[y, 1] = g[y]; self.g[y, -1] = self.inverse(g[y])
    def mul(self, u, v): g, f = u; h, k = v; return [g[x] for x in h], [(y + f[x]) % 3 for x, y in zip(h, k)]
    def inverse(self, u):
        g, f = [0] * self.size, [0] * self.size
        for x, (y, z) in enumerate(zip(*u)): g[y] = x; f[y] = -z % 3
        return g, f
    def value(self, w):
        out = self.one
        for l in w: out = self.mul(out, self.g[l])
        return out
    def in_V(self, u):                                 # the vector v with phase chi(v) everywhere, or None
        if u[0] != self.one[0]: return None
        v = [u[1][self.chi.index((k, 1)) * self.m] for k in range(self.n)]
        return tuple(v) if u[1] == [y for k, s in self.chi for y in [s * v[k] % 3] * self.m] else None
    def acts_as_alpha(self):                           # g v g^-1 = alpha(g) v for all v:  the chi of g(b) is alpha(g) applied to the chi of b
        n = self.n; ok = True
        for y in gens:
            g = self.g[y, 1][0]
            for c, (k, s) in enumerate(self.chi):
                want = self.chi.index((k, 3 - s if k == 0 else s) if y[0] == 'p' else ((k+1) % n, s) if y[0] == 'q' else (k, s))
                ok &= all(x // self.m == want for x in g[c * self.m:(c+1) * self.m])
        return ok


def yes(Z, E):
    R = the_list(E); return all(Z.value(w) == Z.one for r, w in R.items() if r != 'delta') and Z.in_V(Z.value(R['delta'])) == unit(Z.n, Z.at)


def random_words(Z, E, runs, length):                  # the choice, multiplied out letter by letter, against Phi(u,v) = pi(u v^-1) alpha(v)
    R = the_list(E); n = Z.n; al = alpha(n); one = tuple(range(3*n)); ok = True; names = list(R); moved = 0
    for _ in range(runs):
        u, v, val = [], [], one
        for _ in range(length):
            e = random.choice((1, -1))
            if random.random() < .5: y = random.choice(gens); u, v = u + [(y, e)], v + [(y, e)]; g = al[y]
            else: r = random.choice(names + ['delta'] * 8); u = u + (R[r] if e == 1 else inv(R[r])); g = rho(n, unit(n, Z.at)) if r == 'delta' else one
            val = pm(val, g if e == 1 else pi_(g))
        z = Z.in_V(Z.value(reduce_(u + inv(v)))); ok &= z is not None and val == pm(rho(n, z), value(al, v, one)); moved += z is not None and any(z)
    return ok, moved


start = time.process_time(); table = {}
for j in range(3):
    n = 2 ** (j+1); Z = Phases(j)
    say(Z.acts_as_alpha() and Z.in_V(Z.one) == (0,) * n, 'n = %d: %d permutations with phases of %d basis vectors, V acts faithfully, every generator acts on V as alpha says' % (n, len(gens), Z.size))
    dies = {i: Z.value(the_list([i])['c,x', i, '']) == Z.one and Z.value(the_list([i])['c,x', i, "'"]) == Z.one for i in range(3)}
    base = yes(Z, [])
    for E in [E for r in range(4) for E in itertools.combinations(range(3), r)]:
        Y = base and all(dies[i] for i in E); N, length = no(E, j) if j in E else (False, 0)
        table[E, j] = 'yes' if Y and not N else 'no' if N and not Y else '??'
        if table[E, j] != ('no' if j in E else 'yes'): say(False, 'E =', E, 'j =', j, Y, N)
    if n < 8:
        for E in [E for r in range(4) for E in itertools.combinations(range(3), r) if j not in E]:
            ok, moved = random_words(Z, E, 25 if n == 2 else 10, 14); say(ok, '   E = %s: Phi agrees with the choice on random words of P (%d of them with a part in V)' % (set(E) or '{}', moved))
        D = {tuple(range(3*n))}; todo = list(D); three = [tau(n, 0), sigma(n), rho(n, unit(n, n//2))]
        while todo:
            g = todo.pop()
            for h in three:
                k = pm(h, g)
                if k not in D: D.add(k); todo.append(k)
        say(len(D) == 6**n * n, '   tau_0, sigma, rho_%d generate D_%d, of order %d' % (n//2, n, len(D)))
print('      Is the choice a shadow?      j = 0  j = 1  j = 2')
for E in [E for r in range(4) for E in itertools.combinations(range(3), r)]: print('      E = %-22s' % (set(E) or '{}'), '   '.join('%4s' % table[E, j] for j in range(3)))
say(all(table[E, j] == ('no' if j in E else 'yes') for E, j in table), 'all 24 cases: shadow exactly if j is not in E')
for j in (0, 1, 2, 3, 4): ok, length = no([j], j); say(ok, 'NO for j = %d in E: a relation of P with %d letters has the value rho_%d^2 instead of 1' % (j, length, 2**j))
print('      %.1f CPU seconds' % (time.process_time() - start)); print('ALL OK' if not bad else '%d FAILURES' % bad)
