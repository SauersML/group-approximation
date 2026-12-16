"""Two neighbouring quarters in finite models: a check of the construction.

Part 1. Objects are random markings of the finite 0/1 sequences (points w000...), built lazily.
  a -> (aL, aR) reads the marking behind the letters 1 and 0.
  a -> (aB, aT) inserts a letter behind the first 0, but only above the first mark on 1^k 000...
  Six objects are a tuple; [x y] exchanges two parts. The rules R1, R2, R3 must hold always, R4 for
  LB and LT whenever the point 000... of cell i is not marked.
Part 2. The same moves as permutations of finite pointer states (T, m) on n numbers, n huge and the
  random pointers drawn when needed. Checked on the states themselves.
R1, R3, R4 are tested for all cells, R2 on a random sample of its instances.
Run: python3 two_neighbouring_quarters.py"""
import datetime, itertools, random

CELLS = range(6)
Q = 6                      # a point is marked with probability 1/Q
rnd = random.Random(7)


# ---------------------------------------------------------------- part 1: objects
class Obj:
    """A marking. label = mark at 000...; children behind 1 (L) and 0 (R); base objects are lazy."""
    __slots__ = ('label', 'l', 'r', 'base')

    def __init__(self, label=None, l=None, r=None):
        self.base = l is None
        self.label = (rnd.random() < 1 / Q) if self.base and label is None else label
        self.l, self.r = l, r

    @property
    def L(self):
        if self.l is None:
            self.l = Obj()
        return self.l

    @property
    def R(self):
        if self.r is None:
            self.r = Obj(self.label)
        return self.r


def lr(x, y):
    return Obj(y.label, x, y)


def kappa(a):
    k = 0
    while not a.label:
        a, k = a.L, k + 1
    return k


def split(a):
    """a -> (aB, aT)."""
    k = kappa(a)
    chain = []
    for _ in range(k):
        chain.append(a.R)
        a = a.L
    b, t = a.R, a.L
    for c in reversed(chain):
        b, t = lr(b, c.R), lr(t, c.L)
    return b, t


def merge(b, t):
    k = kappa(b)
    cb, ct = [], []
    for _ in range(k):
        cb.append(b.R)
        ct.append(t.R)
        b, t = b.L, t.L
    a = lr(t, b)
    for x, y in zip(reversed(cb), reversed(ct)):
        a = lr(a, lr(y, x))
    return a


def equal(a, b):
    """Equality of markings with named base objects."""
    if a is b:
        return True
    if a.base and b.base:
        return False
    if a.label != b.label:
        return False
    return equal(a.L, b.L) and equal(a.R, b.R)


def disjoint(a, b):
    return a[0] != b[0] or {a[1], b[1]} in ({'L', 'R'}, {'B', 'T'})


def part(t, x):
    a = t[x[0]]
    return a if not x[1] else {'L': lambda: a.L, 'R': lambda: a.R,
                               'B': lambda: split(a)[0], 'T': lambda: split(a)[1]}[x[1]]()


def swap(x, y):
    def f(t):
        t, new = list(t), {x: part(t, y), y: part(t, x)}
        for i in {x[0], y[0]}:
            here = {h: o for (j, h), o in new.items() if j == i}
            if '' in here:
                t[i] = here['']
            elif set(here) & {'L', 'R'}:
                t[i] = lr(here.get('L') or t[i].L, here.get('R') or t[i].R)
            else:
                b, u = split(t[i])
                t[i] = merge(here.get('B') or b, here.get('T') or u)
        return tuple(t)
    return f


def run(fs, t):
    for f in fs:
        t = f(t)
    return t


def same(t, u):
    return all(equal(a, b) for a, b in zip(t, u))


BR = [(i, h) for i in CELLS for h in ('', 'L', 'R', 'B', 'T')]
PAIRS = [(a, b) for a, b in itertools.combinations(BR, 2) if disjoint(a, b)]


def image(a, c, d):
    for x, y in ((c, d), (d, c)):
        if a == x:
            return y
        if x[1] == '' and a[0] == x[0]:
            return (y[0], a[1]) if y[1] == '' else None
    return a if disjoint(a, c) and disjoint(a, d) else None


def rules(swap, fresh, same, share):
    """Yield (name, state, left, right) for the rules; share = part of the many R2 rules used."""
    for a, b in PAIRS:
        s, t = swap(a, b), fresh()
        yield 'R1', t, [s, s], []
    for (a, b), (c, d) in itertools.product(PAIRS, PAIRS):
        a1, b1 = image(a, c, d), image(b, c, d)
        if a1 is None or b1 is None or rnd.random() > share:
            continue
        s = swap(c, d)
        yield 'R2', fresh(), [s, swap(a, b), s], [swap(a1, b1)]
    for i, j in itertools.permutations(CELLS, 2):
        for u, v in ('LR', 'BT'):
            yield 'R3', fresh(), [swap((i, ''), (j, ''))], [swap((i, u), (j, u)), swap((i, v), (j, v))]
    for x, y in itertools.product('LR', 'BT'):
        for i, e, f in itertools.permutations(CELLS, 3):
            c1, c2 = swap((e, ''), (i, x)), swap((e, ''), (i, y))
            yield 'R4 ' + x + y + ' ' + str(i), fresh(), [c1, swap((e, y), (f, '')), c1], \
                [c2, swap((e, x), (f, '')), c2]


def report(title, results):
    print(title)
    for k in sorted(results):
        good, bad = results[k]
        print('   %-28s true %6d   false %6d' % (k, good, bad))


def part1():
    res = {}
    for rep in range(3):
        for name, t, left, right in rules(swap, lambda: tuple(Obj() for _ in CELLS), same, .3):
            key = name[:2] if name[1] != '4' else name[:5] + (
                ', 000.. marked' if t[int(name[6])].label else ', not marked')
            ok = same(run(left, t), run(right, t))
            g, b = res.get(key, (0, 0))
            res[key] = (g + ok, b + (not ok))
    report('Part 1: objects, mark probability 1/%d' % Q, res)
    t = tuple(Obj() for _ in CELLS)
    print('   every [x y] moves the tuple:', all(not same(swap(a, b)(t), t) for a, b in PAIRS))


# ---------------------------------------------------------------- part 2: pointer states
N = 10 ** 12
CODE = ['11' + format(i, '03b') for i in CELLS]        # the six cells, all behind 11


class World:
    """The random pointers and marks of one start state, drawn when needed."""

    def __init__(self):
        self.T, self.m = {}, {}

    def ptr(self, c, x):
        return self.T.setdefault((c, x), rnd.randrange(N))

    def mark(self, c):
        return self.m.setdefault(c, rnd.random() < 1 / Q)


class State:
    def __init__(self, world, change=()):
        self.w, self.ch = world, dict(change)

    def go(self, word):
        c = 1
        for x in word:
            c = self.ch[c, x] if (c, x) in self.ch else self.w.ptr(c, x)
        return c

    def key(self):
        return {k: v for k, v in self.ch.items() if v != self.w.ptr(*k)}


def node(word):
    """The point word 000... as a node: the word before its last 1."""
    return word.rstrip('0')[:-1]


def kap(z, i):
    k = 0
    while not z.w.mark(z.go(node(CODE[i] + '1' * k))):
        k += 1
    return k


def pieces(z, i, h, k):
    """The map u -> (part h of cell i) as a list of prefix pairs (domain, image); k = stop."""
    c = CODE[i]
    if h in ('', 'L', 'R'):
        return [('', c + {'': '', 'L': '1', 'R': '0'}[h])]
    x = '0' if h == 'B' else '1'
    return [('1' * j + '0', c + '1' * j + '0' + x) for j in range(k)] + [('1' * k, c + '1' * k + x)]


def refine(p, q):
    """Compose q after the inverse of p: list of prefix pairs image_p -> image_q."""
    out = []
    for d, a in p:
        for e, b in q:
            if e.startswith(d):
                out.append((a + e[len(d):], b))
            elif d.startswith(e):
                out.append((a, b + d[len(e):]))
    return out


def element(z, x, y):
    """The element of V that belongs to [x y] at the state z, as prefix pairs on the cells used."""
    ks = {i: kap(z, i) for i in {x[0], y[0]}}
    if x[1] in ('', 'L', 'R') and y[1] in ('', 'L', 'R'):
        return refine(pieces(z, *x, 0), pieces(z, *y, 0)) + refine(pieces(z, *y, 0), pieces(z, *x, 0))

    def inner(b):                       # stop of the marking that sits in part b now
        i, h = b
        if h in ('', 'B'):
            return ks[i]
        k = 0
        word = {'L': lambda k: CODE[i] + '1' + '1' * k, 'R': lambda k: CODE[i] + '0' + '1' * k,
                'T': lambda k: apply(pieces(z, i, 'T', ks[i]), '1' * k + '0' * (ks[i] + 2))}[h]
        while not z.w.mark(z.go(node(word(k)))):
            k += 1
        return k
    new = dict(ks)
    for b, c in ((x, y), (y, x)):
        if b[1] == 'B':
            new[b[0]] = inner(c)
    out = []
    for b, c in ((x, y), (y, x)):
        out += refine(pieces(z, *b, ks[b[0]]), pieces(z, *c, new[c[0]]))
    for i in ks:
        used = {b[1] for b in (x, y) if b[0] == i}
        rest = {'B': 'T', 'T': 'B', 'L': 'R', 'R': 'L'}
        for h in used:
            if h and rest[h] not in used:
                o = rest[h]
                out += refine(pieces(z, i, o, ks[i]), pieces(z, i, o, new[i]))
    return out


def apply(v, word):
    """v at the point word 000...; v is the identity outside its prefixes."""
    word += '0' * 4
    for a, b in v:
        full = word + '0' * max(0, len(a) - len(word))
        if full.startswith(a):
            return b + full[len(a):]
    return word


def act(v, z):
    """The action of v on the state: new pointers T'(a(nu), x) = a(s^-1(s(nu) x))."""
    inv = [(b, a) for a, b in v]
    nodes = {''}
    for a, b in v:
        for w in (a, a + '1', a + '0'):
            for j in range(len(w) + 1):
                nodes.add(w[:j])
        for w in (b, b + '1', b + '0'):
            for j in range(len(w) + 1):
                nodes.add(node(apply(inv, w[:j] + '1')))
    ch = dict(z.ch)
    for nu in nodes:
        image_node = node(apply(v, nu + '1'))
        c = z.go(nu)
        for x in '01':
            ch[c, x] = z.go(node(apply(inv, image_node + x + '1')))
    return State(z.w, ch)


def swap2(x, y):
    return lambda z: act(element(z, x, y), z)


def part2():
    res = {}
    for name, z, left, right in rules(swap2, lambda: State(World()), None, .01):
        first = z.w.mark(z.go(node(CODE[int(name[6])]))) if name[1] == '4' else None
        key = name[:2] if name[1] != '4' else name[:5] + (', 000.. marked' if first else ', not marked')
        ok = run(left, z).key() == run(right, z).key()
        g, b = res.get(key, (0, 0))
        res[key] = (g + ok, b + (not ok))
    report('Part 2: pointer states on %d numbers' % N, res)
    moved = all(swap2(a, b)(z).key() for a, b in PAIRS for z in [State(World())])
    print('   every [x y] moves the state:', moved)


print(datetime.datetime.now())
part1()
part2()
