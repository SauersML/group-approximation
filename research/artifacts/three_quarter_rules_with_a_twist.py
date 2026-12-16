"""Three quarter rules with a twist: points (x, y), long random 0/1 words.
L, R write 1, 0 in front of x; B writes 0 in front of y; T = T0 s, T0 writes 1 in front of y,
s(1^k 0 u, y) = (1^k 0 r(u), y) where r changes the first letter.
The quarter rules LB, RB, LT hold and RT fails. Run: python3 three_quarter_rules_with_a_twist.py"""
import datetime, itertools, random
random.seed(3)
CELLS = range(6)


def r(p):
    x, y = p
    return ('10'[int(x[0])] + x[1:], y)


def s(p):
    x, y = p
    k = x.index('0')
    u, _ = r((x[k + 1:], y))
    return (x[:k + 1] + u, y)


def put(h, p):
    x, y = p
    if h == 'T':
        x, y = s(p)
    return {'': (x, y), 'L': ('1' + x, y), 'R': ('0' + x, y), 'B': (x, '0' + y), 'T': (x, '1' + y)}[h]


def take(h, p):
    x, y = p
    if h == '':
        return p
    if h in 'LR':
        return (x[1:], y) if x[0] == ('1' if h == 'L' else '0') else None
    if y[0] != ('0' if h == 'B' else '1'):
        return None
    return (x, y[1:]) if h == 'B' else s((x, y[1:]))        # s = s^-1


def swap(a, b):
    def f(q):
        for u, v in ((a, b), (b, a)):
            if q[0] == u[0]:
                z = take(u[1], q[1])
                if z is not None:
                    return (v[0], put(v[1], z))
        return q
    return f


def same(f, g, n=300):
    for _ in range(n):
        x, y = (''.join(random.choice('01') for _ in range(50)) + '0' * 9 for _ in 'xy')
        q = (random.choice(CELLS), ('1' * random.choice([0, 1, 3]) + x, y))
        a = b = q
        for h in f:
            a = h(a)
        for h in g:
            b = h(b)
        if a != b:
            return False
    return True


print(datetime.datetime.now())
for i, j in itertools.permutations(CELLS, 2):
    for u, v in ('LR', 'BT'):
        assert same([swap((i, ''), (j, ''))], [swap((i, u), (j, u)), swap((i, v), (j, v))])
print('R3 holds for all 60 cases')
for x, y in itertools.product('LR', 'BT'):
    ok = 0
    for i, e, f in itertools.permutations(CELLS, 3):
        c1, c2 = swap((e, ''), (i, x)), swap((e, ''), (i, y))
        ok += same([c1, swap((e, y), (f, '')), c1], [c2, swap((e, x), (f, '')), c2])
    print('R4', x + y, 'holds for', ok, 'of 120 triples of cells')
