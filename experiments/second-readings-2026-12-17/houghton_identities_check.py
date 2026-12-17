# Finite identities behind the short polynomial bound for Houghton's groups.
# Right actions. Letters: (i, +1/-1) = g_i^{+-1}, i = 2..n ; ('s', 1) = alpha.
import random

def step(p, l):
    i, k = p
    x, e = l
    if x == 's':
        return {(1, 1): (1, 2), (1, 2): (1, 1)}.get(p, p)
    if e == 1:
        if i == 1:
            return (1, k - 1) if k > 1 else (x, 1)
        return (i, k + 1) if i == x else p
    if i == x:
        return (x, k - 1) if k > 1 else (1, 1)
    return (1, k + 1) if i == 1 else p

def act(p, w):
    for l in w:
        p = step(p, l)
    return p

def trivial(w, n):
    N = len(w) + 4
    ex = {}
    for x, e in w:
        if x != 's':
            ex[x] = ex.get(x, 0) + e
    if any(ex.values()):
        return False
    return all(act((i, k), w) == (i, k)
               for i in range(1, n + 1) for k in range(1, N))

inv = lambda w: [(x, -e if x != 's' else 1) for x, e in reversed(w)]

def red(w):
    o = []
    for x, e in w:
        if o and o[-1][0] == x and (x == 's' or o[-1][1] == -e):
            o.pop()
        else:
            o.append((x, e))
    return o

A, B, S = [(2, 1)], [(3, 1)], [('s', 1)]
Ai, Bi = inv(A), inv(B)
com = lambda x, y: x + y + inv(x) + inv(y)
con = lambda w, k=1: Bi * k + w + B * k          # w^(b^k)
psi = lambda w: sum([[l, l] for l in w], [])     # a->a^2, b->b^2 (no alpha)
t = Bi + A
r = Ai + Bi + A + B

# (i) doubling: the bijection Y x {0,1} -> Y carries g_i to g_i^2
def dbl(p, e):
    i, j = p
    return (1, 2 * j - 1 + e) if i == 1 else (i, 2 * j - e)
for g in (A, Ai, B, Bi):
    for i in (1, 2, 3):
        for j in range(1, 9):
            for e in (0, 1):
                assert dbl(act((i, j), g), e) == act(dbl((i, j), e), g + g)
assert trivial(com(A, B) + S, 3)

# (ii) identities in the free group
for m in range(1, 9):
    X = lambda k: Bi * k + A * k
    assert red(X(2 * m) + inv(psi(X(m)))) == []
    assert red(X(2 * m + 1) + inv(con(X(2 * m)) + t)) == []
    al = A * m + S + Ai * m
    be = B * m + S + Bi * m
    assert red(Bi * m + be + inv(al) + B * m
               + inv(S + X(m) + S + inv(X(m)))) == []
assert red(psi(t) + inv(t + r + t)) == []
assert red(con(t) + inv(t + r)) == []
R = inv(t) + con(r) + con(r, 2) + t + r + con(r)
assert red(psi(r) + inv(R)) == []
# ... and in H_3
P = t + r + inv(t) + r + t + r + inv(t)
assert trivial(con(r) + inv(P), 3)
assert trivial(com(S, t), 3) and trivial(com(S, r), 3)
# (iv)
s2 = Ai * 2 + S + A * 2
assert trivial(com(s2, B), 3) and trivial(com(s2, S), 3)

# (iii) the words W_n(t, r): letters 't','r' with signs
TI = lambda w: [(x, -e) for x, e in reversed(w)]
T1, R1 = [('t', 1)], [('r', 1)]
def sub(w, d):
    o = []
    for x, e in w:
        o += d[x] if e == 1 else TI(d[x])
    q = []
    for l in o:
        if q and q[-1] == (l[0], -l[1]):
            q.pop()
        else:
            q.append(l)
    return q
Pw = T1 + R1 + TI(T1) + R1 + T1 + R1 + TI(T1)
beta = {'t': T1 + R1, 'r': Pw}
Psi = {'t': T1 + R1 + T1,
       'r': TI(T1) + Pw + sub(Pw, beta) + T1 + R1 + Pw}
W = {1: T1}
for k in range(2, 17):
    W[k] = sub(W[k // 2], Psi)
    if k % 2:
        W[k] = sub(W[k], beta) + T1
def plug(w):
    return sum([(t if x == 't' else r) if e == 1 else inv(t if x == 't' else r)
                for x, e in w], [])
for k in range(1, 9):
    assert trivial(Bi * k + A * k + inv(plug(W[k])), 3)
print('len W_n', {k: len(W[k]) for k in W})

# (v) general n: relations and the collection
n = 4
for i in range(2, n + 1):
    for j in range(2, n + 1):
        if i != j:
            gi, gj = [(i, 1)], [(j, 1)]
            assert trivial(com(gi, gj) + S, n)
            assert trivial(gi + S + inv(gi) + gj + S + inv(gj), n)
def sig(q):
    return [(2, 1)] * q + S + [(2, -1)] * q
def nf(m):
    return sum([[(i, 1)] * m[i] for i in range(2, n + 1)], [])
def collect(m, i):          # s(m) g_i = (word in sigma) s(m + e_i)
    out = []
    for j in range(n, i, -1):
        base = sum(m[l] for l in range(2, j))
        out += [base + k for k in range(m[j] - 1, -1, -1)]
    return out
for _ in range(200):
    m = {i: random.randint(0, 5) for i in range(2, n + 1)}
    i = random.randint(2, n)
    c = collect(m, i)
    m2 = dict(m); m2[i] += 1
    assert trivial(nf(m) + [(i, 1)] + inv(sum([sig(q) for q in c], [])
                                          + nf(m2)), n)
    z = sum(m.values())
    assert trivial(nf(m) + S + inv(sig(z) + nf(m)), n)
def randnull(x):
    u = [random.choice([(2, 1), (2, -1), (3, 1), (3, -1), (4, 1), (4, -1),
                        ('s', 1)]) for _ in range(x)]
    v = [random.choice([(2, 1), (3, -1), (4, 1), ('s', 1)]) for _ in range(x)]
    q = com(com(u, v), com(v[:x // 2], u[:x // 2]))
    k = 1
    while not trivial(q * k, n):
        k += 1
        if k > 60:
            return None
    return q * k
best = 0
for x in (2, 3, 3, 4, 4):
    w = randnull(x)
    if not w or len(w) > 700:
        continue
    L = len(w)
    m = {i: L for i in range(2, n + 1)}
    letters = []
    for y, e in w:
        if y == 's':
            letters.append(sum(m.values()))
        elif e == 1:
            letters += collect(m, y); m[y] += 1
        else:
            m[y] -= 1; letters += collect(m, y)[::-1]
    assert all(m[i] == L for i in m)
    perm = list(range(6 * L + 4))
    for q in letters:
        perm[q], perm[q + 1] = perm[q + 1], perm[q]
    assert perm == sorted(perm)
    best = max(best, len(letters) / L**2)
    print('null word of length', L, 'gives', len(letters), 'letters')
print('max letters / x^2 =', round(best, 2))

# (vi) insertion: number of moves per letter in Sym(N+2) is O(N^2)
def insert(c, i):           # c[k] = lowest index of run s_k..s_c[k], k+1: empty
    k, mv = len(c) - 1, 0
    while k >= 0:
        j = c[k]
        if i == k and j == k + 1 or i == j - 1:
            c[k] = i; return mv
        if i == j:
            c[k] = j + 1; return mv + 1
        mv += k - j + 1
        if i > j:
            i -= 1
        k -= 1
    raise ValueError
worst = 0
for N in (5, 10, 20):
    c = [k + 1 for k in range(N)]
    pr = list(range(N + 1)); seq = []
    for _ in range(4000):
        i = random.randrange(N); seq.append(i)
        mv = insert(c, i); worst = max(worst, mv / N**2)
    q1 = list(range(N + 1))
    for i in seq:
        q1[i], q1[i + 1] = q1[i + 1], q1[i]
    q2 = list(range(N + 1))
    for k in range(N):
        for i in range(k, c[k] - 1, -1):
            q2[i], q2[i + 1] = q2[i + 1], q2[i]
    assert q1 == q2
print('max moves / N^2 =', round(worst, 2))
print('ALL PASSED')
