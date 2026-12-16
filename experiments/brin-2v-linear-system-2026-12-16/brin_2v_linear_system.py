#!/usr/bin/env python3
"""Two small linear systems over F_2 from Brin's group 2V.  Standard library only, a few seconds.

System A: 232 equations, 191 variables, at most 4 variables per equation.
System B: the same group with exactly 3 variables per equation.

What is checked here, exactly:
 1. all equations without a sign hold for the named elements of 2V, and the variables of one equation commute there;
 2. the group given by the equations of ONE picture is the symmetric group S_6 (coset enumeration over the trivial
    subgroup closes with 720 cosets), for both ways of writing a picture, and also if one equation
    "swap = product of triple swaps" is left out (so 225 equations are enough for system A).
What is not checked here: that all equations together define 2V.  That is proved by hand in
research/linear-system-of-232-equations-from-2v-proof.md.

Usage: python3 brin_2v_linear_system.py [file for system A] [file for system B]
"""
import sys
from collections import deque
from itertools import combinations, product

# ---------------------------------------------------------------- bricks and swaps
# Six cells 1..6, each a Cantor square.  L,R = halves in direction 1; B,T = halves in direction 2.  "1LB" = quarter.
def brick(n):
    u = v = ''
    for ch in n[1:]:
        if ch in 'LR': u += '0' if ch == 'L' else '1'
        else: v += '0' if ch == 'B' else '1'
    return (n[0], u, v)
def disjoint(a, b):
    a, b = brick(a), brick(b)
    return a[0] != b[0] or any(not (x.startswith(y) or y.startswith(x)) for x, y in zip(a[1:], b[1:]))
PICTURES = [['1','2','3','4','5','6'],
            ['1L','1R','2','3','4','5'],   ['1B','1T','2','3','4','5'],
            ['1L','1R','2L','2R','3','4'], ['1B','1T','2B','2T','3','4'],
            ['1LB','1LT','2B','2T','3','4'], ['1LB','1RB','2L','2R','3','4']]
assert all(disjoint(a, b) for P in PICTURES for a, b in combinations(P, 2))
def name(*pairs): return ''.join(sorted('(%s %s)' % tuple(sorted(p)) for p in pairs))
def matchings(P):
    a = P[0]
    for b in P[1:]:
        R = [x for x in P if x not in (a, b)]
        for c in R[1:]:
            yield ((a, b), (R[0], c), tuple(x for x in R if x not in (R[0], c)))

class System:
    def __init__(self): self.el = {}; self.eqs = []; self.seen = set()
    def var(self, *pairs):
        n = name(*pairs); self.el.setdefault(n, [tuple(p) for p in pairs]); return n
    def eq(self, vs, rhs=0):
        key = (frozenset(vs), rhs); assert len(set(vs)) == len(vs)
        if key not in self.seen: self.seen.add(key); self.eqs.append((list(vs), rhs))
    def prod(self, new, x, y):              # new variable = product of two commuting variables
        assert x in self.el and y in self.el and new not in self.el, (new, x, y)
        self.el[new] = self.el[x] + self.el[y]; self.eq([x, y, new]); return new
    def variables(self):
        out = []
        for e, _ in self.eqs:
            for v in e:
                if v not in out: out.append(v)
        return out

def commutations_and_quarters(S):
    s = lambda a, b: S.var((a, b)) if name((a, b)) in S.el else 1 / 0     # only swaps that occur in a picture
    k = 0
    for x, y in [(('5','6'),('1L','1R')), (('5','6'),('1R','2')), (('5','6'),('1B','1T')), (('5','6'),('1T','2')),
                 (('1L','3'),('2B','4')), (('1L','3'),('2T','4')), (('1R','3'),('2B','4')), (('1R','3'),('2T','4'))]:
        n = name(x, y)
        S.prod(n, s(*x), s(*y))
    S.prod('r1', s('1B','1T'), s('1LB','1LT')); S.prod('r2', 'r1', s('1LB','3'))
    S.prod('r3', s('1L','1R'), s('1LB','1RB')); S.prod('r4', 'r3', s('1LB','3'))
    S.prod('r5', s('1L','1R'), s('1B','1T'))
def sign(S, s, q, sq):                       # magic square with rows (s,q,sq), (p,y,py), (sp,qy,z)
    S.eq(['p','y','py']); S.eq([s,'p','sp']); S.eq([q,'y','qy']); S.eq(['sp','qy','z']); S.eq([sq,'py','z'], 1)

def system_A():
    S = System()
    for P in PICTURES:
        Ms = list(matchings(P))
        for M in Ms: S.eq([S.var(p) for p in M] + [S.var(*M)])
        for p in combinations(P, 2): S.eq([S.var(p)] + [S.var(*M) for M in Ms if name(p) in [name(q) for q in M]])
    for a, b, two in [('1','2',(('1L','2L'),('1R','2R'))), ('1','2',(('1B','2B'),('1T','2T'))),
                      ('1L','2',(('1LB','2B'),('1LT','2T'))), ('1B','2',(('1LB','2L'),('1RB','2R')))]:
        t = name(*two, ('3','4')); assert t in S.el and name((a, b)) in S.el
        S.eq([name((a, b)), name(('3','4')), t])
    commutations_and_quarters(S); S.homog = len(S.eqs)
    sign(S, name(('1','2')), name(('3','4')), name(('1L','2L'),('1R','2R'),('3','4')))
    return S

def system_B():
    S = System()
    same = {name(('1L','2L'),('1R','2R')): name(('1','2')), name(('1B','2B'),('1T','2T')): name(('1','2')),
            name(('1LB','2B'),('1LT','2T')): name(('1L','2')), name(('1LB','2L'),('1RB','2R')): name(('1B','2'))}
    def two(p, q):                           # a double swap; four of them are single swaps of larger bricks
        n = name(p, q)
        return same[n] if n in same else S.var(p, q)
    for P in PICTURES:
        for p in combinations(P, 2): S.var(p)
        for Q in combinations(P, 4):
            a, b, c, d = Q; pairs = [((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))]
            for p, q in pairs: S.eq([S.var(p), S.var(q), two(p, q)])
            S.eq([two(p, q) for p, q in pairs])
    commutations_and_quarters(S); S.homog = len(S.eqs)
    sign(S, name(('1','2')), name(('3','4')), name(('1','2'),('3','4')))
    return S

# ---------------------------------------------------------------- check in 2V
def act(word, pt):                           # apply swaps from left to right to a point (cell, prefix, prefix)
    for a, b in word:
        a, b = brick(a), brick(b)
        for x, y in ((a, b), (b, a)):
            if pt[0] == x[0] and pt[1].startswith(x[1]) and pt[2].startswith(x[2]):
                pt = (y[0], y[1] + pt[1][len(x[1]):], y[2] + pt[2][len(x[2]):]); break
            # the prefix must be long enough to decide whether the point lies in x
            assert pt[0] != x[0] or len(pt[1]) >= len(x[1]) and len(pt[2]) >= len(x[2]), 'prefix too short'
    return pt
W4 = [''.join(w) for w in product('01', repeat=4)]
PTS = [(c, u, v) for c in '123456' for u in W4 for v in W4]   # act() stops with an error if length 4 is ever too short
def equal(w1, w2): return all(act(w1, p) == act(w2, p) for p in PTS)
def check(S):
    for n, w in S.el.items(): assert equal(w + w, []) and not equal(w, []), n
    done = set()
    for e, b in S.eqs[:S.homog]:
        assert b == 0 and equal([t for v in e for t in S.el[v]], []), e
        for x, y in combinations(e, 2):
            if (x, y) not in done: assert equal(S.el[x] + S.el[y], S.el[y] + S.el[x]), (x, y); done.add((x, y))

# ---------------------------------------------------------------- coset enumeration for groups generated by involutions
def cosets(n, rels, limit=20000):
    T = [[-1] * n]; p = [0]; live = 1; q = deque()
    def find(a):
        while p[a] != a: p[a] = p[p[a]]; a = p[a]
        return a
    def merge(a, b):
        nonlocal live
        a, b = find(a), find(b)
        if a != b:
            if a > b: a, b = b, a
            p[b] = a; live -= 1; q.append(b)
    def settle():
        while q:
            b = q.popleft()
            for g in range(n):
                d = T[b][g]
                if d >= 0:
                    T[b][g] = -1
                    if T[d][g] == b: T[d][g] = -1
                    u, v = find(b), find(d)
                    if T[u][g] >= 0: merge(T[u][g], v)
                    elif T[v][g] >= 0: merge(T[v][g], u)
                    else: T[u][g] = v; T[v][g] = u
    def new(a, g):
        nonlocal live
        b = len(T); T.append([-1] * n); p.append(b); T[a][g] = b; T[b][g] = a; live += 1
    def scan(a, w):
        f = b = a; i = 0; j = len(w) - 1
        while True:
            while i <= j and T[f][w[i]] >= 0: f = find(T[f][w[i]]); i += 1
            if i > j:
                if f != b: merge(f, b); settle()
                return
            while j >= i and T[b][w[j]] >= 0: b = find(T[b][w[j]]); j -= 1
            if j < i: merge(f, b); settle(); return
            if i == j: T[f][w[i]] = b; T[b][w[i]] = f; return
            new(f, w[i])
    a = 0
    while a < len(T):
        for w in rels:
            if p[a] != a: break
            scan(a, w)
        if p[a] == a:
            for g in range(n):
                if T[a][g] < 0: new(a, g)
        a += 1
        if live > limit: return None
    assert all(T[a][g] >= 0 and find(T[T[a][g]][g]) == a for a in range(len(T)) if p[a] == a for g in range(n))
    return live
def order(eqs):
    V = sorted({v for e, _ in eqs for v in e}); ix = {v: i for i, v in enumerate(V)}
    R = [[ix[v] for v in e] for e, _ in eqs] + [[ix[a], ix[b]] * 2 for e, _ in eqs for a, b in combinations(e, 2)]
    return len(V), len(eqs), cosets(len(V), R)

def three_by_four(S):
    # numbers of answers in the game with three and four questions (section 7 of the proof, item 5)
    V = S.variables(); m = len(S.eqs); q = 4
    while q < max(m, len(V)): q *= 4
    d = {v: 0 for v in V}
    for e, _ in S.eqs:
        for v in e: d[v] += 1
    full = sum(2 ** (len(e) - 1) for e, _ in S.eqs); occ = sum(d.values())
    first = q * (full + q - m) + q * q * (q - 1) + sum(x * (x - 1) + 2 * x * (q - x) for x in d.values())
    return q, (first, q ** 3, q ** 3), (q * (full + q * q - m), q * (q * q + occ), q * (q * q + occ), 4)

def write(S, path, title):
    V = S.variables(); num = {v: i + 1 for i, v in enumerate(V)}
    with open(path, 'w') as f:
        f.write('# %s: %d equations, %d variables over F_2, from Brin\'s group 2V.\n' % (title, len(S.eqs), len(V)))
        f.write('# Cells 1..6; L,R = halves in direction 1; B,T = halves in direction 2; (a b) swaps the bricks a and b.\n')
        f.write('# Lines "v": number and name of a variable.  Lines "e": right hand side, then the numbers of the variables.\n')
        for v in V: f.write('v %d %s\n' % (num[v], v))
        for e, b in S.eqs: f.write('e %d %s\n' % (b, ' '.join(str(num[v]) for v in e)))

if __name__ == '__main__':
    A, B = system_A(), system_B()
    for S, t in ((A, 'system A'), (B, 'system B')):
        check(S); L = {}
        for e, _ in S.eqs: L[len(e)] = L.get(len(e), 0) + 1
        hv = {v for e, _ in S.eqs[:S.homog] for v in e}
        print('%s: %d equations, %d variables, %d incidences; equations by length %s' % (t, len(S.eqs), len(S.variables()), sum(len(e) for e, _ in S.eqs), L))
        print('   without the magic square: %d equations, %d variables; all hold in 2V' % (S.homog, len(hv)))
    print('one picture in system A (variables, equations, order):', order(A.eqs[:30]))
    print('the same without its last equation (variables, equations, order):', order(A.eqs[:29]))
    print('one picture in system B (variables, equations, order):', order(B.eqs[:60]))
    print('three by four questions from system A: q, answers of Alice, answers of Bob:', *three_by_four(A))
    for S, t, path in zip((A, B), ('System A', 'System B'), sys.argv[1:]): write(S, path, t); print('written', path)
