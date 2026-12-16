"""Independent checks for the strip page (strip-ref-1). Pure Python, no input.
Cells (x,y), y=1..k, white iff x+y even.  A window is the columns 1..m; dominoes may stick out.
A window floor is a dict cell -> direction of its partner (R,L,U,D)."""
import random, sys, time
from collections import deque
D = {'R': (1, 0), 'L': (-1, 0), 'U': (0, 1), 'D': (0, -1)}
OP = {'R': 'L', 'L': 'R', 'U': 'D', 'D': 'U'}
white = lambda c: (c[0] + c[1]) % 2 == 0
add = lambda c, d: (c[0] + D[d][0], c[1] + D[d][1])

def columns(k, blocked, right):
    """ways to cover a column; blocked = rows covered from the left, right = rows going right. True/False"""
    y = 1
    while y <= k:
        if y in blocked or y in right:
            y += 1
        elif y + 1 <= k and y + 1 not in blocked and y + 1 not in right:
            y += 2
        else:
            return False
    return True

def subsets(k):
    return [frozenset(y for y in range(1, k + 1) if b >> (y - 1) & 1) for b in range(2 ** k)]

def f_of(S, x):
    """signed number of cut dominoes on line x, S = rows cut"""
    return sum(1 if white((x, y)) else -1 for y in S)

def windows(k, m):
    """all coverings of the columns 1..m, dominoes may stick out left and right"""
    subs = subsets(k)
    out = []
    def rec(x, S, acc):
        if x > m:
            out.append(tuple(acc)); return
        for T in subs:
            if not (S & T) and columns(k, S, T):
                rec(x + 1, T, acc + [T])
    for S in subs:
        rec(1, S, [S])
    return out  # tuples (S_0, ..., S_m) of cut rows on the lines 0..m

def todict(k, w):
    m = len(w) - 1
    N = {}
    for x in range(1, m + 1):
        y = 1
        while y <= k:
            if y in w[x - 1]: N[x, y] = 'L'; y += 1
            elif y in w[x]: N[x, y] = 'R'; y += 1
            else: N[x, y] = 'U'; N[x, y + 1] = 'D'; y += 2
    return N

def number(k, w):
    ns = {f_of(w[x], x) + (k + 1) // 2 for x in range(0, len(w), 2)}
    assert len(ns) == 1, "number depends on x"
    n = ns.pop()
    for x in range(1, len(w), 2):
        assert f_of(w[x], x) == n - k // 2
    assert 0 <= n <= k
    return n

def key(k, m, N, hole):
    return ''.join(N.get((x, y), 'o') for x in range(1, m + 1) for y in range(1, k + 1)), hole

def test_window(k, m, colour):
    """Hole of the given colour (0 white, 1 black) outside at the left (A) or right (B) end or inside.
    Theorems 1, 2 project to: from (M, hole at A) exactly the states (M', A), n(M')=n(M), and
    (M', B), n(M')=n(M)+1 can be reached if n(M)<k, none if n(M)=k (white hole)."""
    ws = windows(k, m)
    cells = [(x, y) for x in range(1, m + 1) for y in range(1, k + 1)]
    idx = {c: i for i, c in enumerate(cells)}
    num = {}
    for w in ws:
        num[key(k, m, todict(k, w), None)[0]] = number(k, w)
    is_h = lambda c: (c[0] + c[1]) % 2 == colour
    def side(c): return 'A' if c[0] < 1 else 'B' if c[0] > m else None
    def moves(state):
        s, hole = state
        res = []
        if hole in ('A', 'B'):
            x, out, d = (1, 'L', 'L') if hole == 'A' else (m, 'R', 'R')
            for y in range(1, k + 1):
                c = (x, y)
                if is_h(c):                     # domino {outside, c} is broken by a hole outside
                    if s[idx[c]] == out:
                        t = list(s); t[idx[c]] = 'o'; res.append((''.join(t), c))
                else:                           # hole outside next to c takes c
                    e = s[idx[c]]
                    if e != out:
                        p = add(c, e)
                        t = list(s); t[idx[c]] = out
                        if side(p): res.append((''.join(t), side(p)))
                        else:
                            t[idx[p]] = 'o'; res.append((''.join(t), p))
        else:
            for d in 'RLUD':
                t = add(hole, d)
                if not 1 <= t[1] <= k: continue
                if side(t):                     # t outside, hole goes outside
                    u = list(s); u[idx[hole]] = d; res.append((''.join(u), side(t)))
                else:
                    e = s[idx[t]]; p = add(t, e)
                    u = list(s); u[idx[hole]] = d; u[idx[t]] = OP[d]
                    if side(p): res.append((''.join(u), side(p)))
                    else:
                        u[idx[p]] = 'o'; res.append((''.join(u), p))
        return res
    sgn = 1 if colour == 0 else -1
    comp = {}
    bad = 0; total = 0
    for s0 in num:
        for h0 in 'AB':
            if (s0, h0) in comp: continue
            seen = {(s0, h0)}; q = deque(seen)
            while q:
                a = q.popleft()
                for b in moves(a):
                    if b not in seen: seen.add(b); q.append(b)
            ends = {a for a in seen if a[1] in ('A', 'B')}
            for a in ends: comp[a] = 1
            n0 = num[s0]
            base = n0 if h0 == 'A' else n0 - sgn        # number seen when the hole is at A
            ok = 0 <= base <= k and 0 <= base + sgn <= k
            want = {(s, 'A') for s in num if num[s] == base} | {(s, 'B') for s in num if num[s] == base + sgn}
            if not ok: want = {(s0, h0)}
            total += 1
            if ends != want: bad += 1
    print(f"window k={k} m={m} colour={'wb'[colour]}: {len(num)} floors, {total} classes, wrong {bad}", flush=True)
    return bad

def test_mu(k, m, trials, rng):
    """mu at both ends from the words of the claim, against n(M')-n(M)"""
    ws = windows(k, m)
    for _ in range(trials):
        w, v = rng.choice(ws), rng.choice(ws)
        dn = number(k, v) - number(k, w)
        for x in range(1, m):                   # edges between the columns x and x+1
            for end in 'RL':
                mu = 0
                for y in range(1, k + 1):
                    inM, inM1 = y in w[x], y in v[x]
                    if inM == inM1: continue
                    inside = (x + 1, y) if end == 'R' else (x, y)
                    blackin = not white(inside)
                    mu += 1 if (inM1 and blackin) or (inM and not blackin) else -1
                assert mu == (dn if end == 'R' else -dn), (k, w, v, x, end)
    print(f"mu k={k} m={m}: {trials} pairs fine", flush=True)

def joints(k):
    """smallest gap g such that any two cut patterns with the same number on lines 0 and g' are joined, g'>=g"""
    subs = subsets(k)
    nxt = {S: [T for T in subs if not (S & T) and columns(k, S, T)] for S in subs}
    worst = 0
    for p in (0, 1):
        b = (k + 1) // 2 if p == 0 else k // 2
        cur = {S: {S} for S in subs}
        for g in range(1, 6 * k + 6):
            cur = {S: {T for U in cur[S] for T in nxt[U]} for S in subs}
            x = p + g
            bx = (k + 1) // 2 if x % 2 == 0 else k // 2
            full = all(cur[S] == {T for T in subs if f_of(T, x) + bx == f_of(S, p) + b} for S in subs)
            if not full: worst = max(worst, g + 1)
    print(f"gluing k={k}: every gap from {worst} lines on works; the page asks for 6k+2={6*k+2}", flush=True)

def random_hole_floor(k, m, x0, rng):
    """random floor on the columns 1..m with a white hole in the column x0 (random transfer walk with look-ahead)"""
    subs = subsets(k)
    ok = [None] * (m + 1)
    ok[m] = {S: 1 for S in subs}
    def steps(x, S):
        for T in subs:
            if S & T: continue
            if x != x0:
                if columns(k, S, T): yield T, None
            else:
                for y in range(1, k + 1):
                    if white((x, y)) and y not in S and y not in T and columns(k, S | {y}, T): yield T, y
    for x in range(m, 0, -1):
        ok[x - 1] = {}
        for S in subs:
            c = sum(ok[x].get(T, 0) for T, _ in steps(x, S))
            if c: ok[x - 1][S] = c
    # choose the left number evenly, then the pattern
    byn = {}
    for S in ok[0]: byn.setdefault(f_of(S, 0), []).append(S)
    S = rng.choice(byn[rng.choice(sorted(byn))])
    N = {}; hole = None
    for x in range(1, m + 1):
        opts = [(T, y, ok[x][T]) for T, y in steps(x, S) if T in ok[x]]
        r = rng.random() * sum(o[2] for o in opts)
        for T, y0, c in opts:
            r -= c
            if r <= 0: break
        y = 1
        while y <= k:
            if y0 is not None and y == y0: hole = (x, y); y += 1
            elif y in S: N[x, y] = 'L'; y += 1
            elif y in T: N[x, y] = 'R'; y += 1
            else: N[x, y] = 'U'; N[x, y + 1] = 'D'; y += 2
        S = T
    return N, hole

def test_reach(k, m, trials, rng):
    """2.1: in a long piece every white cell of the middle is reached from the hole; largest detour in columns"""
    x0 = m // 2; mid = range(x0 - 6, x0 + 7); miss = 0
    for _ in range(trials):
        N, s = random_hole_floor(k, m, x0, rng)
        seen = {s}; q = deque([s])
        while q:
            a = q.popleft()
            for d in 'RLUD':
                t = add(a, d)
                if t not in N: continue
                p = add(t, N[t])
                if p in N and p not in seen: seen.add(p); q.append(p)
        if any(white((x, y)) and (x, y) not in seen for x in mid for y in range(1, k + 1)): miss += 1
    print(f"reach k={k} m={m}: {trials} random floors with a hole, incomplete {miss}", flush=True)

def main():
    """all tests in one job, small ones first; no new test is begun after 11 CPU seconds"""
    rng = random.Random(7)
    jobs = []
    for k, m in [(1, 4), (2, 4), (3, 4)]: jobs.append((test_mu, k, m, 1000, rng))
    for k, m in [(1, 1), (1, 6), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]:
        for c in (0, 1): jobs.append((test_window, k, m, c))
    for k, m, tr in [(1, 42, 10), (2, 60, 60), (3, 80, 40), (4, 100, 20)]: jobs.append((test_reach, k, m, tr, rng))
    for k in range(1, 5): jobs.append((joints, k))
    for k, m in [(3, 3), (4, 1), (4, 2), (2, 5), (3, 4), (4, 3)]:
        for c in (0, 1): jobs.append((test_window, k, m, c))
    jobs.append((test_reach, 5, 120, 10, rng)); jobs.append((joints, 5))
    for j in jobs:
        if time.process_time() > 11: print("not begun:", j[0].__name__, j[1:4], flush=True); continue
        j[0](*j[1:])
    print("seconds", round(time.process_time(), 1))

if __name__ == '__main__':
    main()
