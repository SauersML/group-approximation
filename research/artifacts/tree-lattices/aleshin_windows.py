"""Numerics for `wise-lattice-is-sofic`. Evidence only. Run: python3 -S aleshin_windows.py  (about 20 s)
Square: bottom q, left x, top q', right x', i.e. q.x' = x.q' for the automaton q: x -> x', next state q'.
A horizontal word g (signed states) that fixes a vertex of the vertical tree acts on vertical paths; crossing an edge turns g into a
word of the same length, so the action on an infinite window is described by finitely many (height, word) pairs."""
import random, time
def crossing(d, l):
    Q, X = len(d), len(d[0]); up, dn = {}, {}
    for q in range(Q):
        for x in range(X):
            q2, y = d[q][x], l[q][x]
            up[q, 1, x] = q2, y; up[q, -1, y] = q2, x; dn[q2, 1, x] = q, y; dn[q2, -1, y] = q, x
    assert len(up) == len(dn) == 2*Q*X, "not bireversible"
    return up, dn
def cross(T, w, x):
    o = []
    for q, s in w: q2, x = T[q, s, x]; o.append((q2, s))
    return tuple(o), x
def first_moved(T, w, h, n, X, cap=10**5):
    """radius at which w first moves the window [0,n] seen from height h (n=None: whole tree); None = trivial (exact); -r = cap hit"""
    a = h if n is not None else 0; seen = {(a, w)}; lev = [(a, w)]; r = 0
    while lev:
        nxt = []
        for h1, u in lev:
            for i in (0, 1):
                h2 = h1 + 1 - 2*i if n is not None else 0
                if n is not None and not 0 <= h2 <= n: continue
                for x in range(X):
                    v, y = cross(T[i], u, x)
                    if y != x: return r + 1
                    if (h2, v) not in seen: seen.add((h2, v)); nxt.append((h2, v))
            if len(seen) > cap: return -(r + 1)
        lev = nxt; r += 1
    return None
def red(w):
    o = []
    for c in w:
        if o and o[-1] == (c[0], -c[1]): o.pop()
        else: o.append(c)
    return tuple(o)
inv = lambda g: tuple((q, -s) for q, s in reversed(g)); com = lambda g, h: red(g + h + inv(g) + inv(h))
def moves_random_path(T, w, h0, n, X, steps, tries):
    for _ in range(tries):
        h, u, back = h0, w, None
        for _ in range(steps):
            o = [(i, x) for i in (0, 1) if 0 <= h + 1 - 2*i <= n for x in range(X)]
            i, x = random.choice([z for z in o if z != back] or o); u, y = cross(T[i], u, x)
            if y != x: return True
            u = red(u); h += 1 - 2*i; back = (1 - i, x)
            if not u: break
    return False
ALESHIN = [[2,1],[1,2],[0,0]], [[1,0],[1,0],[0,1]]                       # a=(c,b)s, b=(b,c)s, c=(a,a)
MATRIX = ([[(x+(v&1))%2 for v in range(4)] for x in range(2)],           # control: Gamma_2 of non-rf-irreducible-tree-lattice-is-sofic
          [[(((x+(v>>1))%2)<<1)|((x+(v>>1)+(v&1))%2) for v in range(4)] for x in range(2)])
def dual(d, l): return [[l[q][x] for q in range(len(d))] for x in range(len(d[0]))], [[d[q][x] for q in range(len(d))] for x in range(len(d[0]))]
if __name__ == "__main__":
    random.seed(2)
    for name, A in (("matrix control", MATRIX), ("Aleshin", ALESHIN)):
        Q, X = len(A[0]), len(A[0][0]); T = crossing(*A)
        W = [((p, s), (q, -s)) for p in range(Q) for q in range(Q) if p != q for s in (1, -1)]
        for n in (1, 2, 3):
            res = {}
            for g in W:
                for h in range(n + 1):
                    k = next((k for k in (1,2,3,4,6,8,12,16,24) if first_moved(T, g*k, h, n, X) is None), "none"); res[k] = res.get(k, 0) + 1
            print(name, "window", n, "least trivial power among 1,2,3,4,6,8,12,16,24 of the length-2 words of height 0:", res)
        D = dual(*A); w = ((0,1),(1,-1))*2
        print(name, "(x y^-1)^2 on the tree of states:", "trivial" if first_moved(crossing(*D), w, 0, None, Q) is None else "moves")
    T = crossing(*ALESHIN)
    for n in (3, 4):
        for g in (((0,1),(1,-1)), ((0,1),(2,-1)), ((1,1),(2,-1))):
            print("Aleshin window", n, g, "first radius moved by g^(2^e), e=0..7, from height 1:", [first_moved(T, g*2**e, 1, n, 2, 4000) for e in range(8)])
    W = [((p, s), (q, -s)) for p in range(3) for q in range(3) if p != q for s in (1, -1)]
    for n in (2, 3, 4):
        t = time.time(); s2 = [0, 0]; s3 = [0, 0]
        while time.time() - t < 2:
            c = [com(red(random.choice(W)*2), red(random.choice(W)*2)) for _ in range(4)]
            if not all(c): continue
            D = com(c[0], c[1]), com(c[2], c[3])
            if not all(D): continue
            s2[1] += 1; s2[0] += moves_random_path(T, D[0], 1, n, 2, 400, 3); E = com(*D)
            if E: s3[1] += 1; s3[0] += moves_random_path(T, E, 1, n, 2, 600, 2)
        print("Aleshin window", n, "iterated commutators of squares that move it: second %d of %d, third %d of %d" % (*s2, *s3))
