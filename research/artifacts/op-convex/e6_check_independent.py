#!/usr/bin/env python3
"""Independent decision program for a finite statement about the root system E_6.

Integers only (one Fraction elimination to invert the Cartan matrix); no floats, no `assert`.

TWO SEPARATE CONSTRUCTIONS
  Model I  (Claims A and B).  Z^7 with the form  u.v = -u0 v0 + u1 v1 + ... + u6 v6 ; E_6 is
     the orthogonal complement of k = (3;1,1,1,1,1,1).  The 72 roots are written down in
     closed form:  e_i - e_j,  +-(1; three ones),  +-(2;1,1,1,1,1,1).  Coweights are stored
     multiplied by 3, so they are integer vectors.  Orbits come from the six reflections.
     Claim B is then tested literally from the definition of C_x.
  Model II (Claim C).  No roots at all.  A closed chamber hD is stored as its six rays
     (h w_1,...,h w_6), a point n being stored as (a_1.n,...,a_6.n).  Crossing wall i changes
     ray i only:  h s_i w_i = -h w_i + sum of h w_j over the neighbours j of i in the diagram.
     The numbers y.(h w_i) obey the same rule.  The walk reaches every chamber.

WHAT IS CHECKED FOR CLAIM C
  Lemma.  C_x is the union of the closed chambers that contain x.
    (i) If x is in hD and r.x > 0, the root r has constant sign on hD, so r >= 0 on hD; thus
        hD is inside C_x.
    (ii) Let n be in C_x.  Some chamber hD contains n + e x for arbitrarily small e > 0
        (finitely many chambers), hence contains n (closed).  If r.x > 0 then r.(n+ex) > 0, so
        r >= 0 on hD.  If a root r is >= 0 on hD then r.x >= 0, for otherwise -r would be
        >= 0 on hD too.  So x is in hD.
  Hence y.n > 0 on C_x minus 0 iff y.(h w_i) > 0 for i = 1..6 and all chambers hD
  containing x.  That set of chambers depends only on the face with x in its relative
  interior, so Claim C is a finite test over all nonzero faces.  All faces are tested, not
  only rays.

Options (used to show that the program can fail):
  --drop K        remove vector number K (1..54)
  --set K I V     replace entry I (1..6) of vector K by the integer V
Exit status 0: A, B and C are all true.  Otherwise a message and status 1.
"""
import sys
from fractions import Fraction
from itertools import combinations

CARTAN = (
    (2, 0, -1, 0, 0, 0),
    (0, 2, 0, -1, 0, 0),
    (-1, 0, 2, -1, 0, 0),
    (0, -1, -1, 2, -1, 0),
    (0, 0, 0, -1, 2, -1),
    (0, 0, 0, 0, -1, 2),
)

VECTORS = [
    (17, 18, 19, 54, 50, 28),
    (14, 12, 7, -24, -40, -26),
    (-28, -6, -8, -18, -4, 7),
    (8, -18, -2, -15, -1, -11),
    (-7, 15, -8, 9, 2, -11),
    (22, 6, 38, 36, 13, 11),
    (5, -6, -20, -24, -19, 22),
    (40, 54, 68, 78, 70, 29),
    (-28, -24, -41, -33, -40, -14),
    (-37, -42, -77, -102, -55, -41),
    (-4, 3, 16, 21, 11, -8),
    (26, 15, 7, 27, 11, -2),
    (17, 12, 43, 21, 23, 13),
    (4, 45, 29, 60, 43, 44),
    (-14, -45, -31, -42, -23, -7),
    (-22, -36, -32, -84, -79, -29),
    (-4, 3, -20, -15, 32, 22),
    (35, 42, 58, 63, 41, -5),
    (-4, 6, 10, 30, 29, 22),
    (-1, -15, -11, -24, -37, -17),
    (-4, -21, -5, 6, 5, -8),
    (22, 3, -4, -6, 10, 8),
    (-23, 27, -19, 3, -17, -4),
    (34, 24, 53, 63, 31, 23),
    (-1, 18, -29, 6, 11, 13),
    (29, 3, 34, 27, 20, 43),
    (-29, -18, -13, -24, -8, -10),
    (19, 30, 26, 54, 40, 8),
    (29, 3, 34, 27, -16, -23),
    (22, 33, 53, 48, 19, 5),
    (-5, -24, -28, -18, -2, 8),
    (16, 39, 41, 63, 52, 32),
    (5, 36, 43, 51, 47, 25),
    (-7, -21, -23, -18, -40, 7),
    (13, 9, 53, 45, 25, 35),
    (28, 12, 20, 36, 25, 23),
    (26, 12, 43, 42, 32, -2),
    (7, 9, 11, 21, 43, 20),
    (5, 12, 31, 33, 35, 22),
    (28, 24, 38, 78, 37, 29),
    (38, 69, 85, 135, 83, 40),
    (34, 18, 32, 6, -5, -1),
    (4, 21, 5, 12, 19, 23),
    (-38, 6, -28, -9, -8, -16),
    (26, 69, 43, 93, 62, 22),
    (5, -33, -29, -39, -37, -17),
    (14, 18, -8, -6, 23, -5),
    (-22, -15, -5, -33, -31, -14),
    (13, -3, 8, 6, 16, -13),
    (-14, -30, -58, -75, -71, -46),
    (28, 24, 44, 27, -2, 14),
    (-1, -36, -38, -57, -43, 4),
    (13, -15, -37, -48, -41, -10),
    (-28, -30, -32, -48, -25, -8),
]


def need(condition, message):
    """A check that survives python -O."""
    if not condition:
        sys.exit("FAILED: " + message)


# ---------------------------------------------------------------- Model I

def form(u, v):
    return (-u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]
            + u[4] * v[4] + u[5] * v[5] + u[6] * v[6])


def combo(coeffs, vecs):
    return tuple(sum(c * v[t] for c, v in zip(coeffs, vecs)) for t in range(len(vecs[0])))


SIMPLE = (                      # a_1 ... a_6 inside Z^7
    (0, -1, 1, 0, 0, 0, 0),
    (1, 1, 1, 1, 0, 0, 0),
    (0, 0, -1, 1, 0, 0, 0),
    (0, 0, 0, -1, 1, 0, 0),
    (0, 0, 0, 0, -1, 1, 0),
    (0, 0, 0, 0, 0, -1, 1),
)


def explicit_roots():
    out = []
    for i in range(1, 7):
        for j in range(1, 7):
            if i != j:
                v = [0] * 7
                v[i], v[j] = 1, -1
                out.append(tuple(v))
    for tri in combinations(range(1, 7), 3):
        v = [1] + [1 if t in tri else 0 for t in range(1, 7)]
        out.append(tuple(v))
        out.append(tuple(-c for c in v))
    out.append((2, 1, 1, 1, 1, 1, 1))
    out.append((-2, -1, -1, -1, -1, -1, -1))
    return out


def reflect(v, a):              # a.a = 2
    m = form(v, a)
    return tuple(p - m * q for p, q in zip(v, a))


def orbit(seeds):
    seen = set(seeds)
    todo = list(seen)
    while todo:
        v = todo.pop()
        for a in SIMPLE:
            u = reflect(v, a)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return seen


def inverse(mat):
    n = len(mat)
    m = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
         for i, row in enumerate(mat)]
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        need(p is not None, "Cartan matrix is singular")
        m[c], m[p] = m[p], m[c]
        q = m[c][c]
        m[c] = [x / q for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * z for x, z in zip(m[r], m[c])]
    return [row[n:] for row in m]


class ModelOne:
    def __init__(self):
        for i in range(6):
            for j in range(6):
                need(form(SIMPLE[i], SIMPLE[j]) == CARTAN[i][j], "Gram matrix, model I")
        self.roots = explicit_roots()
        self.root_orbit = orbit(SIMPLE)
        inv = inverse(CARTAN)
        self.w3 = []
        for i in range(6):
            row = [3 * x for x in inv[i]]
            need(all(x.denominator == 1 for x in row), "3 C^-1 is not integral")
            self.w3.append(combo([x.numerator for x in row], SIMPLE))
            need([form(self.w3[i], a) for a in SIMPLE] == [3 * int(i == j) for j in range(6)],
                 "dual basis, model I")
        self.orbits = [orbit([w]) for w in self.w3]
        self.omega = [n for orb in self.orbits for n in sorted(orb)]
        self.index = {n: t for t, n in enumerate(self.omega)}
        self.half = []          # for each root r: bit set of the n in Omega with r.n >= 0
        for r in self.roots:
            b = 0
            for t, n in enumerate(self.omega):
                if form(r, n) >= 0:
                    b |= 1 << t
            self.half.append(b)

    def cone(self, x):
        """Bit set of Omega intersected with C_x, straight from the definition."""
        b = (1 << len(self.omega)) - 1
        for r, h in zip(self.roots, self.half):
            if form(r, x) > 0:
                b &= h
        return b

    def positive(self, c):
        """Bit set of the n in Omega with y.n > 0, y = sum c_i a_i."""
        y = combo(c, SIMPLE)
        b = 0
        for t, n in enumerate(self.omega):
            if form(y, n) > 0:
                b |= 1 << t
        return b

    def label(self, n3):
        """(a_1.n,...,a_6.n) for n stored as 3n."""
        p = [form(n3, a) for a in SIMPLE]
        need(all(q % 3 == 0 for q in p), "coweight with non-integral pairing")
        return tuple(q // 3 for q in p)


def servers(cones, positives):
    """For each x the bit set of list positions k whose vector works for x (Claim B)."""
    out = []
    for c in cones:
        s = 0
        for k, p in enumerate(positives):
            if c & ~p == 0:
                s |= 1 << k
        out.append(s)
    return out


# ---------------------------------------------------------------- Model II

NEIGH = tuple(tuple(j for j in range(6) if j != i and CARTAN[i][j] != 0) for i in range(6))


class ModelTwo:
    def __init__(self):
        for i in range(6):
            need(CARTAN[i][i] == 2 and all(CARTAN[i][j] == -1 == CARTAN[j][i] for j in NEIGH[i]),
                 "Cartan matrix is not simply laced")
        self.rays, self.ray_id = [], {}
        start = tuple(self._ray(tuple(int(i == j) for j in range(6))) for i in range(6))
        self.chambers, self.parent, self.letter = [start], [-1], [-1]
        seen = {start}
        self.levels, lo = [1], 0
        while lo < len(self.chambers):
            hi = len(self.chambers)
            for h in range(lo, hi):
                ch = self.chambers[h]
                for i in range(6):
                    new = [-z for z in self.rays[ch[i]]]
                    for j in NEIGH[i]:
                        for t, z in enumerate(self.rays[ch[j]]):
                            new[t] += z
                    nb = ch[:i] + (self._ray(tuple(new)),) + ch[i + 1:]
                    if nb not in seen:
                        seen.add(nb)
                        self.chambers.append(nb)
                        self.parent.append(h)
                        self.letter.append(i)
            if len(self.chambers) > hi:
                self.levels.append(len(self.chambers) - hi)
            lo = hi

    def _ray(self, v):
        if v not in self.ray_id:
            self.ray_id[v] = len(self.rays)
            self.rays.append(v)
        return self.ray_id[v]

    def good(self, c):
        """Chambers h with y.(h w_i) > 0 for i = 1..6, as a list of booleans."""
        parent, letter = self.parent, self.letter
        table = [tuple(c)]
        ok = [min(c) > 0]
        for h in range(1, len(parent)):
            t = table[parent[h]]
            i = letter[h]
            v = -t[i]
            for j in NEIGH[i]:
                v += t[j]
            u = t[:i] + (v,) + t[i + 1:]
            table.append(u)
            ok.append(min(u) > 0)
        return ok

    def masks(self, vectors):
        m = [0] * len(self.chambers)
        for k, c in enumerate(vectors):
            bit = 1 << k
            for h, g in enumerate(self.good(c)):
                if g:
                    m[h] |= bit
        return m

    def face_groups(self, masks, types):
        """For each face type I: {face key: AND of masks over the chambers containing it}."""
        for I in types:
            acc = {}
            get = acc.get
            if len(I) == 1:
                keys = [ch[I[0]] for ch in self.chambers]
            else:
                keys = [tuple([ch[i] for i in I]) for ch in self.chambers]
            for key, m in zip(keys, masks):
                acc[key] = get(key, -1) & m
            yield I, acc


ALL_TYPES = [I for size in range(1, 7) for I in combinations(range(6), size)]


def parabolic_order(J):
    """Order of the subgroup generated by s_j, j in J, from the types of its components."""
    J, total = set(J), 1
    while J:
        comp, todo = set(), [min(J)]
        while todo:
            v = todo.pop()
            if v not in comp:
                comp.add(v)
                todo.extend(u for u in NEIGH[v] if u in J)
        J -= comp
        n = len(comp)
        hub = any(sum(u in comp for u in NEIGH[v]) == 3 for v in comp)
        fact = 1
        for q in range(2, n + 1):
            fact *= q
        if not hub:
            total *= fact * (n + 1)                          # A_n
        else:
            need(n < 6, "parabolic_order is for proper subsets")
            total *= fact * 2 ** (n - 1)                     # D_4 or D_5
    return total


def poincare(degrees):
    p = [1]
    for d in degrees:
        q = [0] * (len(p) + d - 1)
        for i, c in enumerate(p):
            for j in range(d):
                q[i + j] += c
        p = q
    return p


# ---------------------------------------------------------------- main

def parse(argv):
    vectors, notes, i = [tuple(v) for v in VECTORS], [], 0
    dropped = None
    while i < len(argv):
        if argv[i] == "--drop" and i + 1 < len(argv):
            dropped = int(argv[i + 1])
            need(1 <= dropped <= len(vectors), "--drop out of range")
            notes.append("vector %d removed" % dropped)
            i += 2
        elif argv[i] == "--set" and i + 3 < len(argv):
            k, e, v = (int(z) for z in argv[i + 1:i + 4])
            need(1 <= k <= len(vectors) and 1 <= e <= 6, "--set out of range")
            old = vectors[k - 1]
            vectors[k - 1] = old[:e - 1] + (v,) + old[e:]
            notes.append("vector %d entry %d: %d -> %d" % (k, e, old[e - 1], v))
            i += 4
        else:
            sys.exit("usage: [--drop K] [--set K I V]")
    if dropped is not None:
        del vectors[dropped - 1]
    return vectors, notes


def main():
    vectors, notes = parse(sys.argv[1:])
    altered = bool(notes)
    if altered:
        print("ALTERED DATA: " + "; ".join(notes))
    need(len(VECTORS) == 54 and all(len(v) == 6 for v in VECTORS), "list is not 54 x 6")
    need(all(type(c) is int for v in vectors for c in v), "non-integer entry")
    need(len(set(VECTORS)) == 54, "repeated vector in the list")
    print("data: 54 vectors, all different; %d in use" % len(vectors))

    # ---- Claim A
    one = ModelOne()
    need(len(set(one.roots)) == 72 and all(form(r, r) == 2 for r in one.roots)
         and all(form(r, (3, 1, 1, 1, 1, 1, 1)) == 0 for r in one.roots), "explicit root list")
    sizes = [len(o) for o in one.orbits]
    claim_a = (one.root_orbit == set(one.roots) and len(one.root_orbit) == 72
               and sorted(sizes) == sorted([27, 72, 216, 720, 216, 27])
               and len(set(one.omega)) == len(one.omega) == 1278)
    print("roots: %d; orbit sizes of w_1..w_6: %s; total %d, distinct %d"
          % (len(one.root_orbit), sizes, len(one.omega), len(set(one.omega))))
    print("CLAIM A: %s" % claim_a)

    # ---- Claim B, from the definition
    cones = [one.cone(x) for x in one.omega]
    for t, c in enumerate(cones):
        need(c >> t & 1, "x is not in C_x")
    positives = [one.positive(c) for c in vectors]
    serve = servers(cones, positives)
    bad_b = [t for t, s in enumerate(serve) if s == 0]
    claim_b = not bad_b
    print("Omega meets C_x in %d..%d elements" % (min(bin(c).count("1") for c in cones),
                                                 max(bin(c).count("1") for c in cones)))
    print("CLAIM B: %s   (x in Omega without a vector: %d of %d)"
          % (claim_b, len(bad_b), len(one.omega)))
    if bad_b:
        print("   first such x, as (a_1.x,...,a_6.x): %s" % (one.label(one.omega[bad_b[0]]),))

    # ---- Claim C, by chambers and faces
    two = ModelTwo()
    N = len(two.chambers)
    need(N == 51840, "number of chambers is %d" % N)
    need(two.levels == poincare((2, 5, 6, 8, 9, 12)), "length distribution of W")
    print("chambers: %d; number at each distance from D agrees with degrees 2,5,6,8,9,12" % N)
    masks = two.masks(vectors)
    faces = bad_c = euler = 0
    first_bad = None
    ray_serve = {}
    for I, acc in two.face_groups(masks, ALL_TYPES):
        J = [j for j in range(6) if j not in I]
        need(len(acc) * parabolic_order(J) == N, "number of faces of type %s" % (I,))
        faces += len(acc)
        euler += (-1) ** (len(I) - 1) * len(acc)
        zero = [key for key, m in acc.items() if m == 0]
        bad_c += len(zero)
        if zero and first_bad is None:
            first_bad = zero[0] if isinstance(zero[0], tuple) else (zero[0],)
        if len(I) == 1:
            need(not set(acc) & set(ray_serve), "a ray of two types")
            ray_serve.update(acc)
    need(euler == 0, "Euler characteristic of the 5-sphere")
    claim_c = bad_c == 0
    print("CLAIM C: %s   (nonzero faces without a vector: %d of %d)" % (claim_c, bad_c, faces))
    if first_bad is not None:
        x = tuple(sum(z) for z in zip(*(two.rays[t] for t in first_bad)))
        print("   first such x, as (a_1.x,...,a_6.x): %s" % (x,))

    # ---- the two models against each other
    labels = [one.label(n) for n in one.omega]
    need(set(labels) == set(two.rays) and len(two.rays) == 1278, "Omega differs between models")
    to_one = {two.ray_id[lab]: t for t, lab in enumerate(labels)}
    chamber_bits = []
    for ch in two.chambers:
        b = 0
        for q in ch:
            b |= 1 << to_one[q]
        chamber_bits.append(b)
    star = [0] * 1278
    for ch, b in zip(two.chambers, chamber_bits):
        for q in ch:
            star[to_one[q]] |= b
    need(star == cones, "C_x is not the union of the chambers containing x")
    for I in ALL_TYPES:         # the lemma for one x in each type of face
        x = combo([1] * len(I), [one.w3[i] for i in I])
        ids = [two.chambers[0][i] for i in I]
        u = 0
        for ch, b in zip(two.chambers, chamber_bits):
            if all(ch[i] == q for i, q in zip(I, ids)):
                u |= b
        need(u == one.cone(x), "lemma fails for face type %s" % (I,))
    need(all(ray_serve[q] == serve[t] for q, t in to_one.items()),
         "the two methods disagree about which vector works for which x")
    need(claim_b == claim_c, "B and C have different answers")
    print("cross-checks: same Omega, C_x = union of chambers containing x (all 1278 rays and"
          " all 63 face types), same (x, y) table from both methods")

    # ---- controls and lower bound, on unaltered data only
    if not altered and claim_b:
        controls(one, two, vectors, cones, serve, masks)
        lower_bound(one, serve)

    if not (claim_a and claim_b and claim_c):
        sys.exit("RESULT: A %s, B %s, C %s" % (claim_a, claim_b, claim_c))
    print("RESULT: A, B and C are all true")


def controls(one, two, vectors, cones, serve, masks):
    """Damage the data in small ways and see the tests fail."""
    hist = {}
    for s in serve:
        q = bin(s).count("1")
        hist[q] = hist.get(q, 0) + 1
    print("number of x in Omega served by exactly q vectors: %s" % sorted(hist.items()))
    # remove one vector
    lost, removable = [], []
    for k in range(len(vectors)):
        rest = ((1 << len(vectors)) - 1) & ~(1 << k)
        f = sum(1 for s in serve if s & rest == 0)
        lost.append(f)
        if f == 0:
            removable.append(k + 1)
    print("removal control: x left without a vector when vector k is removed, k = 1..%d:" % len(vectors))
    print("   %s" % lost)
    print("   vectors that can be removed singly: %s" % (removable or "none"))
    # change one entry by +1 or -1
    breaking, tried, first = 0, 0, None
    for k, c in enumerate(vectors):
        only = [t for t, s in enumerate(serve) if s == 1 << k]
        for i in range(6):
            for d in (1, -1):
                new = c[:i] + (c[i] + d,) + c[i + 1:]
                p = one.positive(new)
                tried += 1
                if any(cones[t] & ~p for t in only):
                    breaking += 1
                    if first is None:
                        first = (k, i, d, new)
    print("entry control: of %d changes of one entry by +-1, %d make Claim B false" % (tried, breaking))
    if first is not None:
        k, i, d, new = first
        ok = two.good(new)
        bit = 1 << k
        changed = [(m & ~bit) | (bit if g else 0) for m, g in zip(masks, ok)]
        bad = sum(1 for _, acc in two.face_groups(changed, ALL_TYPES[:6])
                  for m in acc.values() if m == 0)
        need(bad > 0, "chamber method does not see the damaged entry")
        print("   first: --set %d %d %d ; the chamber method also fails, at %d rays"
              % (k + 1, i + 1, new[i], bad))


def lower_bound(one, serve):
    """No list of fewer than 54 real vectors can satisfy Claim B.

    Let M be the two orbits of size 27.  Every root r has r.x in {-1,0,1} for x in M.  Take
    x != x' in M and n = x - x', not 0.  If r.x > 0 then r.x = 1 >= r.x', so r.n >= 0: n is in
    C_x.  In the same way -n is in C_x'.  A vector y good for both would have y.n > 0 and
    y.(-n) > 0.  So the 54 points of M need 54 different vectors.  (n need not be in Omega;
    but n lies in C_x and -n in C_x', which are cones over their points of Omega by the
    argument for B => C, so y > 0 on those points already gives y.n > 0 and y.(-n) > 0.)
    """
    M = [n for orb in one.orbits if len(orb) == 27 for n in sorted(orb)]
    need(len(set(M)) == 54, "the two small orbits do not have 54 points")
    pair = {x: [form(r, x) for r in one.roots] for x in M}      # 3 times r.x
    need(all(q in (-3, 0, 3) for row in pair.values() for q in row), "M is not minuscule")
    for x, z in combinations(M, 2):
        for p, q in zip(pair[x], pair[z]):
            need(not (p > 0 and p - q < 0) and not (q > 0 and q - p < 0), "n = x - x' fails")
    used = [serve[one.index[x]] for x in M]
    need(all(bin(s).count("1") == 1 for s in used) and len(set(used)) == 54,
         "the 54 points do not use 54 different vectors")
    print("lower bound: the 54 points of the two orbits of size 27 need pairwise different"
          " vectors, so no list of fewer than 54 works; here each of them has exactly one")


if __name__ == "__main__":
    main()
