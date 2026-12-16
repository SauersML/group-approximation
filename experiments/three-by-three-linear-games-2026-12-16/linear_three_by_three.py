#!/usr/bin/env python3
"""Test of the theorem on 3 x 3 tables with linear rules.  Standard library only.
Random tables of Pauli operators on n qubits whose rows and columns commute are generated.  All linear relations
(with signs) that hold in the rows and columns are taken as the rules.  Then the recipe of the proof is carried out:
loops, sign functional sigma, form F, characteristic loop p*, functional lambda, classical part kappa.
The resulting operators sign * (magic square operator)^lambda on two qubits are checked against ALL rules."""
import random, sys
def par(x): return bin(x).count('1') & 1
# Hermitian Pauli: (x, z, s) means (-1)^s i^{|x&z|} X^x Z^z
def mul(p, q):                                  # product of commuting Hermitian Paulis
    (a, b, s), (c, d, t) = p, q
    assert not (par(a & d) ^ par(b & c))
    e = bin(a & b).count('1') + bin(c & d).count('1') + 2 * bin(b & c).count('1') - bin((a ^ c) & (b ^ d)).count('1')
    assert e % 2 == 0
    return (a ^ c, b ^ d, (s + t + (e // 2)) % 2)
def omega(p, q): return par(p[0] & q[1]) ^ par(p[1] & q[0])
# linear algebra over F_2; vectors are integers
def kernel(rows, n):                            # all x in F_2^n with <row, x> = 0
    piv = {}
    for r in rows:
        for p, v in piv.items():
            if r >> p & 1: r ^= v
        if r:
            p = r.bit_length() - 1
            for q in list(piv):
                if piv[q] >> p & 1: piv[q] ^= r
            piv[p] = r
    out = []
    for f in range(n):
        if f not in piv:
            x = 1 << f
            for p, v in piv.items():
                if v >> f & 1: x |= 1 << p
            out.append(x)
    return out
def solve(eqs, n):                              # eqs: (row, rhs); one solution or None
    sol = kernel([r | (b << n) for r, b in eqs], n + 1)
    for x in sol:
        if x >> n & 1: return x & ((1 << n) - 1)
    return None
SQ = [[(0,1,0),(0,2,0),(0,3,0)], [(2,0,0),(1,0,0),(3,0,0)], None]   # Z1? any magic square: rows 1,2 and derived row 3
SQ[2] = [mul(SQ[0][j], SQ[1][j]) for j in range(3)]
E = [None] * 3; Fc = [0, 0, 0]
for i in range(3):
    t = mul(mul(SQ[i][0], SQ[i][1]), SQ[i][2]); assert t[:2] == (0, 0); E[i] = t[2]
for j in range(3):
    t = mul(mul(SQ[0][j], SQ[1][j]), SQ[2][j]); assert t[:2] == (0, 0); assert t[2] == 0
assert sum(E) % 2 == 1
def table(n, tries, rng):
    C = [[[] for _ in range(3)] for _ in range(3)]
    for _ in range(tries):
        i, j = rng.randrange(3), rng.randrange(3)
        con = [v for k in range(3) for v in C[i][k] if k != j] + [v for k in range(3) for v in C[k][j] if k != i] + C[i][j]
        K = kernel([(v[1] | v[0] << n) for v in con], 2 * n)      # (x | z<<n) with x.z' + z.x' = 0
        if not K: continue
        w = 0
        for b in K:
            if rng.random() < .5: w ^= b
        x, z = w & ((1 << n) - 1), w >> n
        if (x or z) and all((x, z) != v[:2] for v in C[i][j]): C[i][j].append((x, z, rng.randrange(2)))
    return C
def test(n, tries, rng):
    C = table(n, tries, rng)
    off, N = {}, 0
    for i in range(3):
        for j in range(3): off[i, j] = N; N += len(C[i][j])
    bit = lambda i, j, k: 1 << (off[i, j] + k)
    def rels(cells):                            # all relations of a row or column: (vector in F_2^N, sign)
        gens = [(bit(i, j, k), C[i][j][k]) for i, j in cells for k in range(len(C[i][j]))]
        m = len(gens); out = []
        for y in kernel([sum(((g[c] >> q) & 1) << t for t, (_, g) in enumerate(gens)) for c in (0, 1) for q in range(n)], m):
            p = (0, 0, 0); v = 0
            for t in range(m):
                if y >> t & 1: p = mul(p, gens[t][1]); v ^= gens[t][0]
            assert p[:2] == (0, 0); out.append((v, p[2]))
        return out
    lines = [[(i, j) for j in range(3)] for i in range(3)] + [[(i, j) for i in range(3)] for j in range(3)]
    R = [rels(L) for L in lines]; line_sign = E + Fc
    mask = lambda i, j: sum(bit(i, j, k) for k in range(len(C[i][j])))
    # loops: vectors p that lie in the span of the row relations and in the span of the column relations
    rowr = [r for i in range(3) for r in R[i]]; colr = [r for j in range(3, 6) for r in R[j]]
    allr = rowr + colr; m = len(allr)
    K = kernel([sum(((allr[t][0] >> q) & 1) << t for t in range(m)) for q in range(N)], m)
    loops = []
    for y in K:
        p = 0; sg = 0
        for t in range(m):
            if y >> t & 1:
                sg ^= allr[t][1]
                if t < len(rowr): p ^= allr[t][0]
        loops.append((p, sg))
    def val(vec, i, j):
        q = (0, 0, 0)
        for k in range(len(C[i][j])):
            if vec & bit(i, j, k): q = mul(q, C[i][j][k])
        return q
    form = lambda p, q: omega(val(p, 0, 0), val(q, 1, 1))
    for p, sg in loops:
        assert form(p, p) == sg
        for q, _ in loops:
            assert form(p, q) == form(q, p)
            assert all(omega(val(p, i, j), val(q, k, l)) == form(p, q) for i in range(3) for j in range(3) for k in range(3) for l in range(3) if k != i and l != j)
    odd = any(s for _, s in loops)
    y = solve([(sum(form(q, p) << t for t, (q, _) in enumerate(loops)), sg) for p, sg in loops], len(loops)) if loops else 0
    assert y is not None
    ps = 0
    for t, (q, _) in enumerate(loops):
        if y >> t & 1: ps ^= q
    lam = {(i, j, k): omega(C[i][j][k], val(ps, (i + 1) % 3, (j + 1) % 3)) for i in range(3) for j in range(3) for k in range(len(C[i][j]))}
    lv = lambda v, i, j: sum(lam[i, j, k] for k in range(len(C[i][j])) if v & bit(i, j, k)) % 2
    eqs = []
    for a, L in enumerate(lines):
        for v, sg in R[a]:
            t = {lv(v, i, j) for i, j in L}; assert len(t) == 1            # lambda is the same in the three cells
            eqs.append((v, sg ^ (line_sign[a] & t.pop())))
    kap = solve(eqs, N) if N else 0
    assert kap is not None
    new = lambda i, j, k: ((SQ[i][j] if lam[i, j, k] else (0, 0, 0))[:2] + ((SQ[i][j][2] * lam[i, j, k] + (kap >> (off[i, j] + k) & 1)) % 2,))
    for a, L in enumerate(lines):                                          # check ALL rules with two qubits
        for v, sg in R[a]:
            p = (0, 0, 0)
            for i, j in L:
                for k in range(len(C[i][j])):
                    if v & bit(i, j, k): p = mul(p, new(i, j, k))
            assert p == (0, 0, sg)
    return odd, len(loops), N
if __name__ == '__main__':
    rng = random.Random(16); cnt = {}
    for n, tries, rep in ((2, 30, 400), (3, 40, 400), (4, 60, 300), (6, 90, 120), (8, 120, 40)):
        res = [test(n, tries, rng) for _ in range(rep)]
        print('%d qubits: %d random tables, %d without classical solution, at most %d independent loops and %d generators; two qubits suffice in all' %
              (n, rep, sum(o for o, _, _ in res), max(l for _, l, _ in res), max(g for _, _, g in res)), flush=True)
