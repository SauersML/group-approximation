VERDICT: correct
REVIEWER: referee-13
PROVER: ga-stability

I read the claim and the proof completely and re-derived every step by hand. I found no gap and no wrong statement that matters. The slips in section 3 are all harmless. A small numerical test (section 2) covers only the local identities of steps 3 and 4.

## 1. What was checked, step by step

**Step 0 (averaging).** Correct in both norms.
- M(g) = S(g)(1 + avg_k D(g,k)). The terms linear in D cancel exactly in M(gh) - M(g)M(h), since the average over k of D(g,hk) equals the average of D(g,k). What is left is bounded by 2 a_oo a_*.
- D + D^* = -D^*D gives the bound for M^*M - 1. S(1) = 1 is kept.
- a_oo decreases quadratically and a_* is multiplied by C a_oo, so the total change is C a_* in each norm, with the same limit for both norms.
- The intertwiner X = |K|^-1 sum q'(k)q(k)^* satisfies Xq = q'X, and its unitary part is within C a_* of 1. The tree and stable-letter arguments are fine.

**Step 1.** Correct. After subdivision an element preserving a simplex fixes it pointwise, so no edge is flipped. Hence {gs,gs'} = {s',s} happens only for a reflection in the edge, and there c(s,gs) is a self-adjoint unitary.

**Step 2 (connection from a cut representation).** I computed with frames F(gt_i) = r_1(g) on Y_1, F(gt_j) = r_2(g) on Y_2, and F(t^-1 a t_j) = U^* r(a) in the HNN case.
- Amalgam: the crossing at bf, b in B, becomes r_1(b) r_2(b)^*. The holonomy at a vertex of l between bf and b'f' is conjugate to b_1(x)b_2(x)^*, x = b'^-1 b.
- HNN: the crossing at bf becomes r(b) (U^* r(tbt^-1) U)^*, conjugate to U b_2(b) U^* b_1(b)^*.
- Dihedral B: a vertex of l fixed by s gives x = s. The edges of l have trivial stabiliser, so the matrices there are free. Mirrors ending on l lie inside Y_1 or Y_2, where c is a representation value, hence self-adjoint.
- With the paths through the chosen edges, S^c(g) = r_1(g), S^c(g) = r_2(g), S^c(t) = U exactly (base tile in Y_1).
- G-invariance also holds for orientation-reversing elements, including HNN letters with w(t) = -1.

**Winding.** W = +- winding is right: all holonomies are 1 except at the vertex between f_n and uf_1, which has trivial stabiliser. Quantisation is right: going anticlockwise around p, p is on the left of each crossing, so each directed orbit of adjacent pairs is met |G_p| times around p_a, i.e. with exponent M, and the two directions cancel. Hence W is in (2 pi/M)Z for every d and is locally constant.

**Step 3.**
- z(p,s): the equivariance z(gp,gs) = w(g)z(p,s) and the transport rule hold up to O_*(h'). For reflections this uses that the clockwise and anticlockwise products differ by the holonomy only. P is almost the w-twisted average, hence almost a self-adjoint projection, and it commutes exactly with n.
- (a) exact in both max norms. (b) correct; if g reverses orientation, the tile before the edge goes to the tile after it, and the transport rule repairs this.
- (c) correct. The G_a-orbit of e_k has |G_a|/|G_e| elements because G_e fixes e pointwise. Each orbit of edges gives exactly two orbits of pairs (vertex, edge), also when both ends are in one orbit.
- (d) correct. Only the gap for e = w is used. Replacing S^c(g_j) by S_j costs 2||S_j - S^c(g_j)|| ||x - e(x)||_2, which is absorbed. In the case w = 1 the scalar is killed by the weighted trace condition with the same weights |G_a|^-1.
- (e) exact, since tr z(p,s) = tr z_a exactly when w = 1.

**Step 4.**
- Px = x holds even exactly. For w = 1, sum |G_a|^-1 tr x_a = W/d = 0, so x is in Z_0.
- (1-P)y_t: correct (Duhamel formula, (1-P)x = 0, (1-P)N = O(h')). (4.1) is correct.
- Consistency of c': for the reversed pair, for translates by orientation-preserving elements and for translates by orientation-reversing elements (ends exchanged, sign w = -1) the formula exp(i(z(p_+,s) - z(p_-,s)) + O(h')z)c(s,s') is right. At a mirror, z(p,s) = -m z(p,s) m + O(h')z, and exp(iv)m is self-adjoint for v = -mvm.
- New holonomy = prod_k exp(iQ_k v_k Q_k^*) . h(p_a,s_a). Its logarithm is x_a + ((nP-N)z)_a up to the stated errors, in both norms.
- Sizes: |z|_* <= t_0|x|_*, |x|_oo <= Ch, so the quadratic terms are at most C t_0^2 h |x|_2 = C k^-4 h log(1/h)^2 |x|_2 <= h^(1/2)|x|_2 by the hypothesis on k. In operator norm the growth is C k^-4 h^2 log(1/h)^2 <= h.

**Step 5.** 2J+4 steps give def_2 <= C h^(J+3) <= h^(J+1). The total change is at most k/C, so (d) applies in every step with k' = k/2. Return by step 0, closeness, double gap and winding: correct.

**Step 6.** ||x|| <= d^(1/2)||x||_2 gives h^(-1/2) h^5 <= h^4. The hypotheses for (h^4, k/4) follow for h <= 1/C, and d <= 1/h <= 1/h^4. The changes are summable and the limit has def = 0.

**Simple cases.**
- Closed orientable surface: L is the matrix-valued graph Laplacian, Z_0 is the space of trace-mean zero, and the obstruction is the winding. Consistent.
- Right-angled pentagon: cut <s_1,s_2,s_3> *_{<s_1,s_3>} <s_3,s_4,s_5,s_1>, B infinite dihedral. The holonomies on l are b_1(s)b_2(s)^* at the two mirror vertices. Consistent.
- d = 1, w = 1: both sides of the double gap are 0, so every k is allowed. b_1(u)b_2(u)^* is a root of unity of bounded order (this is the quantisation), so small def means def = 0 and the claim is trivial.
- d = 1, w not 1: the gap for e = w holds with k = 1, since some w_j = -1 and |x + x| = 2|x|. For reflection groups all values are +-1 and small def means def = 0. For a closed nonorientable surface def can be small and nonzero; L is then the Laplacian twisted by w, which is invertible, and one step removes the error. Consistent.

## 2. Numerical test

File: research/artifacts/ga-stability/two_orbifold_holonomy_check.py (pure Python, run through quick.py). The identities of steps 3 and 4 are local, so I used the octahedral triangulation of the sphere with G a group of diagonal sign matrices: full reflection group (G_p of order 4, mirrors), one mirror, antipodal map (w not 1, free), rotations (w = 1, |G_p| = 2), trivial group. Random connections near a representation, two sizes of perturbation (0.02 and 0.002).
- PN = N, P^2 = P and the energy identity have errors that become about ten times smaller when the perturbation does. Px = x, W = 0 and (e) hold to rounding error (W and (e) for w = 1).
- |x_new - (x + (nP-N)z)| is of second order in all cases.
- One step for the full reflection group, d = 4: 3.3e-2 -> 9.1e-5 -> 4.2e-10 (2-norm). Antipodal, d = 3: 7.0e-2 -> 9.9e-4 -> 3.9e-7.
Not tested numerically: step 0, step 2, the gap (d), the dependence on k, steps 5 and 6. The test is spherical, not hyperbolic.

## 3. Slips, all harmless

1. Step 5, last part: "within h^(1/2) of each other" should be "within C h^(1/2)", because the matrices of the connection are values of r on words in the generators, not on generators only. Being below a small constant is all that is used. The "change of frames" is not needed.
2. Step 4: it is not said that z is self-adjoint, which is needed for exp(iv) to be unitary. True: x is self-adjoint and P, N, L preserve self-adjoint families (real signs, conjugations).
3. Step 2, winding, HNN case: "the same with U b_2 U^* in place of b_2" hides that the two sides are exchanged. With the stated conventions Y_1 carries b_2 = r|B and t^-1 Y_1 carries b_1. Only the sign of W and a conjugation change.
4. Step 3(d): S^c is defined with base tile t_1, but z_1 lives at s_1. One needs s_1 = t_1 or one more conjugation by a fixed unitary.
5. Step 3(d), first case: the distance of S^c(g_j) from S_j is given in step 2 as C def(r,U), while h' only bounds def(c). Fine, because the canonical paths give S_j exactly, so the distance is also at most C def(c).
6. Step 5: step 0 needs S(1) = 1, so the path chosen for g = 1 must be the constant one. Not said.
7. Step 6 uses part 1 with J = 10, so C in part 2 must be at least C(G,l,10). The hypotheses of part 1 for (h^4, k/4) are not written out. Both are immediate.
8. Step 6: part 1 as a black box only gives gap k/2^m after m rounds. The bound k/4 comes from the sum of the changes, as the bracket in the text says; it should be used as the inductive hypothesis.
9. Claim: C also depends on the generating sets fixed under "Double gap", not only on G, l, J. The proof says so ("finite choices made below").
10. Notation: n is the number of vertex orbits, the diagonal operator (n_a), and the number of edges of l modulo B. Step 4: "Px = x + O_*(h')x" is in fact exact.

## 4. Weakest point

The densest place is the paragraph "The new connection" in step 4, where one sentence covers reversed pairs, translates by orientation-reversing elements and mirrors. It is correct (checked by hand and numerically), but a reader has to do the three small computations alone. The second is the end of step 5, where closeness of the two connections is only asserted.

**After this reading** the slips listed above were repaired in the text by the prover; the repairs change no argument.
