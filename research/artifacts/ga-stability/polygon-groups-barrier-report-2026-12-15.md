VERDICT: no obstruction found
REVIEWER: ga-stability-referee-10
PROVER: ga-stability

Object: "The right-angled Coxeter group W_n of a cycle of length n >= 5 is flexibly Hilbert-Schmidt stable".

Scope: a search for structural reasons why the argument must fail or proves too much. I read the main proof, the five lemmas with their proofs, and the cited statement on diagonal projections with its proof. I recomputed the identities the argument hinges on. This is not a certification of every constant.

## Summary

1. For K_{3,3} the argument breaks in five separate steps (section a). For n = 4 it breaks only at the path lemma, which is never reached, because step 1 of the main proof already finishes. So it does not prove too much on these tests.
2. All extreme cases I tried are handled correctly. The small numerical checks (least eigenvalues are approximate) of the path lemma, the rotation, the bending formula and the rounding function agree with the text (section b).
3. I found no hidden dependence on the dimension (section c).
4. There is a winding-number phenomenon with twisted coefficients. It sits exactly in the operators that anticommute with all S_i, and the second inequality of "double gap" is the right condition to remove it (section d).
5. The order of quantifiers is correct (section e).
6. I found no paper that decides the pentagon. The weaker "very flexible" version for W_n follows from a March 2026 preprint that the statement does not mention (section f).
7. Problems found: one citation gap and four small points of exposition (last section). None affects the proof.

## (a) Transcription to n = 4 and to K_{3,3}

### K_{3,3}: W = A x B, A = <a_1,a_2,a_3>, B = <b_1,b_2,b_3>, both Z/2*Z/2*Z/2

The mirror a_1 plays the role of S_2. Its neighbours are b_1, b_2, b_3 instead of S_1, S_3.

| Step | K_{3,3} |
|---|---|
| Main 1 (split off small type I) | works for every group |
| Main 2 (small projection commuting with the neighbours) | BREAKS. It uses that two reflections generate an algebra of type I_1 and I_2. Three reflections can generate a II_1 factor. If the a_i act as scalars, then B'' = Q, the relative commutant is the centre, and no small projection exists. |
| Main 3 (decay of the killed flow) | works once f is given |
| Main 4 (enlarge f inside the commutant of the neighbours) | BREAKS. It uses a basis that diagonalises the single unitary S_1 S_3, and then the relation S_3 (S_1 S_3) S_3 = (S_1 S_3)^* to make e commute with both neighbours. Three reflections have no such basis. |
| Path lemma | BREAKS. Without a_1 the group is D_inf x B. Its irreducible representations are s (x) t with dim s <= 2. A uniform gap forces the prescribed B-part to be a multiple of an irreducible t with a uniform gap, so it cannot be prescribed. |
| Rotation in the attachment lemma | the algebra works for any link; the input from the path lemma is missing |
| Rounding step | BREAKS twice. Moving the error to one pair needs a cycle: here a_1 must be moved into the commutant of three reflections at once, which is what fails for products of free groups. The spectral rounding of one rotation has no analogue either. |
| Newton step | BREAKS. For an irreducible s (x) t with all traces of the generators zero, H^1(A; Ad s) has dimension 1 + (dim s)^2/2, and the same for B. By Kuenneth, H^2(W; Ad) has dimension at least (1 + (dim s)^2/2)(1 + (dim t)^2/2), whatever the gap is. For W_n, H^2(W_n; Ad) is dual to the space of x that anticommute with all S_i, so a double gap kills it. |

So the proof uses two real properties of the polygon: every link is dihedral (type I, degree at most 2), and there is Poincare duality in dimension 2 with a sign twist. K_{3,3} has neither.

### n = 4: W_4 = D_inf x D_inf

- Main 1: all irreducible representations have dimension at most 4 <= 2E. So p = 1 and the proof ends there with the correct conclusion.
- Path lemma: BREAKS. It puts S_4 = 1 (x) Q and S_5 = ... = S_n = s_z (x) 1, which needs a fifth vertex. For n = 4 the path group is D_inf x Z/2, with irreducible representations of dimension at most 2, so property 3 is false in dimension 24m.
- Rounding and Newton steps: they go through for n = 4 and are true there. The limit has a double gap, so it is irreducible and d <= 4. The transcribed lemmas therefore say that a double gap k and a defect h cannot coexist for 5 <= d <= h^-12 when k^4 >= C h^(1/2) log(1/h)^2. This is consistent with amenability: by a heuristic Foelner count, approximate representations of Z^2 with defect h in large dimension have gap at most about h^(1/2).

### A further test: Euler characteristic

Let S be an exact d-dimensional representation of W_n with a double gap, and tau the normalised trace. Computing the cohomology of W_n with coefficients in Ad from the polygon gives

dim H^1 = 1 + (n/4 - 1) d^2 - (d^2/4) sum_i tau(S_i S_{i+1})^2,

so sum_i tau(S_i S_{i+1})^2 <= n - 4 + 4/d^2. If the theorem is true, every representation in a matrix ultraproduct that generates an algebra without small type I summands must satisfy this in the limit. A violation would refute the theorem. There is none: apply the same count to the representation s_i -> S_i (x) S_i^op in M (x) M^op, with its finite trace. When the generated algebra is of type II_1, the invariant and the anti-invariant vectors have dimension 0, so sum_i tau(S_i S_{i+1})^2 <= n - 4 holds without the theorem. The tuple that the attachment lemma produces from S_i = 1, e = 1 satisfies the bound too (left side 13/625).

## (b) Small and extreme cases

Checked by hand:
- **All S_i = 1.** Type I_1, removed in main 1. In the attachment lemma (H) forces e = 1, m = d; then P = 1 and the lemma holds in dimension 25d.
- **S_i = 1 for most i.** If at most two non-adjacent mirrors are nontrivial, the algebra is of type I_{<=2} and is removed in main 1. If only S_1, S_3, S_4 are nontrivial, II_1 factors can occur and main 2 applies without change.
- **d = 1.** The double gap holds trivially (commutator part empty, anticommutator part 2|x|).
- **T + (-T).** The swap x anticommutes with all S_i. The anticommutator half of the gap is 0, and (H) with a = -1 forces e to see x. The doubled tuple in main 3 and in the gap lemma is there for this, and it is used correctly: the entries of x in ker L satisfy S_j y = +-y S_j and y f = 0, hence y Q f = 0, hence y = 0.
- **e of rank 1.** Allowed; the gap constant is c k d^-3. The counting argument in (1.1) is right: at least P/2 almost orthogonal projections of rank at least 12m do not fit in dimension d <= P m.
- **e = 1.** P = 1, and the claim (1.1) is a dimension count (24m > d).
- **Two neighbours that anticommute on a 2-dimensional subspace.** In the rounding step y = 0 there and sgn(0) = 1 gives a commuting reflection. The Hilbert-Schmidt cost is small. The attachment lemma leaves the large operator norm of this commutator unchanged; this is harmless, because the gap lemma starts with rounding.
- **Main 2, sharpness.** For Q = M_m with m = 2E+1, the commutant of a dihedral algebra contains exactly the needed E+1 orthogonal projections in the worst case. The count m <= 2s is right.

Small computations (pure Python, real or complex matrices, a few seconds in total):
- **Rotation.** g_20 c_1 - g_10 c_2 = -2 g_01 g_02 confirmed for a generic g in SO(3).
- **Path lemma, m = 1, all four sign choices of (D_1,D_3).** Relations, involutions and the isometry identities hold to rounding error. Without S_2 the square roots of the least eigenvalues are 0.36 to 0.41 (commutators) and 0.35 to 0.38 (anticommutators). For q = 0.2 and q' = 0.9 the intertwiner bound is 0.10. The finite check reaches all 66 pairs.
- **Attachment.** For d = 1 (all S_i = 1, all S_i = -1) and d = 2 (an irreducible tuple with e of rank 1; a tuple with S_1, S_2 anticommuting) the commutators keep their Hilbert-Schmidt norm and their 4-norm, and both gaps are positive (at least 0.44 and 1.6). In the control S_i = 1, d = 2, e of rank 1, where (H) fails, the commutator gap is 0, as it must be.
- **Bending.** For an irreducible representation of W_5 in dimension 4, perturbed so that only [S_5,S_1] is not 0, the closing defect goes 2.6e-2, 1.1e-6, 1e-15, and the other four commutators stay 0.
- **Rounding function p.** |p(z) - z| <= 3.2 h, at most 2N values, separation at least 1.5 h, also for w close to 0 and to h'.

## (c) Dependence on the dimension

- **Newton step.** e^{-tL} is a contraction in both norms because the coefficients of e^{-tE_i} have absolute sum 1. The operator norm of x_i is bounded by t_0 ||z||, with a log(1/h) and no log d. The Hilbert-Schmidt gain comes only from the gap. The operator-norm defect is not improved, and the claim says so.
- **Rounding step.** The operator-norm part comes only from p(u) - u. Everything else is Hilbert-Schmidt. The count of eigenvalues near breakpoints is a fraction, not a number.
- **Case distinction.** ||b_j|| <= d^(1/2) h^8 <= h^2 for d <= h^-12. For d > h^-12 the additive error h^8 enters only through h^16/b, which is far below K^-2 by (0), and d >= 2K holds. The two cases match.
- **Diagonal projection.** This is where a log d would normally appear. The proof avoids it by one dominating spectral projection and by iterating the Marcus-Spielman-Srivastava partition log_2 K times, with a convergent product of losses. I checked these steps and found no d. The passage from projections to self-adjoint elements is the usual co-area argument and is also free of d.
- **Iteration.** log(1/k_j) grows like 2^j and log(1/h_j) like 3^j, so (0) persists. The product of the factors 1 + 288/K_i converges. Case (b2) occurs only finitely often for a given d, and after that the convergence is in operator norm in a fixed dimension.

## (d) Index or winding-number obstructions

- **Untwisted.** H^2(W_n; Q) = 0. K_0 of C*(W_n) is free of rank 2n+1 and comes from the finite subgroups, and K_1 = 0. So the K-theoretic data of an operator-norm approximate representation are only the numbers Tr S_i and Tr S_i S_{i+1}. There is no Bott-type integer.
- **Twisted.** H^2(W_n; Q with the sign character) = Q, and it is visible. Let U_1,...,U_n be reflections in U(N) with U_1 U_2 ... U_n = e^{i theta}. By Radjavi's theorem (a unitary matrix of determinant +-1 is a product of four symmetries) they exist for theta in (pi/N)Z. Put A_1 = 1, A_{i+1} = A_i U_i and S_i = [[0,A_i^*],[A_i,0]]. Then all neighbours commute except S_n, S_1, whose commutator has norm 2|sin theta|, and J = 1 + (-1) anticommutes with every S_i. This is the reflection-group version of Voiculescu's pairs: the winding number is +1 on one half and -1 on the other. The case N = 2, U = (s_x, s_y, s_z, 1, 1) gives five reflections in M_4 with S_5, S_1 anticommuting and all other neighbours commuting (verified).
- **Where the proof meets this.** Here z is a multiple of J and L J = 0, so the linearised closing condition has no solution. The tuple has no double gap, so the Newton step does not claim anything. After attaching a small block, J is no longer almost anti-central, and L^-1 (J + 0) is bounded (norm ratio 3.6 in the example d = 2, m = 2). This is consistent with topology: the total winding number is 0, so the two halves can be coupled.
- **Parity.** For the N = 2 example I checked that a possible mod 2 invariant (the parity of the sum of the multiplicities of -1 in the U_i) is no obstruction: there is a diagonal exact representation in dimension 4 with Tr S_i = 0 and an odd sum.
- **Treatment in the text.** Correct but implicit. The theorem makes no claim about operator-norm stability, and nothing in the proof would give one in large dimension.

## (e) Order of quantifiers

Correct. e fixes E and K. The contradicting sequence fixes the ultraproduct, then p, Q, f, then t, then the constant k of (H) and k_0 = c k ((tr f)/2)^3. All of these are fixed before i varies, and f, t come from the limit object, not from the single matrices. Then def_2(S^(i)) -> 0 is compared with D_0(n, k_0, e/8). In the gap lemma K_* is fixed first, then h_0, then D_0 = h_0^40. The price is that the D of the theorem is not explicit, because main steps 2 and 3 are compactness arguments.

## (f) Literature up to 15 December 2026

- P. Spaas, https://arxiv.org/abs/2603.02058 (March 2026), Remark 12, says that Hilbert-Schmidt stability of the right-angled Coxeter groups of the pentagon and of K_{3,3} "seems to be open". The theorem of that paper covers chordal graphs only. The quotation in the statement is accurate.
- F. Fournier-Facio and R. Willett, https://arxiv.org/abs/2603.18456 (March 2026), Theorem 1.2, prove the lifting property and property FD for several classes of finitely generated groups, among them virtually free-by-cyclic groups, and conclude very flexible stability in the operator norm, the Hilbert-Schmidt norm and the normalised Schatten norms. The free kernel may have infinite rank, and closed surface groups are included. W_n contains a closed surface group with finite index. So W_n is very flexibly Hilbert-Schmidt stable by that paper (my inference; it does not name these Coxeter groups). The new content of the theorem is the bound (1+e)d on the dimension.
- I found no paper that decides flexible or strict Hilbert-Schmidt stability for W_n, for hyperbolic reflection groups, or for closed surface groups. Lazarovich, Levit and Minsky, https://arxiv.org/abs/1901.07182, treat permutations.
- For F_2 x F_2: Ioana, https://arxiv.org/abs/2108.09589, Theorem B (not flexibly Hilbert-Schmidt stable); Ioana, https://arxiv.org/abs/2611.36797, and Ma, https://arxiv.org/abs/2612.03988 (no local lifting property). None of the abstracts of the last two mentions Coxeter groups.
- Limits: one of the two search services was unavailable, I read parts of the papers and not all of them, and very recent preprints may not be indexed.

## Problems found

1. **Missing credit (should be fixed).** The literature section of the statement does not mention that the very flexible version for W_n follows from Fournier-Facio and Willett. It should say so, and say that the gain is the dimension bound.
2. **Rounding step, D = 0 (trivial).** The proof puts r = D^(1/2) and divides by r. If the tuple is exact after part 1, then r = 0. Say "if D = 0 take S' to be the tuple of part 1", or use r = h^20.
3. **Path lemma, property 5 (wording).** The tuples for q and q' must use the same w_1, w_2. The statement fixes only D_1, D_3. Say that w_1, w_2 are chosen once for each m.
4. **K_{3,3} sentence in the statement (wording).** "Negative even in the very flexible sense" rests on preprints of November and December 2026. Say so there. I did not referee that claim; section (a) does not depend on it.
5. **Remarks worth adding.** D is not explicit. The anticommutator condition is the twisted H^2 obstruction, and the example in (d) shows that it cannot be dropped from the Newton step.
