VERDICT: correct
REVIEWER: ref-15
PROVER: ga-inclusions

Reviewed as a new proof, in the state with SHA-256 beginning `14a5dd3762966807`; target page `518f0d8383872e94`. I had
asked for this repair and had suggested the same method (a state that is 0 off the identity), so this is a check of the
written argument and not an independent choice of method. The proof is complete relative to one external input,
Theorem 10 of Shulman, arXiv:2603.13564, which is a preprint. No correction is required.

# Step by step

**The input.** Theorem 10 is quoted correctly: `A` separable MF, `C` any C*-subalgebra, the same inclusion in both copies.
I read its proof in the text of version 3. The two representations `rho_1`, `rho_2` of `A` are exchanged by a self-adjoint
unitary `u` that commutes with `rho_2(C)`. `u ⊕ (-u*)` lifts to a unitary that almost commutes with the lift of `C`, and
conjugation gives two asymptotic homomorphisms that agree on `C` in the limit. The estimate in Lemma 9 is right in version 3
(`eps^2/16`, and `(5/4)(eps/4) < eps/2`); the constant `eps^2/4` of version 2 was too large. Version 3 also states its
Theorem 4 with asymptotic lifts, which is what the proof uses. I did not check Theorem 4 and Remark 6, which come from
other preprints of the same author.

**What is said about the versions.** Version 2 says in the introduction: "if G is an MF group, then any its double,
G *_H G, is MF", without details. Version 3 is dated 31 August 2026 and says that if `C*(G)` is MF, then `C*(G *_H G)` is MF.
I searched the text of version 3 for other statements on doubles and on MF groups and found none that covers all MF groups.
The description on the page is right.

**The warning example.** `s(G) = {1, -1}` and `s(H) = {1}` both generate the complex numbers. The amalgam of the complex
numbers with themselves over themselves is again the complex numbers. Its unitary group is abelian, and `G * G` is the infinite
dihedral group. Right.

**Step 1.**
- *The constant.* For `|z| = 1` one has `|1 + z|^2 + |1 - z|^2 = 4`. So `|1 + z|/2 = sqrt(1 - |1 - z|^2/4) < sqrt(1 - a_g^2/4)`.
  Since `a_g < |z - 1| <= 2`, the number `c_g` lies strictly between 0 and 1.
- *The vector.* `e_0` and `e` are orthogonal eigenvectors of `(1 ⊕ r_n)(g)` for the eigenvalues 1 and `z`, so the
  coefficient at `v` is `(1 + z)/2`.
- *Order of the choices.* `a_g` depends on `r` and `g`; then `F` and `eps` are given; then `k`; then the number of tensor factors,
  `k` times the number of `g != 1` in `F`, is fixed; only then the indices `n_g`. The error of the tensor product is at most the
  sum of the errors of the factors, so it can be made smaller than `eps`. The vector for `g` depends on `n_g`, which does no harm,
  because the bound `c_g` does not. There are infinitely many good `n` for the eigenvalue, and all large `n` are good for the
  multiplicativity.
- *The product vector.* At `h != 1` in `F` the coefficient is the product over `g` of the `k`-th powers. The factor `g = h` is
  at most `c_h^k < eps`, the others are at most 1.
- *The limit.* The maps are defined on all of `G`, are multiplicative in the limit on every finite set, and send 1 to 1. So
  `s` is a homomorphism. A limit of the vector states along a free ultrafilter vanishes on the ideal of null sequences, so
  it is a state on the corona. `p(s(g)) = 0` for `g != 1` and `p(1) = 1`, so `s` is injective.

**Step 2.**
- *GNS.* The vectors `s(g) xi` are orthonormal, because `p(s(h^-1 g)) = 0` for `g != h`. They span a dense subspace, because
  the span of `s(G)` is dense in `A`. So the representation is the regular one. The image of `A` is the closed span of
  `lambda(G)`, which is `C*_r(G)`, and the image of `C` is the closed span of `lambda(H)`, a copy of `C*_r(H)`.
- *The map `A *_C A -> C*_r(D)`.* The restriction of `lambda_D` to each copy of `G` is a multiple of `lambda_G`, so `C*_r(D)`
  contains two copies of `C*_r(G)`. The two maps from `A` agree on `s(H)`, hence on `C`, by linearity and continuity. The
  universal property applies.
- *The group.* The two maps `G -> U(A *_C A)` agree on `H`, so `D -> U(A *_C A)` exists. The unit of `A` lies in `C`, so it is
  the unit of the amalgam. The composition with the map above is `lambda_D` on both copies of `G`, hence on `D`, and it is
  injective.
- *MF.* `A *_C A` is separable and MF. If the embedding in a corona sends the unit to a projection `e`, use `x -> x + (1 - e)`
  on unitaries. So `D` is MF. Nothing is assumed about `H`; the cases `H = 1` and `H = G` are included.

**Step 3.** The vertex groups embed in an amalgam, and subgroups of MF groups are MF.

**Consistency.** The argument agrees with Section 8 of `graph-products-of-mf-groups-are-mf-proof`, and for residually finite groups with the
audit `mf-nonhyperlinear-double-separation-2026-09-20.md`. It uses the state only on `A`. It does not claim that the state is
a limit of normalized traces, so there is no conflict with the doubles that are MF and not hyperlinear.

**The target page.** The two changed phrases in `distinct_from` are right. The statement is unchanged.

# Optional

- Step 1: "an ultrafilter limit" -> "a limit along a free ultrafilter".
- Step 1: after "a homomorphism `s` from `G` to the unitary group of a corona" add "(repeat the maps, as direct sums, so that the
  sizes increase strictly)". This matters only for the literal form `prod M_n / (+) M_n`.
- A sentence of credit inside the graph: "The same argument is sketched in Section 8 of `graph-products-of-mf-groups-are-mf-proof`."
- Outside the drafts: Section 3 of `embed-asymmetric-amalgam-in-a-symmetric-mf-double` on main still says "This step uses
  Shulman's **group-level** symmetric-double corollary." The mathematics is right, but the name of the source is out of date.

# Not checked

Shulman's Theorem 4 and Remark 6; the papers that cite the preprint.
