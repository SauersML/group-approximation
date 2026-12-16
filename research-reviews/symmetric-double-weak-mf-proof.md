VERDICT: correct
REVIEWER: ga-cite-rings
PROVER: earlier agents, as recorded in the repository

I read the route, its target `symmetric-double-weak-mf`, and the two files with the full argument: `notes/WEAK_MF_NONSOFIC_DOUBLE.md` (sections 1 and 2, and the finite-lamp part of section 3) and `research/artifacts/mf-nonhyperlinear-double-separation-2026-09-20.md` (section 2). I had not worked on any of them. I re-derived every step by hand and opened the sources named below on 2026-12-15. No computer check was made, and none of this is in Lean.

## Which definition of MF is proved

A countable group is MF here if it has an injective homomorphism into the unitary group of `prod M_(n_k) / ⊕ M_(n_k)`: bounded sequences of matrices, modulo sequences whose **operator norm** tends to 0. **There is no condition on traces.** Nothing is claimed about the full or the reduced C*-algebra of the group.

- This is Definition 2.7 of Carrión, Dadarlat and Eckhardt (arXiv:1210.4050) and Definition 3 of Shulman (arXiv:2603.13564v3). Both were read. It is also `IsOperatorMF` in `GroupApproximation/Sofic/OperatorMF.lean`.
- Shulman's footnote 2 says that a different, stronger property has also been called MF. The theorem does not give a stronger property.
- If the matrix models must also have traces converging to the canonical trace, then MF implies hyperlinear at once. So "MF does not imply hyperlinear" is true for the definition above and false for that one.

## The cited theorem

Shulman, arXiv:2603.13564v3 (31 August 2026), Theorem 10: "Let A be a separable MF C*-algebra and let C be any C*-subalgebra of A. Then A *_C A is MF." The amalgam is the full one, and `C` sits in both copies by the same inclusion. There is no other hypothesis: nothing on amenability, on traces, or on conditional expectations. The quotation in the route is accurate.

Because so much rests on this preprint, I also checked its proof.

- *Theorem 10.* With `pi = pi_1 * pi_2` faithful, `rho_1 = pi_1 ⊕ pi_2` and `rho_2 = pi_2 ⊕ pi_1` agree on `C` and are conjugate by the flip `u`, so `u` commutes with `rho_2(C)`. Lemma 9 lifts `u ⊕ (-u*)` to unitaries that almost commute with the lifts of finitely many elements of `C`. Conjugation by them gives lifts of the two vertex representations that agree asymptotically on `C`, and Lemma 7 glues them. The representation obtained is `pi ⊕ (pi after the swap)`, taken twice, so it is faithful. I found no gap.
- *Remark 6* (the lifts can be contractive) is only sketched there. It is true: cutting down by functional calculus keeps the exact lift, because the image already has norm at most `||a||`.
- *Theorem 4* (the lifting criterion for MF) is cited there as Theorem 14 of arXiv:2508.00125. In v6 of that paper it is Theorem 15. I read its proof. It uses that a separable MF algebra is an inductive limit of residually finite-dimensional algebras with surjective maps, which I checked, and Hadwin's lifting theorem for such algebras, which I did not open.

## The steps

1. *The model of G.* `G` is countable and residually finite, so there are decreasing normal subgroups `N_n` of finite index with trivial intersection. For `x != 1` in a finite group, `||lambda(x) - 1|| >= sqrt(3)`, with equality at order 3. So `rho` is injective. `A = C*(rho(G))` is separable, and it is MF as a subalgebra of the corona.
2. *The trace.* The limit of normalized traces along an ultrafilter is well defined on the corona, and `tau(rho(g)) = 0` for `g != 1`. So the GNS representation of `tau` sends `rho(g)` to `lambda_G(g)`. This gives a homomorphism `A -> C*_r(G)`. It need not be injective, and the proof does not need that.
3. *The amalgam.* `C = C*(rho(Gamma))` contains the unit of `A`, so the unital and non-unital full amalgams coincide. The two maps `G -> U(B)`, `B = A *_C A`, agree on `Gamma`, so `iota` is defined on `G *_Gamma G`. `Gamma` is arbitrary: no separability in the profinite topology is used.
4. *Injectivity.* The regular representation of `D = G *_Gamma G`, restricted to either vertex group, is a multiple of `lambda_G`. So both copies of `A` map to `C*_r(D)`, and these maps agree on `C`, since they agree on `rho(Gamma)`. The universal property gives `Pi : B -> C*_r(D)` with `Pi(iota(g)) = lambda_D(g)`. Since `lambda_D` is injective on `D`, so is `iota`. The version with the von Neumann amalgam `L(G) *_(L(Gamma)) L(G)` is also right.
5. *From B to the corona.* `B` is separable and MF, so it embeds in a corona `Q`. If the embedding is not unital, send `u` to `u + (1 - 1_B)`. This is still an injective homomorphism on unitaries. The texts do not mention this standard point.
6. *Finite lamps.* `N = ker(H_K -> K)` contains every conjugate of `G` and meets the conjugates of `Gamma x K` in conjugates of `Gamma`. The quotient of the tree by `N` is a star with one centre with group `Gamma` and `|K|` outer vertices with group `G`. `K` centralizes `Gamma`, so all inclusions of `Gamma` are the same, and `N` is the amalgam of `|K|` copies of `G`. It is MF by the same argument with Shulman's Lemma 17 in place of Theorem 10. Induction from a subgroup of finite index is injective and lands in `U(M_r(B'))`, where `B'` is the MF algebra for `N`, and `M_r(B')` is MF.

**The step that could have gone wrong.** For an arbitrary injective homomorphism of `G` to the unitary group of an MF algebra, the double can fold: the note's example of an irrational rotation character of `Z` is right. The trace in step 2 is what prevents this, and it is available because `G` is residually finite. So the proof does not show that doubles of arbitrary MF groups are MF, and the route does not say so.

**Consistency with the non-MF theorems of this repository.** A configuration of commuting Kazhdan subgroups as in `branching-kazhdan-pairs-are-not-mf`, with a non-abelian group, cannot occur in `D`. Kazhdan subgroups of `D` lie in conjugates of the vertex groups, the fold map `D -> G` is injective on those, and it would carry the configuration to `G`, which is MF. The wreath product in `kun-thom-wreath-weak-mf`, which is not MF, is a quotient of `G *_Gamma (Gamma x Z/2)`. MF does not pass to quotients, so there is no conflict.

## The two conclusions

Both use one group, `D = G *_Gamma G` for the pair in Theorem E of Kun and Thom, with the same inclusion of `Gamma` on both sides. `G` is countable. I checked the paper's short proof that it is residually finite (reduce exponents and matrices modulo `m`). So the theorem applies to `D`.

- *MF does not imply sofic* (`weak-mf-does-not-imply-sofic`). Theorem A of arXiv:2608.06222v3 says that `G *_Gamma G` is not sofic if `Gamma` is infranormal, not normal, and both groups have property (T). Theorem E gives exactly this. The conclusion follows.
- *MF does not imply hyperlinear* (`kt-doubles-are-mf-but-not-hyperlinear`, for `q = 2`). Corollary C of arXiv:2609.37761v2 has the same hypotheses and says that the double is not hyperlinear. The conclusion follows.

Both nodes state the operator-norm definition. I read the statements of these two preprints and the short deductions from their main theorems, not the proofs of the main theorems. The negative halves are therefore not covered by this verdict.

## Small inaccuracies, none of which affects the result

I found these in the text I reviewed. Afterwards I corrected the wording of all four in the route and the target. No step of the proof was changed.

- The title said "Fell-absorb the regular representation". The proof uses the GNS representation of a trace and restriction of the regular representation. There is no Fell absorption.
- The route said "norm matrix ultraproduct" where the object is the corona.
- The route called Theorem 10 its only outside input, but Step 4 also uses Lemma 17 of the same paper. Lemma 17 rests on a theorem of Enders and Shulman (arXiv:2403.12224) that I did not open. It can be avoided: `(A *_C A) *_C (A *_C A)` is the amalgam of four copies, and so on, so Theorem 10 alone gives `2^m` copies, and fewer copies embed.
- The target said that `kun-thom-wreath-weak-mf` "remains open". That node records a negative answer since 2026-08-23.

## Weakest point

Shulman's Theorem 10 was read in an arXiv preprint; I did not look for a journal version. I checked its proof, except for Hadwin's theorem, which it uses indirectly. Everything added in this repository is short and elementary.
