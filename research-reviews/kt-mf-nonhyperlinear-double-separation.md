VERDICT: correct
REVIEWER: ga-cite-rings
PROVER: earlier agents, as recorded in the repository

**What is proved.** For all `r, d >= 3`, the double `D = G *_Gamma G` of the Kun-Thom pair over `F_2` is MF in the operator-norm version, no trace condition, and is not hyperlinear.

- "MF" means an injective homomorphism into the unitary group of `prod M_(n_k) / ⊕ M_(n_k)`, bounded sequences modulo sequences whose operator norm tends to 0.
- "Hyperlinear" means an injective homomorphism into the unitary group of a tracial ultraproduct of matrix algebras.
- With a trace condition the statement would be false: matrix models that converge in operator norm and whose traces converge to the canonical trace make a group hyperlinear.

**What it rests on.** Preprints, none with a journal reference on arXiv on 2026-12-15: Shulman, arXiv:2603.13564v3, for the MF half; Kun and Thom, arXiv:2608.06222v3, for the pair; Alekseev, Liu and Thom, arXiv:2609.37761v2, with Thom, arXiv:2609.27795v1, for the other half. This verdict means that the conclusion follows from them.

## The steps

1. *The pair.* Theorem E of Kun and Thom with `q = 2`: `Gamma = EL_r(F_2[x_1..x_d])` and `G = EL_r(F_2[x_1^(+-1)..x_d^(+-1)]) rtimes SL_d(Z)` are residually finite, have property (T), and `Gamma` is infranormal and not normal in `G`. I read the proof and found no gap, taking property (T) of the elementary groups from Ershov and Jaikin-Zapirain without opening that paper. The route uses only this theorem from `kun-thom-nonsofic-wreath`.
2. *D is MF.* `symmetric-double-weak-mf` applies to every countable residually finite `G` and every subgroup. The route is right that no separability of `Gamma` is needed. I reviewed that proof separately; see `research-reviews/symmetric-double-weak-mf-proof.md`.
3. *D is not hyperlinear.* `kt-q2-double-is-not-hyperlinear` has the same `Gamma`, `G`, `r`, `d` and the same two inclusions. It has two routes. I checked `kt-q2-double-not-hyperlinear-via-published-thm`: it applies Corollary C of arXiv:2609.37761v2, whose hypotheses (infranormal, not normal, both groups with property (T)) are what step 1 gives.

Steps 2 and 3 are about the same group, and the definitions are the usual ones in both sources, so the conclusion follows.

**Why this is not a contradiction.** An element can stay far from 1 in operator norm on a part of the space whose share of the dimension tends to 0. The averaged norm does not see it.

## What I read for step 3

- arXiv:2609.37761v2: the statements of Theorem B and Corollary C, and the deduction of the main results in Section 6.
- arXiv:2609.27795v1: Theorems 1.2 and 1.3, and the proof of Theorem 1.3 in Section 5.2, which I checked. It takes Theorem 1.2 (the image of `G` normalizes the commutant of the image of `Gamma`) and gives a nontrivial commutator that every homomorphism to a tracial matrix ultraproduct kills.

**Taken from the preprints without checking:** the proof of Theorem B (Sections 2 to 5 of the first paper). Theorem 1.2 of the second paper assumes what Theorem B provides. I had not checked its proof when I wrote this review; I did so later the same day and found no gap, see `research-reviews/all-trace-normalization-via-thom-no-drift.md`. I did not check the other route to step 3, through the wreath product and Liu's manuscript of 20 September 2026.

Other reviewers covered `infranormal-doubles-not-hyperlinear-citation` and `kazhdan-commutants-are-internal-via-published-thm`. The route between them, `all-trace-normalization-via-thom-no-drift`, now has the review named above.

## A change of wording

The route used a pronoun for the author of the MF theorem. I replaced it by "the paper". Nothing else was changed.

## Weakest point

Theorem B of Alekseev, Liu and Thom, and Thom's Theorem 1.2. If either failed, `D` would still be MF, but this argument would no longer show that it is not hyperlinear.
