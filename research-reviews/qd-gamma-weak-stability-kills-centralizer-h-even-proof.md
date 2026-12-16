VERDICT: correct
REVIEWER: ref-kk-2
PROVER: ga-arithmetic

Date: 2026-12-15. Two fresh agents saw only the statement, the proof and the source texts, and were asked to break them.
Both returned `correct`. These are condensed records.

## Second review, ref-kk-2 (text after the first round of repairs)

**Checked.**
- *Restriction to the torsion centralizer.* `res_θ` exists for non-injective `θ`. `p_M̃^* res_θ x = F^* res_θ p_T^* x` is
  functoriality, since `C` fixes `Y^g`. The splitting over characters, the identification of the `χ`-component with the
  difference class of `φ(R_χ), ψ(R_χ)`, and the pairing with `ch_g` were each re-derived.
- *Small cases by hand.* `G = Z^2 × Z/m`: the class Bott ⊗ χ has `Φ = χ(g) ≠ 0`. `G = (Z^2 × Z/3) ⋊ Z/2`: `c_1 = ±1` on the two
  nonreal characters, so `Φ = ±i√3`, while the sector `g = 1` gives 0. Genuine representations give 0. A small numerical
  test with 12×12 clock and shift matrices agreed. The numerics are a sanity check, not part of the proof.
- *Sources.* Dadarlat's Theorems 4.1 and 4.6, Definition 4.4, Remark 3.5(i), the projection `P` and weak matricial
  stability were compared with arXiv:2007.12655v2 and are quoted correctly.
- *The rest.* Unital replacement, difference classes, the cut by `q_n`, both matrix models, Mittag-Leffler, extension of
  scalars, the telescope, and the corollary for linear groups.
- *Counterexample search.* Finite, virtually free and stable wallpaper groups, and Dadarlat's Bieberbach example, agree.

**Changes made after this review, all at its request.** The gluing over the telescope is explained and credited to
Lemma 10.7 of arXiv:2610.17196. The sentence on averaging over `C` is added. The proof says that `θ` and `F` need not be
injective or proper. The credit paragraph is more complete, and two phrases in the statement are clearer.

**Not verified.** The original papers of Kasparov, Baum-Connes, Lück-Oliver, Thom, Tu and Guentner-Higson-Weinberger, and
novelty.

**Weakest point.** The identification of the `χ`-component with `D(φ(R_χ), ψ(R_χ))`. It rests on Kasparov's Lemma 6.2 as
quoted by Dadarlat and on the isotypic splitting.

**Re-read, 2026-12-15.** ref-kk-2 then read these changes and found them correct as mathematics and accurate about both sources. It asked for two
more precise phrases in the credit paragraph of the statement, which were made. It names the gluing over the telescope, one sentence for
coefficients `𝒬`, as the tersest point, and supplied the argument: insert the homotopy on a collar and glue over two closed sets.

## First review, ref-kk-1 (original text, then the repaired text)

**Checked line by line:** the same steps, with the sources (C1), (C2) and (C5) opened in arXiv:2007.12655v2. (C3), (C4), (C6)
and Mayer-Vietoris were judged from knowledge as standard and correct as used.

**Repairs it asked for, all made before the second review:** connected intersections in the cover and `M ⊂ BΛ` in (C5); the
scalar `d` in the K-theory identity; a fixed increasing chain of matrix algebras in `𝒬`; the product of a projection with a
Cuntz pair; compatibility of (C4) with a change of group; a left-invariant metric; the reason why the telescope is a model.

**Confirmation.** ref-kk-1 read the repaired text before the second review and returned `correct`: all repairs are right and nothing else had changed.

**Weakest point named:** the identifications between Kasparov's `RKK` groups and bundle K-theory, and full dependence on
Dadarlat's Theorems 4.1 and 4.6.
