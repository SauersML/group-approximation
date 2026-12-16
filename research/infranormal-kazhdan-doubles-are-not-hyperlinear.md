---
rg: 2
id: infranormal-kazhdan-doubles-are-not-hyperlinear
kind: claim
title: The amalgamated double of an infranormal, non-normal Kazhdan pair is not hyperlinear (Alekseev--Liu--Thom)
distinct_from:
  kt-pair-group-double-is-nonsofic: that excludes permutation models of the same doubles; this excludes normalized Hilbert--Schmidt models.
  kt-q2-double-is-not-hyperlinear: that is the special case of the explicit pairs over F_2; this is the general theorem, from a preprint.
  kazhdan-commutants-are-internal: that is the operator-algebraic input; this is its group-theoretic consequence.
---

**Rests on** `kazhdan-commutants-are-internal`, through its routes. No proof without that theorem is recorded here (count of 16 December 2026, last section of that page).

Let `H < G` be countable groups with property (T). Suppose that `H` is not normal in `G` and is infranormal: the semigroup
`P_H = {t in G : t H t^(-1) <= H}` generates `G` as a group. Then the amalgamated double `G *_H G` is not hyperlinear.

Hyperlinear means: embeds in the unitary group of a tracial ultraproduct of matrix algebras `M_(d_n)(C)`.

**Source.** Vadim Alekseev, Jihao Liu, Andreas Thom, *Spectral gap, internality of relative commutants, and non-hyperlinear groups*,
arXiv:2609.37761v2 (26 October 2026), https://arxiv.org/abs/2609.37761, **Corollary C**. Preprint, not refereed, not formalised as far as I know. It
combines Theorem B there (relative commutants of tuples with spectral gap are internal) with Theorem 1.3 of Andreas Thom,
*A conditional construction of a nonhyperlinear group and the centralizer problem*, arXiv:2609.27795 (14 September 2026).

The first proof of the analytic input is Jihao Liu, *Nonhyperlinear groups exist*, manuscript of 20 September 2026. This graph has its own written
derivation from that manuscript (`kazhdan-commutants-are-internal`). The paper says (page 3) that the proof in Liu's manuscript, on which it is based, was obtained with Danus, an automated mathematical
reasoning system, and that the automated reviews are not external human verification.

**Explicit pair** (Section 6 there; Kun--Thom, arXiv:2608.06222, Theorem E): `H = EL_3(F_2[x_1,x_2,x_3])` and
`G = EL_3(F_2[x_1^(+-1),x_2^(+-1),x_3^(+-1)]) rtimes SL_3(Z)`.
