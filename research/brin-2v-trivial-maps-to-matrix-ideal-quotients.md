---
rg: 2
id: brin-2v-trivial-maps-to-matrix-ideal-quotients
kind: claim
title: "Every homomorphism from Brin's group 2V to the unitary group of a bounded matrix product modulo a proper star ideal is trivial"
distinct_from:
  brin-thompson-2v-is-not-mf: "That is about the operator norm only: a linear bound for approximate representations, hence no nontrivial map to a norm corona. This allows every proper two-sided star ideal, closed or not; null sequences in operator norm are one example. It states no bound. Both proofs use the cheap copies on the second tape; most of the rest is different."
  brin-2v-tracial-collapse: "That is the claim behind 'not hyperlinear': a linear bound in the normalized Hilbert--Schmidt norm. This covers null sequences in that norm as one of its ideals, but states no bound. The two proofs share the cheap copies on the second tape, the comparison of the two halves and the completion of lists; the rest is different."
  two-tapes-threshold-collapse: "That is an inequality between numbers of singular values, for one tuple of unitary matrices at a time. This is about homomorphisms to quotients. Section 1 of the text cited here derives this statement from an inequality of that kind."
  large-brin-groups-have-only-trivial-matrix-models: "That is for nV with n large, for two kinds of quotient, and uses property (T). This is for 2V and does not use property (T)."
artifacts:
  - research/artifacts/two-tapes-illustrated/ideal.tex
---

**Setting.** Let `A` be any product of complex matrix algebras of finite sizes, restricted to families bounded in operator norm. Let `J` be a proper two-sided `*`-ideal of `A`.
`J` need not be closed, and neither a norm on the errors nor a limit along the index set is chosen. `U(A/J)` is the group of unitary elements of the quotient `A/J`.

**Theorem.** Every homomorphism from Brin's group `2V` to `U(A/J)` is trivial.

This is Theorem 1 of `research/artifacts/two-tapes-illustrated/ideal.tex`.

**Special cases.**
- `J` = sequences that tend to zero in operator norm: `2V` is not MF, where MF means that the group embeds in the unitary group of a norm corona of matrices, with no condition on traces.
- `J` = sequences that tend to zero in normalized Hilbert--Schmidt norm: `2V` is not hyperlinear, and so not sofic.

**How far it was checked: one of three reviews done.** A result of this weight needs three independent reviews here; two more are under way (15 December 2026). One AI agent has refereed exactly this text and found it correct, except for the figures, which it did not check: `research-reviews/two-tapes-illustrated-ideal.md`.
No human expert has checked it. The Lean version is not finished: `GroupApproximation/TwoTapes/` contains lemmas of the proof, but the theorem itself is not proved there (15 December 2026).

**What is not claimed.** Nothing is said about invertible matrices that are not unitary, or about Thompson's group `V`, which uses one tape. This is not a priority claim. For `nV` with `n` large,
Sauer and Schesler, with an appendix by Fournier-Facio, prove that the group is not MF, not hyperlinear and not sofic: https://arxiv.org/abs/2610.09524v2, Theorem 1.4.
