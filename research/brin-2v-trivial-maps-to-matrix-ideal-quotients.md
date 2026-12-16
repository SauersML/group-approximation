---
rg: 2
id: brin-2v-trivial-maps-to-matrix-ideal-quotients
kind: claim
title: "Every homomorphism from Brin's group 2V to the unitary group of a bounded matrix product modulo a proper star ideal is trivial"
distinct_from:
  brin-thompson-2v-is-not-mf: "That is about the operator norm only: a linear bound for approximate representations, hence no nontrivial map to a norm corona. This allows every proper two-sided star ideal, closed or not; null sequences in operator norm are one example. It states no bound. Both proofs use the cheap copies on the second tape; most of the rest is different."
  brin-2v-tracial-collapse: "That is the claim behind 'not hyperlinear': a linear bound in the normalized Hilbert--Schmidt norm. This covers null sequences in that norm as one of its ideals, but states no bound. The two proofs share the cheap copies on the second tape, the comparison of the two halves and the completion of lists; the rest is different."
  two-tapes-threshold-collapse: "That is an inequality between numbers of singular values, for one tuple of unitary matrices at a time. This is about homomorphisms to quotients. Section 1 of the text cited here derives this statement from an inequality of that kind."
  large-brin-groups-have-only-trivial-matrix-models: "That is for nV with n large, for two kinds of quotient. This is for 2V, for the quotient by any proper star ideal, and its proof stays on two tapes."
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

**How far it was checked: three of three reviews done (16 December 2026).** Three AI agents have refereed exactly this text, separately, and each found it correct. None of them found a gap. The second reader also compared both figures with the text: they agree. The PDF next to the source is byte for byte what the reviewed source gives.
- `research-reviews/two-tapes-illustrated-ideal.md`: line by line. This reader had seen the text and neighbouring files before.
- `research-reviews/two-tapes-illustrated-ideal-second.md`: line by line and blind, with every step derived again and explicit constants.
- `research-reviews/two-tapes-illustrated-ideal-third.md`: blind, by attack. It runs the argument on Thompson's group `V`, on infinite-dimensional representations, on sofic pieces of `2V` and on ideals that are not closed, and names the line that stops each attack.

All three are AI agents of this program, so they may share a blind spot. No human expert has checked the proof. The Lean version is not finished: `GroupApproximation/TwoTapes/` contains lemmas of the proof, but the theorem itself is not proved there.

**Where finite matrix size enters.** At one essential place: a set of covariances is compact, and this picks the side of the square whose predictions win. For the regular representation of `2V` that step fails, as it must, because this representation is faithful.

**What is not claimed.** Nothing is said about invertible matrices that are not unitary, or about Thompson's group `V`, which uses one tape. This is not a priority claim. For `nV` with `n` large,
Sauer and Schesler, with an appendix by Fournier-Facio, prove that the group is not MF, not hyperlinear and not sofic: https://arxiv.org/abs/2610.09524v2, Theorem 1.4.
