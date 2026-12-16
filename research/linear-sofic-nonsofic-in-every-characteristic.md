---
rg: 2
id: linear-sofic-nonsofic-in-every-characteristic
kind: claim
title: There is one sofic group N such that EL_3(Z[N]) is linear sofic over C, EL_3(F_p[N]) is linear sofic over F_p for every prime p, and all of them are Kazhdan groups that are not sofic
distinct_from:
  linear-sofic-nonsofic-group: that is the question over C; this answers it over every field, with groups that have property (T) and a rigid compression defect.
  elementary-groups-over-sofic-group-rings-nonsofic: that is the implication for every sofic group with a perfect compression pair; this is the existence statement.
  weakly-sofic-not-sofic: that separates weak soficity from soficity; this separates linear soficity, which is stronger than weak soficity.
---

**The idea.** Property (T) of `EL_3(R)` costs nothing but finite generation of the ring `R`. So a sofic group `N` that has a compression defect, but no property (T), gives a
Kazhdan group `EL_3(Z[N])` with a compression defect, and this group still has rank models, because `Z[N]` has them.

**Statement.** There are an infinite finitely generated perfect sofic group `N` and a perfect compression pair `(N, C)` (`sofic-group-with-a-perfect-compression-pair`) with the following property. Let `m >= 3`, and let `k_0` be `Z` or a finite field. Then
`G = EL_m(k_0[N])`

- is finitely generated and has property (T);
- is linear sofic over every field of characteristic `char k_0`, hence weakly sofic;
- contains a Kazhdan subgroup `Gamma`, infranormal in `G`, with a nontrivial rigid compression defect: `[g z g^-1, gamma] != 1` for some `g in G`,
  `z in C_G(Gamma)`, `gamma in Gamma`;
- is not sofic.

Given the preprint of Kun--Thom named below, the case `k_0 = Z` answers Question 8.5 of Arzhantseva--Paunescu (arXiv:1212.6780), "Are all linear sofic groups indeed sofic?", in the negative.

**What each part needs.**
- "Not sofic" needs Kun--Thom, arXiv:2608.06222, Theorem B, a preprint of 2026, not refereed as far as we know.
- "Linear sofic" does not need it.
- These groups are not hyperlinear either. This is not part of the statement above, because it needs a second preprint: Alekseev--Liu--Thom, arXiv:2609.37761v2, Corollary D
  (`group-ring-elementary-groups-nonhyperlinear`). That corollary alone would also give "not sofic".

The core of the preprint of Kun and Thom for our purpose, its Theorem 4.1, has since been proved in Lean in this repository (`GroupApproximation/KunThom/CompressorNormalizationCore.lean`).

**Finitely presented examples** in positive characteristic: `fp-linear-sofic-nonsofic-group`.

The rest uses published theorems: Ershov--Jaikin-Zapirain for (T), Elek--Szabo for amalgams over amenable groups, and
Bartholdi--Kaimanovich--Nekrashevych for amenability of bounded automata groups.

**Review (2026-12-15).** Three fresh AI referees, each asked to break the whole argument and not told of each other's results, read it for `m = 3` and `k_0 = Z` or `F_p` and found
no gap. One of them also read the proof of Theorem B of Kun--Thom in the source. A fourth read the version for all `m >= 3` and all finite fields. It found that the proof of linear
soficity did not cover fields `K` that do not contain `F_q`, and a wrong subring in the infranormality step for non-prime `q`; both are repaired. Nothing here is machine-checked, except Theorem 4.1 of Kun and Thom (see above).

A fifth was given only Theorem B of Kun--Thom and the definition of the two groups, without our argument. It checked every hypothesis word for word, with its own proofs, in version 3
of the preprint, and confirmed that the theorem applies.

**Literature (2026-12-15).** We found no earlier answer to Question 8.5, over any field. What was searched, and what could have been missed, is in
`research/artifacts/branching-pairs/question-8-5-literature-2026-12-15.md`. That check was finished after this page was first published.
