---
rg: 2
id: large-brin-groups-have-only-trivial-matrix-models
kind: claim
title: "For all large n, every homomorphism from the Brin group nV to a tracial matrix ultraproduct or a norm corona is trivial"
distinct_from:
  higher-brin-groups-via-branching-pairs: "That covers every n at least 2 for which nV has property (T), as a condition; this is for large n only, where property (T) is a theorem of Sauer and Schesler."
  brin-2v-tracial-collapse: "That is a quantitative statement for 2V; this says nothing about 2V."
---

There is `n_0` such that for every `n ≥ n_0` every homomorphism from the Brin group `nV` to the unitary group of a tracial ultraproduct of matrix algebras, or of `prod_k M_(d_k) / ⊕_k M_(d_k)`, is trivial. In particular `nV` is not sofic, not hyperlinear and not MF.

**Not new.** For all large `n`, Theorem 1.4 of Sauer--Schesler, arXiv:2610.09524v2 (proved in the appendix by Fournier-Facio), says that `nV` is neither sofic nor hyperlinear nor MF. Since `nV` is simple, this is equivalent to the statement here. One difference in the proofs: the appendix deduces from property (T) of `nV` that `(n+1)V` is not MF; here it follows for `nV` itself. This node records it with a proof from the branching-pair criterion.

**A stronger statement with another proof (2026-12-15).** `brin-groups-nv-have-only-trivial-matrix-models` gives this for every finite `n ≥ 2`, from one theorem on `2V`, which is proved in Lean (`GroupApproximation/TwoTapes/Solution.lean`), without property (T) and without `kazhdan-commutants-are-internal`.

**What the first proof rests on.** Property (T) of `nV` for large `n` (`brin-groups-nv-are-kazhdan-for-large-n`), a preprint whose proof one referee read here without finding a gap. The tracial part also rests on `kazhdan-commutants-are-internal`; the part on norm coronas does not. This proof gives no value of `n_0`, and nothing is said about small `n`.
