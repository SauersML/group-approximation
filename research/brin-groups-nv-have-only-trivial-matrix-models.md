---
rg: 2
id: brin-groups-nv-have-only-trivial-matrix-models
kind: claim
title: "For every finite n at least 2, every homomorphism from the Brin group nV to a tracial matrix ultraproduct or a norm corona is trivial"
distinct_from:
  large-brin-groups-have-only-trivial-matrix-models: "that is the statement for large n, from property (T); this is for every n at least 2, from 2V"
  brin-higher-tapes-three-exclusions: "that says that nV has none of three approximation properties; this says that every homomorphism is trivial, injective or not"
  higher-brin-groups-via-branching-pairs: "that is conditional on property (T) of nV; this has no condition"
---

**ESTABLISHED, given results of this repository on `2V`,** by `brin-groups-nv-have-only-trivial-matrix-models-proof` or by `brin-nv-only-trivial-matrix-models-via-ideals`.

Let `n >= 2` be finite. Every homomorphism from `nV` to the unitary group of a tracial ultraproduct of matrix algebras, or of `prod_k M_(d_k) / (+)_k M_(d_k)`, is trivial. So `nV` is not hyperlinear, not sofic and not MF.

**What it rests on.** One theorem on `2V`, `brin-2v-trivial-maps-to-matrix-ideal-quotients`, covers both kinds of quotient. It is proved in Lean (`GroupApproximation/TwoTapes/Solution.lean`) without assumptions. The step from `2V` to `nV` is not in Lean. The other route uses `brin-2v-is-fp-simple-with-trivial-tracial-models`, which also follows from `brin-2v-tracial-collapse` (one review by an AI agent), and `brin-thompson-2v-is-not-mf` (we found no review file for its first route). No property (T) and no internality theorem is used.

**Earlier work.** For all large `n`, that `nV` is neither sofic nor hyperlinear nor MF is Theorem 1.4 of Sauer--Schesler, arXiv:2610.09524v2, proved in the appendix by Fournier-Facio, from property (T).
