---
rg: 2
id: higher-brin-groups-via-branching-pairs
kind: claim
title: "If the Brin groups nV, n at least 2, have property (T), every homomorphism from them to a tracial matrix ultraproduct or a norm corona is trivial"
distinct_from:
  brin-2v-tracial-collapse: "That is the quantitative linear statement for 2V by a direct argument; this is the qualitative statement for all n >= 2, from property (T) and internality."
  brin-higher-tapes-three-exclusions: "That excludes the three approximation properties; this says that every homomorphism, injective or not, is trivial."
---

**Conditional on property (T) of `nV`.** Let `n ≥ 2` be finite and let `nV` be Brin's group of dyadic piecewise affine homeomorphisms of the `n`-fold product of Cantor sets. If `nV` has property (T), then every
homomorphism from `nV` to the unitary group of a tracial ultraproduct of matrix algebras, or of
`prod_k M_(d_k) / ⊕_k M_(d_k)`, is trivial.

**The conclusion without the condition (2026-12-15).** `brin-groups-nv-have-only-trivial-matrix-models` proves the conclusion for every finite `n ≥ 2` with no hypothesis on property (T), from one theorem on `2V`, which is proved in Lean (`GroupApproximation/TwoTapes/Solution.lean`). The next paragraph is about the route through branching pairs.

**Prerequisite of that route.** It depends on property (T) of `nV` (`brin-all-finite-tapes-kazhdan`), for small `n` a result of this repository; see that page for how far it was checked. For all sufficiently large `n` property (T) is a theorem of Sauer and Schesler, arXiv:2610.09524, and an appendix by Fournier-Facio there already deduces that such `nV` are neither hyperlinear nor MF.
