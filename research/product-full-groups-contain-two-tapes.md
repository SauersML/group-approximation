---
rg: 2
id: product-full-groups-contain-two-tapes
kind: claim
title: "The alternating full group of a product of two ample groupoids, each with a properly infinite clopen set, contains Brin's group 2V, so in the minimal effective case it has no nontrivial homomorphism to the unitary group of any quotient of a product of matrix algebras"
distinct_from:
  amenable-purely-infinite-groupoid-full-group-hosts-kazhdan: "That finds a Kazhdan subgroup in the full group of one product. This finds 2V in every product of two paradoxical factors."
---

**Setting.** Groupoids are étale and Hausdorff with a Cantor set as unit space. `[[G]]` is the topological full group and `A(G)` Nekrashevych's alternating full group (`nekrashevych-symmetric-and-alternating-full-groups`). A nonempty clopen set `W` of units is *properly infinite* if there are compact open bisections `f_0, f_1` with source `W` and disjoint ranges inside `W`.

**Statement.** Let `G_1` and `G_2` both have a properly infinite clopen set, and let `G_3` be any groupoid as in the setting, or a point. Let `G = G_1 x G_2 x G_3`.
1. `A(G)` contains a copy of 2V.
2. If `G_1, G_2, G_3` are minimal and effective, then every homomorphism from `A(G)` to the unitary group of `A/J` is trivial, for every product `A` of matrix algebras (bounded families) and every proper *-ideal `J`, closed or not. In particular `A(G)` and `[[G]]` are not hyperlinear, not sofic and not MF.

No finite generation is assumed.

**One factor gives V.** If only `G_1` has a properly infinite clopen set, the same construction gives a copy of Thompson's group V in `A(G)`.

**Examples.** For 1 and 2: Matui's groupoids of products of at least two irreducible one-sided shifts of finite type that are not single cycles, and Brin's `nV` for `n >= 2`. For 1, and for 2 if the second factor is minimal and effective: products of the groupoid of V with any groupoid that has a properly infinite clopen set.

**What was known.** For groups that contain `nV` for a large `n`, the three exclusions in 2 follow from Fournier-Facio, Sauer and Schesler, arXiv:2610.09524. A product of two factors contains 2V but need not contain a larger `nV`: `nV` embeds in `mV` only for `n <= m` (Matte Bon, arXiv:1801.10133, Corollary 1.11).
