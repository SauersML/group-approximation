---
rg: 2
id: wreath-amalgam-over-the-cube-is-not-hyperlinear
kind: claim
title: "An amalgam of two residually finite Kazhdan groups, over a subgroup of index 3 in one of them, is neither hyperlinear nor MF"
distinct_from:
  branching-kazhdan-pairs-are-not-hyperlinear: "That is the criterion; this is an explicit family of amalgams that satisfies it."
  residually-finite-kazhdan-group-containing-its-square: "That provides the input group; this is the amalgam built from it."
---

Let `Γ` be a nonabelian Kazhdan group with an injective homomorphism `j : Γ × Γ → Γ`. Let

```text
K_2 = Γ ≀ Z/2 = (Γ × Γ) ⋊ <σ>,     K_3 = Γ ≀ Z/3 = (Γ × Γ × Γ) ⋊ <c>,
Γ^3 → K_3 the base group,           Γ^3 → Γ × Γ ≤ K_2,  (g_1, g_2, g_3) ↦ (j(g_2, g_3), g_1).
```

Then `G = K_2 *_(Γ^3) K_3` has these properties.

1. `G` is neither hyperlinear, nor sofic, nor MF. Every homomorphism from `G` to the unitary group of a tracial matrix
   ultraproduct or of a norm corona of matrix algebras kills `[Γ,Γ]` in each factor.
2. `K_2` and `K_3` are Kazhdan. The amalgamated subgroup has index 3 in `K_3`. If `Γ` is residually finite, so are `K_2` and `K_3`.
3. `G` acts on a tree without a global fixed point, with two orbits of vertices. So `G` does not have property (T).
4. If `Γ` is finitely presented, so is `G`.

With `Γ` from `residually-finite-kazhdan-group-containing-its-square`, `G` is a finitely generated amalgam of two residually
finite Kazhdan groups. So soficity, hyperlinearity and MF are not preserved by amalgams of residually finite Kazhdan groups
over a common subgroup, even when that subgroup has finite index in one side.

The proof that `G` is not MF is elementary (`branching-kazhdan-pairs-corona-proof`). The proof that it is not hyperlinear uses the theorem on internal commutants of
Kazhdan groups (`kazhdan-commutants-are-internal`, Theorem B of arXiv:2609.37761v2), whose proof was not checked in this lane.

A finitely presented example with both vertex groups residually finite is not claimed.
