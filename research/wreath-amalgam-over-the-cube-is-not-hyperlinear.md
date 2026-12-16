---
rg: 2
id: wreath-amalgam-over-the-cube-is-not-hyperlinear
kind: claim
title: "An amalgam of two residually finite Kazhdan groups, over a subgroup of index 3 in one of them, is neither hyperlinear nor MF"
distinct_from:
  kt-doubles-are-mf-but-not-hyperlinear: "Those are doubles of a residually finite Kazhdan group over an infranormal subgroup; they are MF. In this amalgam the subgroup has finite index in one side, and the group is not MF."
  lef-normal-amalgams-need-not-be-mf: "That is a sofic amalgam of locally residually finite groups that are not finitely generated; here the factors are finitely generated, residually finite and Kazhdan, and the amalgam is not hyperlinear."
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
finite Kazhdan groups. That amalgams of residually finite Kazhdan groups need not be sofic or hyperlinear is known: the doubles
of Kun--Thom, arXiv:2608.06222, and Alekseev--Liu--Thom, arXiv:2609.37761v2, Corollary C. What this example adds is that it also happens when the common subgroup has finite index in one side, and with failure of MF.

The proof that `G` is not MF is elementary (`branching-kazhdan-pairs-corona-proof`). The proof that it is not hyperlinear needs only `branching-kazhdan-pairs-are-not-hyperlinear`. That claim has two routes without the theorem on internal commutants, one of them from a statement on matrices that is proved in Lean. The first route used the theorem on internal commutants of
Kazhdan groups (`kazhdan-commutants-are-internal`: Theorem 1.2 / 6.7 of Liu's manuscript of 20 September 2026, and Theorem B of the preprint arXiv:2609.37761v2, which is based on it). The proof of Theorem B was read in this lane on 2026-12-15 by three fresh AI referees, each on a different part (sections 2 and 3; section 4; section 5 and the deduction of Theorem B in section 6), and none found a gap. So each part was read once here. It is not machine-checked, and it is no longer needed here.

A finitely presented example with both vertex groups residually finite is not claimed.
