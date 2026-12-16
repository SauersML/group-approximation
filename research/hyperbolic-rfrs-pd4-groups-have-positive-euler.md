---
rg: 2
id: hyperbolic-rfrs-pd4-groups-have-positive-euler
kind: claim
title: A hyperbolic, virtually RFRS Poincare duality group of dimension 4 has positive Euler characteristic
distinct_from:
  hyperbolic-cubed-4-manifolds-have-positive-euler: "That page treats closed cubed 4-manifolds and Coxeter groups, with a proof by walls. This one treats all duality groups with an RFRS subgroup of finite index, with a proof by fibring, and rests on the Singer theorem in dimension four."
---

**Theorem.** Let `D` be a word-hyperbolic Poincare duality group of dimension 4 over `Z` with an RFRS subgroup of finite index, for example a virtually special one. Then `chi(D) > 0`.

**Why it matters here.** The page `every-pd3-group-is-a-3-manifold-group` looks for a negative answer to Wall's question in dimension four: a hyperbolic duality group `D` of dimension 4 that maps onto `Z` with a finitely presented duality group of dimension 3 as kernel. Such a `D` has
Euler characteristic 0. The theorem says that no such `D` is virtually RFRS. It says nothing about groups `D` that are not virtually RFRS, and we do not know whether one of those has Euler characteristic 0.

**Status.** Proof in `hyperbolic-rfrs-pd4-groups-have-positive-euler-proof`. It rests on OpenAI's `singer-conjecture-in-dimension-four`. No human expert has read it, and there is no Lean proof. Two web searches on 2026-12-16 found no
earlier statement. That is weak evidence. The nearest result we saw, in search excerpts only, is in J.-F. Lafont and L. Ruffoni, *Special cubulation of strict hyperbolization* (arXiv:2206.03620): `chi >= 0` from virtual specialness, and `chi > 0` from negative curvature.
