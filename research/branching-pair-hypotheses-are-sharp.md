---
rg: 2
id: branching-pair-hypotheses-are-sharp
kind: claim
title: "The branching-pair criterion is false without the triangle, without the flip, and without property (T)"
distinct_from:
  branching-kazhdan-pairs-are-not-hyperlinear: "That is the criterion; this gives groups with good matrix models that satisfy all but one of its hypotheses."
---

Notation `A, D, X, Y` is that of `branching-kazhdan-pairs-are-not-hyperlinear`. In 1 and 2 let `Γ` be a residually finite Kazhdan group that is not
abelian. In each of 1, 2, 3 the subgroups `A` and `D` commute elementwise and are not abelian, and the group is sofic, hyperlinear and MF.

1. **No triangle.** `Γ ≀ Z/2`, `A = Γ × 1`, `D = 1 × Γ`. Here `A`, `D` are Kazhdan and `σ in X ∩ Y`.
2. **No flip.** `Γ ≀ Z/3`, `D = Γ_1`, `A = Γ_2 × Γ_3`. Here `A`, `D` are Kazhdan and `c, c^2, c^(-1)c^2 in X`.
3. **No property (T).** `K ≀ F` for a finite nonabelian group `K` and the free group `F` on `a, b, y`, with `A`, `D` the sums of the copies of `K` over
   the reduced words that begin with `a^(±1)` or `b^(±1)`, and over those that begin with `y^(±1)`. This is a branching pair.

Two further facts.

4. **The flip is needed in both directions, and sofic does not give MF.** Let `d ≥ 3`, let `k` be a finite field, and let `Γ = EL_3(k) × EL_(3d)(R)` be the residually finite Kazhdan group of
   `residually-finite-kazhdan-group-containing-its-square`, so that `Γ ≅ EL_3(R)`, and let `B_1, …, B_d ≅ Γ` be the block diagonal copies of `EL_3(R)` in it. Let
   `H = <Γ, t | t g t^(-1) = β(g)>` with an isomorphism `β : Γ → B_1`. In `H` the pair `D = B_1`, `A = B_2 × B_3` with `y = t` and signed block permutations `x_1, x_2` satisfies every
   hypothesis of the criterion, with `x_1, x_2, x_1^(-1)x_2 in X` and `A^y ≤ D`, except `A^(y^(-1)) ≤ D`. The finitely generated group `H` is sofic, and it is not MF.
5. **Haagerup groups, and Thompson's `V`.** In a group with the Haagerup property every branching pair of Kazhdan subgroups is abelian. So the
   criterion says nothing about such groups. `V` is one of them. It has a branching pair with `A ≅ D ≅ V`, so all hypotheses hold in it except property (T).

In 3 the groups `A`, `D` are not finitely generated. For finitely generated nonabelian `A`, `D` without property (T), an example that is LEF does not exist
(`nonabelian-branching-pairs-are-far-from-linear`), and a sofic one exists if `V` is sofic. That `V` is sofic is Theorem 1.1 of Chaudkhari--Juschenko--Muliarchyk, arXiv:2610.25415 (`thompson-v-is-sofic`), an unrefereed 2026 preprint; its statement was opened, its proof was not checked here.
