---
rg: 2
id: common-quotients-of-cubulated-hyperbolic-groups-proof
kind: route
title: "Treat the subgroups one after another, keeping one nontrivial commutator in each; for the common quotient use the free product"
target: common-quotients-of-cubulated-hyperbolic-groups
requires: [cubulated-quotients-generated-by-a-subgroup]
---

*On the description of `𝒞`.* A group in `𝒞` is virtually special by Agol (*The virtual Haken conjecture*, Theorem 1.1, https://arxiv.org/abs/1204.2810). Conversely let `G` be hyperbolic with a finite-index subgroup `G_0` that is the fundamental group of a compact special cube complex, with universal cover `X`. Two different points `p, q` of `∂G = ∂G_0 = ∂X` are separated by a hyperplane `u` of `X` with `p, q ∉ Λu`: take a hyperplane `u` that separates two far
apart points of a geodesic line from `q` to `p`; the line meets `u` in one point, and if `p` or `q` were in `Λu`, a ray of the line would lie in the closed convex set `u` (Section 1 of the proof of `cubulations-avoiding-cyclic-subgroups`). The subgroup of `Stab_{G_0}(u)` that preserves the sides of `u` is quasiconvex and of codimension 1 in `G_0`, hence in `G`, and `p`, `q` lie in different components of the complement of its limit set, because the two sides of `u` give disjoint open sets that cover this complement. So `G` acts properly and cocompactly on a CAT(0) cube complex by Bergeron–Wise, *A boundary criterion for cubulation*, Theorem 1.4,
https://arxiv.org/abs/0908.3609.

**A remark on torsion-free hyperbolic groups.** Elementary subgroups of such a group are trivial or infinite cyclic, and centralisers of nontrivial elements are infinite cyclic. So a subgroup in which all elements commute is elementary, and a subgroup is non-elementary if and only if it is not abelian.

**(a)** Induction on `k`; for `k = 0` take `Ḡ = G`. Choose `x_i, y_i ∈ H_i` with `[x_i,y_i] ≠ 1` for all `i`. By `cubulated-quotients-generated-by-a-subgroup` there is an epimorphism `φ_1: G -> G_1` with `G_1 ∈ 𝒞` and `φ_1(H_1) = G_1`, injective on `Q ∪ {1, [x_2,y_2],...,[x_k,y_k]}`. The groups `φ_1(H_2),...,φ_1(H_k)` are not abelian, so they are non-elementary in `G_1`. By induction there is an epimorphism
`φ_2: G_1 -> Ḡ`, `Ḡ ∈ 𝒞`, injective on `φ_1(Q)`, with `φ_2φ_1(H_i) = Ḡ` for `i ≥ 2`. Also `φ_2φ_1(H_1) = φ_2(G_1) = Ḡ`. Put `φ = φ_2φ_1`.

**(b)** Let `G = G_1 * ... * G_k`. It is torsion-free, hyperbolic and non-elementary. It acts properly and cocompactly on a CAT(0) cube complex: let `G_i` act on `X_i`, freely since `G_i` is torsion-free; join the compact nonpositively curved cube complexes `G_i\X_i` by edges to one more vertex; the result is a compact nonpositively curved cube complex with fundamental group `G`. So `G ∈ 𝒞`. Apply (a) to the subgroups `G_i` of `G`, which are not
abelian, and to the union `Q` of the given finite sets. ∎
