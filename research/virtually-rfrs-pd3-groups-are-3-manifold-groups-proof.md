---
rg: 2
id: virtually-rfrs-pd3-groups-are-3-manifold-groups-proof
kind: route
title: Finitely generated subgroups are of type FP, so the L2-Betti numbers vanish, so the group fibres virtually, and the fibre is a surface group
target: virtually-rfrs-pd3-groups-are-3-manifold-groups
requires: [pd3-groups-in-division-rings-are-almost-coherent]
---

**Results used.**
1. *Subgroups.* `pd3-groups-in-division-rings-are-almost-coherent`, with its proof: if `Z[G]` embeds in a division ring and `G` is a Poincare duality group of dimension 3, every finitely generated subgroup of `G` is of type `FP`.
2. *Coherent RFRS groups.* arXiv:2603.16763, Theorem 3.5, part 1: let `G` be RFRS and `k` a field. If every finitely generated subgroup of `G` is of type `FP_{n+1}(k)`, then the L2-Betti numbers of `G` over `k` vanish in all degrees `i` with
   `1 < i <= n`. We use `k = Q` and `n = 2`.
3. *Fibring.* D. Kielak, *Residually finite rationally solvable groups and virtual fibring*, J. Amer. Math. Soc. 33 (2020): an infinite finitely generated RFRS group has a finite-index subgroup that maps onto `Z` with finitely generated kernel if and only if its first
   L2-Betti number is 0. (Quoted from the introduction of arXiv:2506.14666.)
4. *Kernels.* If an orientable Poincare duality group of dimension 3 maps onto `Z` with finitely generated kernel, the kernel is an orientable Poincare duality group of dimension 2. This is a case of a theorem of Hillman and Kochloukova; we use the statement and proof in
   arXiv:2506.14666, Theorem 5.6 (there for pairs of dimension `n`, with a kernel of type `FP_m` for `m = floor(n/2)`).
5. *Dimension 2.* Poincare duality groups of dimension 2 are the groups of closed aspherical surfaces (Eckmann, Mueller, Linnell).
6. *Finite index.* If a Poincare duality group of dimension 3 has a finite-index subgroup that is the fundamental group of a closed aspherical
   3-manifold, it is itself such a group. This follows from geometrization; see J. A. Hillman, *Some questions on subgroups of
   3-dimensional Poincare duality groups*, arXiv:1608.01407v3, Section 5.

**Proof.** Let `G_1` be an RFRS subgroup of finite index in `G`. Subgroups of RFRS groups are RFRS, so we may assume that `G_1` is orientable.

*`Z[G_1]` embeds in a division ring.* `G_1` is locally indicable: let `H` be a finitely generated subgroup with `b_1(H) = 0`. Then `H` is RFRS, and in its defining chain every term contains the kernel of the map from the previous term to its rational abelianization. So all terms are equal to `H`. Their
intersection is trivial, so `H = 1`. By Jaikin-Zapirain and Lopez-Alvarez the group ring of a locally indicable group embeds in a division ring.

*The L2-Betti numbers vanish.* By 1 every finitely generated subgroup of `G_1` is of type `FP`, so it is of type `FP_3(Q)`. By 2 the second L2-Betti number of `G_1` is 0. By duality the first one is equal to it, so it is 0.

*`G_1` fibres virtually.* By 3 a finite-index subgroup `G_0` of `G_1` maps onto `Z` with finitely generated kernel `K`. By 4 and 5 the kernel is the group of a closed aspherical surface. An automorphism of a surface group is induced by a homeomorphism of the surface
(Dehn, Nielsen, Baer), so `G_0 = K x| Z` is the fundamental group of a closed 3-manifold `M` that fibres over the circle, and `M` is aspherical.

*From `G_0` to `G`.* By 6, `G` is the fundamental group of a closed aspherical 3-manifold `N`. The cover of `N` with group `G_0` is homotopy equivalent to `M`, hence homeomorphic to `M` by geometrization, so `N` is virtually fibred. QED

**A second reference for the third step.** Theorem 5.8 of arXiv:2506.14666 says directly that an RFRS Poincare duality group of dimension 3 with first L2-Betti number 0 is virtually the group of a fibred 3-manifold. Its proof there is labelled a sketch, so we do not
rest on it.
