---
rg: 2
id: virtually-rfrs-pd3-groups-are-3-manifold-groups-proof
kind: route
title: Combine the fibring theorem of Fisher, Italiano and Kielak with vanishing of the first L2-Betti number, then pass from finite index to the group
target: virtually-rfrs-pd3-groups-are-3-manifold-groups
requires: []
---

**Results used.**
1. *Vanishing.* hexagon:2611.01043v1, Theorem B: for a finitely presented Poincare duality group of dimension at least 3 the
   first L2-Betti number is 0. This is the condition named in the claim.
2. *Fibring.* S. P. Fisher, G. Italiano, D. Kielak, *Virtual fibring of Poincare-duality groups*, arXiv:2506.14666v1, Theorem 5.8,
   in the case without boundary: an orientable RFRS Poincare duality group of dimension 3 has a finite-index subgroup which is the fundamental group
   of a fibred 3-manifold if and only if its first L2-Betti number is 0. Their proof is labelled a sketch and refers to
   another paper for the last step.
3. *Finite index.* If a Poincare duality group of dimension 3 has a finite-index subgroup that is the fundamental group of a closed aspherical
   3-manifold, it is itself such a group. This follows from geometrization; see J. A. Hillman, *Some questions on subgroups of
   3-dimensional Poincare duality groups*, arXiv:1608.01407v3, Section 5.

**Proof.** Let `G_1` be an RFRS subgroup of finite index in `G`. Subgroups of RFRS groups are RFRS, so we may replace `G_1` by its
orientation subgroup, of index at most 2. It is finitely presented and an orientable Poincare duality group of dimension 3. By 1 its
first L2-Betti number is 0. By 2 a finite-index subgroup `G_0` of `G_1` is the fundamental group of a fibred closed 3-manifold `M`. The fibre is
a closed surface. It is neither a sphere nor a projective plane, because `G_0` has cohomological dimension 3. So `M` is aspherical. By 3, `G` is the
fundamental group of a closed aspherical 3-manifold `N`. The cover of `N` with group `G_0` is homotopy equivalent to `M`, hence
homeomorphic to `M` by geometrization, so `N` is virtually fibred. QED
