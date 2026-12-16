---
rg: 2
id: pd3-is-3-manifold-iff-pieces-relatively-hyperbolic-proof
kind: route
title: Each relatively hyperbolic piece has a sphere at infinity, so it is a cusped hyperbolic manifold, and the pieces are glued along tori
target: pd3-is-3-manifold-iff-pieces-relatively-hyperbolic
requires:
  - torsion-free-cannon-conjecture-holds
---

**The decomposition.** F. Castel, *Centralisateurs d'elements dans les PD(3)-paires*, Comment. Math. Helv. 82 (2007), Theorem 3: every Poincare duality group of
dimension 3 has a decomposition as in the claim, with edge groups virtually `Z^2`, and it is unique. The boundary subgroups of a vertex group inherit the
orientation character of `G`. As `G` is orientable, the edge groups are orientable, so they are `Z^2` and not Klein bottle groups. If `G` is
polycyclic, it is a 3-manifold group, and it has no atoroidal piece that is not of Seifert type. So we may assume that it is not.

## 1. Proof of Lemma 1

Let `E` be the disjoint union of the sets `K/P`, `P` in `Omega`. Suppose that `e`, `e'` in `E` are different and that `S = Stab(e) meet Stab(e')` has finite index in
`Stab(e)`. Then `S` is a Poincare duality group of dimension 2. By Strebel's theorem it has finite index in `Stab(e')` too. It has infinite index in `K`. Let
`M = F_2[K/S]`. By duality for the pair, `H_3(K, Omega; M) = H^0(K; M) = 0`, because `K/S` is infinite. So the map from the sum of the groups `H_2(P; M)` to
`H_2(K; M) = H_2(S; F_2) = F_2` is injective. The sum is the sum of `H_2(Stab_S(x); F_2)` over the `S`-orbits of points `x` in `E`. Both `e` and `e'` are fixed
by `S`, so it has dimension at least 2. This is a contradiction. QED

## 2. Relatively hyperbolic pieces are manifolds

**Lemma 2.** Let `(K, Omega)` be an orientable Poincare duality pair of dimension 3 with `Omega = {P_1, ..., P_n}`, `n >= 1`, all `P_i` isomorphic to `Z^2` and of infinite
index. If `K` is hyperbolic relative to `Omega`, then `K` is the fundamental group of a compact aspherical 3-manifold `M` whose boundary components are
incompressible tori `T_1, ..., T_n`, with `P_i` conjugate to the group of `T_i`.

*Proof.* The Bowditch boundary of `(K, Omega)` is a 2-sphere (Tshishiku--Walsh, Theorem 4; Manning--Wang). By Groves--Manning--Sisto, Corollary 1.4, Cannon's
conjecture implies that `K` is isomorphic to a discrete group of isometries of hyperbolic 3-space. Cannon's conjecture holds by
`torsion-free-cannon-conjecture-holds`, for groups with torsion as well, which is needed for the fillings used there. Let `N` be the quotient of
hyperbolic space by `K`.

*Cusps.* `K` is torsion-free and hyperbolic relative to `Omega`. So different conjugates of the `P_i` meet trivially, also for different `i`, a `P_i` is its own normalizer, and every
`Z^2` in `K` is conjugate into some `P_i` (Osin). The group `P_i` is parabolic. The stabilizer of its fixed point contains `P_i` with finite index, so it equals
`P_i`. So `N` has `n` different cusps with tori `T_i` and groups `P_i`, and every cusp of `N` whose group contains `Z^2` is one of them.

*Nothing else.* Let `K_+` be the subgroup of index at most 2 that preserves orientation, and `N_+` its quotient. The `P_i` lie in `K_+`, as their quotients on
horospheres are tori. By the relative core theorem (D. McCullough, *Compact submanifolds of 3-manifolds with boundary*, Quart. J. Math. Oxford 37 (1986)) there is a compact
submanifold `M_+` of `N_+`, homotopy equivalent to `N_+`, whose boundary contains the tori of all cusps of `N_+` with group `Z^2`. As `N_+` is irreducible, we may assume that no
boundary component is a sphere. The double of `(K, Omega)` is a Poincare duality group of dimension 3, so its Euler characteristic `2 chi(K) - sum chi(P_i)` is
0. So `chi(K) = 0`, `chi(K_+) = 0` and `chi(boundary M_+) = 2 chi(M_+) = 0`, and every boundary component is a torus. Each is incompressible, because otherwise the irreducible
manifold `M_+` would be a solid torus, and `K_+` contains `Z^2`. So `K_+` with the boundary groups of `M_+` is a Poincare duality pair. None of them has finite index, because `K`
is not virtually `Z^2`. Let `B` be a boundary component. Its group is conjugate in `K` into some `P_i`, so it is commensurable with the group of a cusp torus of `N_+`. By
Lemma 1, `B` is this torus. So `N_+` is the union of `M_+` and cusps, and it has finite volume. So `N` has finite volume. Let `M` be `N` without its open cusps. Its boundary
components have groups that contain `Z^2`, so they are `T_1, ..., T_n`. QED

## 3. The theorem

**If.** Let every atoroidal vertex group that is not of Seifert type be relatively hyperbolic. If there are no edges, `G` is of Seifert type or hyperbolic. In the second
case its boundary is a 2-sphere (Bestvina--Mess, Bestvina), and `torsion-free-cannon-conjecture-holds` applies. If there are edges, every vertex group is the group
of a compact aspherical 3-manifold whose boundary tori correspond to the adjacent edges: by definition for Seifert type, and by Lemma 2 otherwise. An
isomorphism between the groups of two tori is induced by a homeomorphism. So the manifolds can be glued according to the graph. The result is a closed 3-manifold with
fundamental group `G`. It is aspherical, because the pieces are aspherical and the tori incompressible.

**Only if.** Let `G` be the group of a closed aspherical 3-manifold. It is orientable, because `G` is. By geometrization, its torus decomposition has
pieces that are Seifert manifolds or have complete hyperbolic interior of finite volume. By the uniqueness in Castel's theorem this is the decomposition
of `G`. The group of a hyperbolic piece is hyperbolic relative to its boundary tori. QED
