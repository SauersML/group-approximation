---
rg: 2
id: all-3-manifolds-linear-iff-mixed-ones-share-a-size-proof
kind: route
title: Compact cores and Malcev's local theorem in one direction, an infinite connected sum with all lens spaces in the other
target: all-3-manifolds-linear-iff-mixed-ones-share-a-size
requires:
  - graph-manifold-groups-share-one-matrix-size
---

*16 December 2026. Written by one AI agent. Nobody else has read it yet.*

**(3) implies (2).** Let `C` be a compact 3-manifold. It is a retract of its double, so `pi_1(C)` is a subgroup of the fundamental group of a closed 3-manifold. Passing to the orientable double cover costs a factor 2 in the size. A closed orientable 3-manifold is a connected sum of finitely many copies of `S^2 x S^1` and irreducible manifolds, and its group is the free product of their groups. The groups of the summands that are not mixed embed in `GL_n(C)` for one fixed `n`, by `graph-manifold-groups-share-one-matrix-size`. Those of the mixed summands embed in `GL_(N')(C)`. By Lemma 3 of the proof of that claim, the free product embeds in `GL_(m+1)(C)` with `m = max(n, N')`. So `N = 2(m + 1)` is enough.

**(2) implies (1), and the last sentence of the theorem.** Let `X` be a 3-manifold and `G = pi_1(X)`. This is a countable group. Let `H` be a finitely generated subgroup. The covering space of `X` with group `H` has a compact core: by a theorem of P. Scott (1973) there is a compact 3-dimensional submanifold whose inclusion is an isomorphism of fundamental groups. So `H` is the group of a compact 3-manifold, and there is an injective homomorphism `r_H : H -> GL_N(C)`.

Now we use Malcev's local theorem; here is the argument. Put `r_H(g) = 1` for `g` in `G` outside `H`. For `g` in `G` let `S_g` be the set of all finitely generated subgroups that contain `g`. Finitely many sets `S_g` always have a common element. So there is an ultrafilter on the set of all finitely generated subgroups that contains all `S_g`. Let `k` be the ultrapower of the field `C` for it. The map `g -> (r_H(g))_H` from `G` to `GL_N(k)` is a homomorphism, because `r_H(gg') = r_H(g) r_H(g')` for all `H` in the intersection of `S_g` and `S_g'`. It is injective, because `r_H(g) != 1` for `g != 1` and all `H` in `S_g`. The field `k` has characteristic 0. As `G` is countable, the entries of all matrices lie in a countable subfield of `k`, and this subfield embeds in `C`.

**(1) implies (3).** Suppose that (3) is false. Then for every `j >= 1` there is a mixed manifold `M_j` whose group does not embed in `GL_j(C)`. For `j >= 2` let `L_j` be a lens space with fundamental group `Z/j`. Remove from `R^3` infinitely many open round balls with disjoint closures, such that every compact set meets only finitely many of them. Glue `M_j` minus an open ball and `L_j` minus an open ball, for all `j`, to the boundary spheres. The result `X` is an orientable 3-manifold without boundary, not compact. By van Kampen's theorem, `pi_1(X)` is the free product of all `pi_1(M_j)` and all `Z/j`.

Suppose `pi_1(X)` embeds in `GL_n(k)` for a field `k`.

- *The characteristic of `k` is 0.* Let it be `p > 0`. An element `u` of order `p^s` in `GL_n(k)` satisfies `(u - 1)^(p^s) = u^(p^s) - 1 = 0`. So `u - 1` is nilpotent and `(u - 1)^n = 0`. Hence `u^(p^r) = 1` as soon as `p^r >= n`. But `pi_1(X)` contains elements of order `p^s` for every `s`.
- *Contradiction.* Let `j >= n`. The group `pi_1(M_j)` is finitely generated and lies in `GL_n(k)`, so it lies in `GL_n(k')` for a finitely generated field `k'` of characteristic 0. This field embeds in `C`. So `pi_1(M_j)` embeds in `GL_n(C)`, and so in `GL_j(C)`. This is false.

So (1) is false. QED
