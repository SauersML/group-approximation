---
rg: 2
id: hyperbolic-volume-form-from-euler-characteristic
kind: route
title: By tameness a hyperbolic 3-manifold with finitely generated nonabelian group has Euler characteristic zero exactly when all its ends are cusps
target: hyperbolic-3-manifold-absorbs-iff-infinite-volume
requires:
  - three-manifold-factor-absorbs-iff-euler-negative
---

`G` is torsion-free. By `three-manifold-factor-absorbs-iff-euler-negative` we have to show that `chi(G) < 0` if and
only if `N` has infinite volume.

`N` is irreducible and aspherical. By the tameness theorem (Agol; Calegari-Gabai) `N` is the interior of a compact manifold `N'`, and
`chi(G) = chi(N') = chi(bd N')/2`. No boundary component is a sphere, because then `N'` would be a ball.
So `chi(G) <= 0`, with equality exactly if all boundary components are tori (or there are none).

*Finite volume.* Then `N` is compact or all its ends are cusps `T^2 x [0, infinity)`. So `chi(G) = 0`.

*All boundary components are tori.* If there are none, `N` is compact. Let `S` be a boundary torus. It is
incompressible, since otherwise `N'` is a solid torus and `G = Z`. So `pi_1(S) = Z^2` is a discrete
group of parabolic isometries, and `N` contains a cusp `T^2 x [0, infinity)` with this group up to conjugation and
finite index. The cusp is a neighbourhood of an end of `N`, so of a boundary component `S'` of `N'`, and a
subgroup `Q` of finite index in `pi_1(S)` is conjugate to one of finite index in `pi_1(S')`.
Suppose `S != S'`. Disjoint product neighbourhoods `E, E'` of the two ends of `N` lift, up to finite
coverings, to disjoint closed subsets `T^2 x [0, infinity)` of `H^3/Q = T^2 x R`. The boundary torus of each is
incompressible, so it separates the two ends of `T^2 x R`, and each subset is a neighbourhood of exactly one end. The complement
of these lifts is compact and contains the whole fibre over any point of `N` outside `E` and `E'`. So
`H^3/Q -> N` has finite degree, and `G` is a finite extension of `Z^2`, so it is elementary. But torsion-free elementary
discrete groups of orientation preserving isometries of `H^3` are abelian, a contradiction. So `S = S'`, and every end of `N` is a cusp. The rest of `N` is compact, and
a cusp has finite volume. So `N` has finite volume.
