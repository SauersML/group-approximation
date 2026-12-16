---
rg: 2
id: bb-poincare-kernel-gd-three-via-criterion
kind: route
title: The Poincaré-sphere spine is acyclic and not contractible, so the criterion gives cohomological dimension 2 and geometric dimension 3
target: bestvina-brady-poincare-kernel-has-geometric-dimension-three
requires: [raag-height-kernel-gd-three-criterion]
---

Let `L` be a flag triangulation of a spine of the Poincaré homology sphere. It is a finite connected
2-complex. The homology sphere minus an open ball deformation retracts to it, so `L` is acyclic and
`pi_1(L)` is the fundamental group of the homology sphere, which has order 120. So `L` is not
contractible. Part 4 of `raag-height-kernel-gd-three-criterion` gives `cd H_L = 2` and `gd H_L = 3`.
