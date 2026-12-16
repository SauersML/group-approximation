---
rg: 2
id: hyperbolic-reflection-group-trick
kind: claim
title: "Avramidi--Okun--Schreve: every compact aspherical n-manifold with nonempty triangulable boundary and hyperbolic group is a retract of a closed aspherical n-manifold with hyperbolic group"
distinct_from:
  closed-aspherical-hyperbolic-nonsofic-manifolds: that is an application to one kind of group; this is the general construction and says nothing about soficity
---

Let `N` be a compact `n`-manifold with nonempty boundary, and let a flag triangulation of the boundary be given. There is
a closed `n`-manifold `M` such that

1. `N` is a retract of `M`, so `pi_1(N)` embeds in `pi_1(M)`;
2. if `N` is aspherical, then `M` is aspherical;
3. if `pi_1(N)` is word-hyperbolic, then `pi_1(M)` is word-hyperbolic;
4. if `pi_1(N)` is residually finite, then `pi_1(M)` is residually finite.

This is Theorem D, parts (1), (2), (4) and (6), of Grigori Avramidi, Boris Okun and Kevin Schreve, *Homology growth,
hyperbolization, and fibering*, Geom. Funct. Anal. 34 (2024), 303--376, arXiv:2301.06112v2. The introduction states part (6)
without further hypothesis; the appendix restates and proves it for aspherical `N`. Route: `hyperbolic-reflection-group-trick-citation`.

**Why it is needed.** Davis' reflection group trick gives 1, 2 and 4 in every dimension. It uses a right-angled Coxeter
group on the flag triangulation, and that group is hyperbolic only if the triangulation has no empty square. The authors
note that for `n > 5` a flag triangulation of the boundary always has empty squares. They first apply the strict
hyperbolization of Charney and Davis, which removes this condition.

**Related.** Belegradek, *Aspherical manifolds, relative hyperbolicity, simplicial volume, and assembly maps*, Algebr.
Geom. Topol. 6 (2006), 1341--1354, arXiv:math/0509504, proves the version that starts from a closed aspherical triangulated
`n`-manifold with hyperbolic group and raises the dimension by one.
