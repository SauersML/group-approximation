---
rg: 2
id: weight-r-deficiency-r-groups-are-locally-indicable-proof
kind: route
title: Attaching r discs makes the 2-complex contractible, and subcomplexes of contractible 2-complexes have locally indicable groups
target: weight-r-deficiency-r-groups-are-locally-indicable
requires: [b1-zero-2-complexes-map-trivially-into-class-s]
---

Homology has integer coefficients. `G` is the normal closure of `g_1, ..., g_r`, and `H_1(G) = Z^r`.

**Part 1.** Let `K` be a connected 2-complex with `pi_1(K) = G` and `H_2(K) = 0`. Attach `r` 2-cells along loops
representing `g_1, ..., g_r`. The result `L` is a simply connected 2-complex. The exact sequence of `(L, K)` is

`0 = H_2(K) -> H_2(L) -> Z^r -> H_1(K) = Z^r -> H_1(L) = 0`.

A surjection from `Z^r` to `Z^r` is injective, so `H_2(L) = 0`. A simply connected 2-complex with `H_2 = 0` is
contractible, by the theorems of Hurewicz and Whitehead. So `K` is a connected subcomplex of a contractible
2-complex. By part 2 of `b1-zero-2-complexes-map-trivially-into-class-s`, `K` is aspherical and `G` is locally
indicable. A nontrivial finite cyclic group does not map onto `Z`, so `G` is torsion-free.

**Part 2.** Take a finite presentation with `m` generators and `s` relators and let `K` be its complex. Then
`1 - m + s = chi(K) = 1 - r + rank H_2(K)`. So `m - s = r - rank H_2(K) <= r`. If `m - s = r`, then `H_2(K)` has rank 0.
It is a subgroup of the free abelian group of 2-chains, so it is 0, and `G` is locally indicable by part 1. A
nontrivial finitely generated group with finite abelianization does not map onto `Z`. So if `G` contains one,
then `m - s <= r - 1`. Finite groups and perfect groups have finite abelianization. So do discrete groups
with property (T), and those are finitely generated.

**Part 3.** If `X` is homotopy equivalent to a 2-complex `K`, then `pi_1(K) = G` and `H_2(K) = H_2(X) = 0`. By part 1
`G` is locally indicable.

**Part 4.** By Theorem B of arXiv:2612.00660 the group `G` is finitely presented by two generators and two
relators, is the normal closure of one element `t`, and has `H_1(G) = Z`. The six-cell complex `X` satisfies D(2),
has `pi_1(X) = G` and has the integral homology of a circle, so `H_2(X) = 0`. `G` is an HNN extension of the
finite group `A`, in which the element `h` has order `m = kn >= 2`. So `A` is a nontrivial finite subgroup of
`G`. Part 2 with `r = 1` gives `def(G) <= 0`, and the presentation just mentioned has deficiency 0. Part 3
gives the statement on `X`. For `G_1` the source states (A1) to (A3), and
`research/artifacts/op-twodim/ivanov-triples-check.py` recomputes them.
