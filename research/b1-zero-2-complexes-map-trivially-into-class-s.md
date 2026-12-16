---
rg: 2
id: b1-zero-2-complexes-map-trivially-into-class-s
kind: claim
title: A map from a finite connected 2-complex with vanishing first rational homology to a subcomplex of a contractible 2-complex is nullhomotopic
distinct_from:
  whitehead-asphericity-conjecture: that is the case of maps from the 2-sphere; this covers every finite connected source with first rational Betti number zero, so it also controls the fundamental group.
  acyclic-subcomplex-of-contractible-2-complex-pi1-nonhyperlinear: that restricts the fundamental group of an acyclic finite subcomplex; this says that such a subcomplex is contractible.
  contractible-2-complex-subcomplexes-have-torsion-free-pi1: that is torsion-freeness of the fundamental group; this gives local indicability, which is stronger.
---

All complexes are CW complexes of dimension at most 2. Let `S` be the class of all subcomplexes of
contractible 2-complexes, finite or not.

1. **Maps.** Let `X` be a finite connected 2-complex with `H_1(X; Q) = 0`, and let `Y` be in `S`.
   Then every map `X -> Y` is nullhomotopic.
2. **Consequence.** Every connected `Y` in `S` is aspherical, and `pi_1(Y)` is locally indicable:
   every nontrivial finitely generated subgroup maps onto `Z`.

**Source.** L. Bartholdi, V. Ionin, A. Kuzminskiy, R. Mikhailov, *On the Whitehead asphericity
conjecture*, arXiv:2612.22493v1, 14 December 2026 (https://arxiv.org/abs/2612.22493): part 1 is
Theorem A and part 2 is Corollary B. It is an unrefereed preprint. The authors report a Lean 4
verification (https://github.com/madoka-wizard/whitehead-conjecture), which was not rerun here.

**Status here.** The paper's proof was read in full on 2026-12-15 and is reproduced in
`b1-zero-2-complexes-map-trivially-via-systems`. Its one outside input is
`nonsingular-systems-over-groups-are-solvable`, which this graph cites from another unrefereed
preprint. So the claim rests on two preprints, both read in full here and neither refereed.
