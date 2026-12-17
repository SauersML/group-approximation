---
rg: 2
id: gem-finite-matrices-see-only-mapping-classes-proof
kind: route
title: One finitely generated simple group of the line that is not hyperlinear, a simple group of local homeomorphisms around it, and fragmentation
target: gem-finite-matrices-see-only-mapping-classes
requires:
  - left-orderable-group-that-is-not-hyperlinear
  - total-collapse-holds-for-every-matrix-ideal
---
The complete proof is the section "Proof" of `gem-finite-matrices-see-only-mapping-classes`. Its steps:

1. **Local homeomorphisms form a simple group.** Every homeomorphism of `R^n` with compact support is a commutator of two such maps, by repeating it in smaller and smaller balls; and a normal subgroup other than `1` contains everything that lives in one small ball.
2. **One bad group inside.** By the first required page and a theorem of Darbinyan and Steenbock there is a finitely generated simple left-orderable group that is not hyperlinear. It acts on an interval, and so radially on a shell in `R^n`.
3. **It dies for every kind of negligible error.** This is the second required page. By step 1 all local homeomorphisms die with it.
4. **From local to isotopic.** On a closed manifold every homeomorphism isotopic to the identity is a product of local ones (Edwards and Kirby).
5. **Nothing more is lost on surfaces.** Mapping class groups of closed orientable surfaces are residually finite, so permutation matrices see every nontrivial class.
