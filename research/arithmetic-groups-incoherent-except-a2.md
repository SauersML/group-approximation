---
rg: 2
id: arithmetic-groups-incoherent-except-a2
kind: claim
title: "Arithmetic subgroups of an almost Q-simple group of Q-rank at least 2 contain F2 x F2, and so are not coherent, unless the relative root system has type A2"
---

A group is *coherent* if all its finitely generated subgroups are finitely presented. `F₂` is the free group of rank 2. The group `F₂ × F₂` is not coherent.

**Theorem.** Let `G` be a connected semisimple algebraic group over `Q`, almost simple over `Q`, of `Q`-rank at least 2. If its relative root system is not of type `A₂`, every arithmetic subgroup of `G` contains `F₂ × F₂`. So it is not coherent.

**Corollary.** Let `G` be split over `Q` and almost simple, of rank at least 2, for example `SL(n)`, `Sp(2n)`, `G₂` or `E₈`. Every arithmetic subgroup of `G` is incoherent, except possibly if `G` has type `A₂`. So among the groups `G(Z)` of split simple groups of rank at least 2, the question whether they are coherent is left only for `SL(3,Z)`, which is isomorphic to `PGL(3,Z)`. This is Serre's question.

Route: `arithmetic-groups-incoherent-except-a2-proof`.

## The exception

`SL(3,Z)` does not contain `F₂ × Z`, see `thin-subgroups-of-sl3z-and-coherence`. So the exception in the theorem is real for the method, not only for the proof.

Type `A₂` also contains the groups `SL(3,D)` for a division algebra `D` over `Q`. If the elements of reduced norm 1 in `D ⊗ R` form a group that is neither compact nor commutative, its arithmetic subgroups contain `F₂`. This group and `SL(2,D)` commute in block-diagonal position, so again `F₂ × F₂` occurs. The groups `SL(3,O)` for the ring of integers `O` of a number field are not covered.

## What is ours and what is not

M. Kapovich (*Noncoherence of arithmetic hyperbolic lattices*, arXiv:1005.4135, Conjecture 1.1) conjectures that a lattice in a semisimple Lie group is never coherent, except in groups locally isomorphic to `SL(2,R)` or `SL(2,C)`. He notes that this holds for every lattice that contains `F₂ × F₂`, and that many lattices of higher rank do. The theorem says which arithmetic groups of `Q`-rank at least 2 are covered in this way.

For `SL(n,Z)`, `n ≥ 4`, this is the standard argument. The general statement needs only a pair of strongly orthogonal roots and is probably known to specialists. We found no place where it is stated (16 December 2026, six web searches, mostly excerpts).
