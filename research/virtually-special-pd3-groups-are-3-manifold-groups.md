---
rg: 2
id: virtually-special-pd3-groups-are-3-manifold-groups
kind: claim
title: Every virtually compact special Poincare duality group of dimension 3 is the fundamental group of a closed aspherical 3-manifold
---

Let `G` be a Poincare duality group of dimension 3 over `Z` with a finite-index subgroup that is the fundamental group of a compact special
cube complex. Then `G` is the fundamental group of a closed aspherical 3-manifold.

**Idea.** Cut `G` along its `Z^2` subgroups. In the cube complex these tori are convex (Wise--Woodhouse), because they do not lie in
flats of higher dimension, so the pieces are convex too. For convex pieces of special
groups there is no hidden flatness: a piece whose `Z^2` subgroups are all on the boundary is hyperbolic relative to its boundary (Genevois). Then
`pd3-is-3-manifold-iff-pieces-relatively-hyperbolic` applies.

**What it uses.** No L2-Betti numbers and no fibring. Cannon's conjecture can be avoided as well: for groups that act properly and cocompactly on CAT(0) cube
complexes the two places where it enters were known before, by Markovic and Haissinsky without tori, and by Groves and Manning
(*Specializing cubulated relatively hyperbolic groups*, arXiv:2008.13677, Corollary 6.2) with tori. These groups are virtually RFRS, so since
2026-12-16 the statement is also a case of `virtually-rfrs-pd3-groups-are-3-manifold-groups`, which has a different proof. That the manifold is virtually fibred is then Agol's theorem on RFRS groups (arXiv:0707.4522).

**What is known and what is added.** For hyperbolic `G` the statement is due to Markovic, Haissinsky and Agol. The parts of the proof are published. That vertex groups are
convex cocompact when edge groups are is due to E. Fioravanti (*R-trees and accessibility over arc-stabilisers*, arXiv:2603.11116, Proposition 4.1); the route gives a
short direct proof. Added here: putting the parts together. We found no source that states the theorem
(searches of 2026-12-16, not exhaustive). The work started from a sketch by the agent `ga-l2`, which used Dehn fillings and L2-Betti numbers.

**Status.** Proved in `virtually-special-pd3-groups-are-3-manifold-groups-proof`.
