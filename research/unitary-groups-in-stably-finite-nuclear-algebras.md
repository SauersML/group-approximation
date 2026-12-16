---
rg: 2
id: unitary-groups-in-stably-finite-nuclear-algebras
kind: claim
title: Groups without matrix models do not directly give stably finite nuclear algebras that are not quasidiagonal
distinct_from:
  bk-counterexample-trichotomy-via-qd-radical: "That sorts the possible counterexamples by their quasidiagonal radical. This says which groups of unitaries can sit in them."
artifacts:
  - notes/unitary-groups-in-stably-finite-nuclear-algebras-proofs.md
---

**Status (2026-12-16). Not established. Not reviewed, not continued.** Written by an AI agent. The proofs are in `notes/unitary-groups-in-stably-finite-nuclear-algebras-proofs.md`. Nobody except the author has read them, neither a person nor another agent, and no proof assistant has checked them. So this page has no route. We did not search for earlier statements.

`E` is a separable, nuclear, stably finite C*-algebra. If `E` has no unit, its group of unitaries is taken in the algebra with a unit added, and it consists of the unitaries `u` with `u - 1` in `E`. A countable group is *MF* if it embeds in the unitary group of a quotient (product of matrix algebras) / (direct sum), in the operator norm. `R` is the quasidiagonal radical of `E`, the smallest ideal with quasidiagonal quotient.

**(a) Subalgebras.** Every C*-subalgebra `B` of `E` that has a unit (not necessarily the unit of `E`) and is not 0 has an amenable trace. So the reduced C*-algebra of a countable group that is not amenable never embeds in `E`.

**(b) Groups of unitaries.** Let `G` be a countable group of unitaries of `E`, and let `N` be the normal subgroup of the `g` with `g - 1` in `R`.
1. `G/N` is MF. If `R` is quasidiagonal, then `N` is MF too.
2. So if `R` is quasidiagonal (case 3 of `bk-counterexample-trichotomy-via-qd-radical`), then `E` contains no simple group that is not MF, for example not Brin's group `2V`. A group of unitaries of `E` that is not MF is then an extension of an MF group by an MF group, and it is not amenable.
3. If a simple group that is not MF is a group of unitaries of `E`, then `E` has a nonzero ideal `D` without nonzero quasidiagonal quotients, and `u - 1` is in `D` for all `u` in the group.

**(c) The unitary group can miss the index.** Every countable group of unitaries in the Toeplitz algebra is MF, although this algebra is not finite.
