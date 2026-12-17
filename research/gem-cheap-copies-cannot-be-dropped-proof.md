---
rg: 2
id: gem-cheap-copies-cannot-be-dropped-proof
kind: route
title: The commutator subgroup of the full group of the Thue-Morse shift has infinitely many copies of itself inside; glueing along amenable groups adds the mirror, the movers and the switch and keeps the group sofic
target: gem-cheap-copies-cannot-be-dropped
requires:
  - derived-full-group-of-cantor-minimal-system-is-simple
  - derived-full-group-fg-iff-minimal-subshift
  - minimal-cantor-full-groups-are-amenable
  - elek-szabo-amalgams-over-amenable-subgroups-are-sofic
---
The complete proof is the section "Proof" of `gem-cheap-copies-cannot-be-dropped`. Its steps:

1. The commutator subgroup `A` of the topological full group of the Thue-Morse shift is simple, finitely generated and amenable. It contains an element of order 2, so finitely many elements of order 2 generate it.
2. The Thue-Morse substitution puts a copy of `A` on each of infinitely many disjoint clopen sets, inside `A`. These are the rooms.
3. A mirror, the movers and a switch hidden in room 0 are added by amalgamated products, as in `gem-groups-that-house-themselves`. Hypotheses (a) and (b) can be read off.
4. All groups along which something is glued are amenable. So the result is sofic, by the theorem of Elek and Szabo. A sofic group has imitations by permutation matrices, with errors on average, in which `c^` does not tend to `1`.
