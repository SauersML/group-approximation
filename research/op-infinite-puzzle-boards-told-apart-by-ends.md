---
rg: 2
id: op-infinite-puzzle-boards-told-apart-by-ends
kind: claim
title: Apart from lines and boards whose only way to infinity is a corridor, two infinite sliding puzzles have isomorphic groups exactly if their boards have the same ends and the same corridors
distinct_from:
  op-infinite-sliding-puzzles-reach-what-ends-allow: that says which rearrangements can be reached on a given board; this says when the groups of two different boards are isomorphic.
---

**In plain words.** The sliding puzzle on a full infinite board has a group: all rearrangements that can be reached. How much of the board can one see in this group? Exactly the ways to infinity, and which of them are corridors. Nothing else: the infinite chessboard and the cubic lattice in space have the same group. (Three simple kinds of boards are exceptions: a ray, a line, and a finite board with one corridor.)

Pictures: [notes/sliding-puzzles](../notes/sliding-puzzles/README.md).

## Statement

Boards, plays, the group `G(Γ)`, ends and bare ends are defined in op-infinite-sliding-puzzles-reach-what-ends-allow. For a board `Γ` let `E(Γ)` be its space of ends and `R(Γ) ⊆ E(Γ)` the set of bare ends. (A neighbourhood of an end consists of the ends in one component of the complement of a finite set of vertices. The space `E(Γ)` is compact, metrizable and totally disconnected, and bare ends are isolated points.) A board is *ordinary* if it is not a line and if it does not have a bare end as its only end.

1. For ordinary boards `Γ` and `Γ'` the groups `G(Γ)` and `G(Γ')` are isomorphic if and only if there is a homeomorphism `E(Γ) → E(Γ')` that maps `R(Γ)` onto `R(Γ')`.
2. The pairs `(E(Γ), R(Γ))` of ordinary boards are, up to homeomorphism, exactly the pairs `(E, R)` where `E` is a nonempty compact metrizable totally disconnected space and `R` is a set of isolated points of `E`, except the pair where `E = R` is one point.
3. The groups of the other boards are the finite symmetric groups and `Z`. They are not isomorphic to groups of ordinary boards.

## Examples

- **One end that is not bare:** always the group of all permutations of a countable set. Chessboard, honeycomb, cubic lattice, comb.
- **`n ≥ 2` ends, all bare:** Houghton's group `H_n`.
- **Two ends, none, one or both of them bare:** three different groups.
- **The binary tree:** the space of ends is a Cantor set, and there are no bare ends. Every board whose space of ends is a Cantor set has the same group, for example the Cayley graphs of finitely generated nonabelian free groups with finite generating sets.

## Idea

If the ends of two boards correspond to each other, one can match the vertices such that vertices near an end go to vertices near the corresponding end, and corridors go to corridors. Conversely, the group knows the board as a set, because its smallest nontrivial normal subgroup consists of the even permutations that move finitely many tiles. A set `A` of vertices is *almost fixed* if every rearrangement moves only finitely many tiles into `A` or out of it. These sets, up to finite sets, are exactly the open and closed subsets of the space of ends.

## What is new and what is only well told

New, as far as we know, is the statement: what the group of an infinite sliding puzzle knows about its board. The tools are known:

- The almost fixed sets are called *commensurated* in the literature. Their algebra modulo finite sets is the usual way to define the ends of a set with a group action, see Y. Cornulier, *Near actions*, arXiv:1901.05065, Section 1.F. In this language our Step 2 says: the ends of `V` as a set on which `G(Γ)` acts are the ends of the board.
- Without corridors, Step 1 is a theorem of A. Pełczyński (*A remark on spaces 2^X for zero-dimensional X*, Bull. Acad. Polon. Sci. 13 (1965) 85–89): two metrizable compactifications of a countable discrete set with homeomorphic remainders are homeomorphic. We know it only through later papers.
- T. Tsankov, *Compactifications of N and Polishable subgroups of S_∞*, Fund. Math. 189 (2006) 269–284, studies the groups of all permutations that extend to a given compactification. Without corridors our groups are the subgroups that fix every point of the remainder. We saw the abstract only.
- That a group of permutations which contains all even finite ones determines its set is classical; for Houghton's groups see J. Burillo, S. Cleary and C. Röver, arXiv:1403.0026.

## Priority

Searched on 2026-12-16 together with op-infinite-sliding-puzzles-reach-what-ends-allow, with the same limits. We found no earlier statement about puzzles.
