---
rg: 2
id: op-infinite-puzzle-groups-houghton-or-huge
kind: claim
title: If every way to infinity is a corridor, an infinite sliding puzzle has a finitely generated amenable group; one single open way makes it uncountable, not amenable and full of free groups
distinct_from:
  op-infinite-sliding-puzzles-reach-what-ends-allow: that says which rearrangements can be reached; this says which of the groups are finitely generated or amenable, and treats the puzzle with one hole and finitely many moves on infinite boards.
---

**In plain words.** Look at an infinite board and at its ways to infinity. If every one of them is a corridor, one square wide, then the group of the sliding puzzle is tame: it is one of Houghton's groups or a still simpler one, finitely many rearrangements generate all others, and it is amenable. If one single way to infinity is not a corridor, the group is wild: it is uncountable, it contains free groups, and it is not amenable. For boards there is nothing in between, and you can see on the board which of the two you have. (*Amenable* means roughly that one can take fair averages over the group. In a *free group* different ways to combine the generators always give different results, except that a step followed by its reverse cancels. *Uncountable* means that no list, not even an infinite one, contains all rearrangements.)

![Left: three corridors, tame. Right: one open field, wild](../notes/sliding-puzzles/alternative.svg)

## The alternative

Boards, plays, the group `G(Γ)`, ends, bare ends and corridors are defined in op-infinite-sliding-puzzles-reach-what-ends-allow. All tiles are on the board at the beginning, and holes come in from infinity.

**Theorem 1.** Let `Γ` be a board.

- *Tame.* If all ends of `Γ` are bare, then there are finitely many, say `n`, and `G(Γ)` is countable, finitely generated and amenable. For `n ≥ 2` it is Houghton's group `H_n`, except if `Γ` is a line, where it is `Z`. For `n = 1` it is a finite symmetric group.
- *Wild.* If at least one end of `Γ` is not bare, then `G(Γ)` contains the direct product of the symmetric groups of all finite degrees. So it is uncountable and not finitely generated, it contains nonabelian free groups, and it is not amenable (as a group without topology).

By a theorem of K. S. Brown (*Finiteness properties of groups*, J. Pure Appl. Algebra 44 (1987) 45–75) `H_n` is finitely presented if and only if `n ≥ 3`.

## What exactly is a corridor?

A way to infinity is a corridor (a bare end) if from some square on it is **exactly one square wide and has no side exits**: every square on it has exactly two neighbours, one before and one behind.

- What happens before that square does not matter. Finitely many side rooms, loops or wide places are allowed.
- **Two squares wide is already open.** The infinite ladder has two ways to infinity, and its group is wild.
- Even a way that is one square wide is open if it has a side room of a single square again and again, no matter how rarely, for example only at the places 1, 10, 100, 1000, …

In short: a way to infinity is open if and only if squares with three or more neighbours occur on it arbitrarily far out.

The reason is simple. In a corridor two tiles can never pass each other. A single side room is enough to exchange two tiles, and holes from infinity can bring any tiles in its neighbourhood to it. If there are infinitely many such places, one can sort independently at infinitely many of them. If there are only finitely many, far out nothing but a shift is possible.

## The finite part: one hole, finitely many moves

Let `Γ` be a connected graph without loops and multiple edges, finite or infinite, with a hole at the vertex `v_0` and tiles on all other vertices. A move slides a tile into the hole. Let `W(Γ, v_0)` be the group of all permutations of `V ∖ v_0` that finitely many moves can produce with the hole back at `v_0`.

A *block* of `Γ` is a maximal connected subgraph with at least one edge that has no cut vertex of its own. So a block is a single edge or a maximal 2-connected subgraph.

**Theorem 2.** `W(Γ, v_0)` is the direct sum of the groups `W(B, e_B)` over all blocks `B` of `Γ`, where `e_B` is the vertex of `B` that is closest to `v_0`. For a block `B` with `n` vertices the group `W(B, e_B)` is

- trivial if `B` is a single edge, and cyclic of order `n − 1` if `B` is a polygon;
- `PGL_2(5)`, acting on 6 points, if `B` is Wilson's exceptional graph with 7 vertices;
- in all other finite cases the alternating group of degree `n − 1` if `B` is bipartite, and the symmetric group of degree `n − 1` if it is not;
- if `B` is infinite, the group of all even permutations of `B ∖ e_B` that move only finitely many vertices if `B` is bipartite, and the group of all permutations that move only finitely many vertices if it is not.

So `W(Γ, v_0)` is always locally finite, hence amenable. It is finitely generated if and only if it is finite, and this is the case if and only if `Γ` has only finitely many blocks that are not single edges, and all these are finite.

## Examples

- **The star of three corridors:** tame, Houghton's group `H_3`, generated by two journeys of a single hole, which comes in from infinity through the first corridor and leaves through the second or through the third. With one hole and finitely many moves nothing can be changed, because all blocks are single edges.
- **The infinite ladder:** wild. Its group consists of all permutations for which only finitely many tiles change sides.
- **Chessboard:** wild, the group of all permutations. With one hole and finitely many moves: all even permutations that move only finitely many tiles.
- **A chain of rings that is infinite in both directions**, each ring a cycle of four squares, in which neighbouring rings have one square in common: wild. With one hole and finitely many moves: a direct sum of infinitely many cyclic groups of order 3.

## What is new and what is only well told

Theorem 2 is an easy consequence of Wilson's theorem (*Graph puzzles, homotopy, and the alternating group*, J. Combin. Theory Ser. B 16 (1974) 86–96). For finite graphs the decomposition into blocks is a special case of a result of D. Kornhauser, G. Miller and P. Spirakis (*Coordinating pebble motion on graphs, the diameter of permutation groups, and applications*, 25th IEEE Symposium on Foundations of Computer Science, 1984, 241–250, Section 2.1), who allow any number of holes; there the proof is only announced. For solvability, block by block, it is in Kornhauser's master's thesis with the same title (MIT/LCS/TR-320, 1984, Section 3.3, Theorem 3). We give a short proof for one hole, which also works for infinite graphs. Theorem 1 follows from the description of `G(Γ)` in a few lines; new, as far as we know, is the alternative itself. All properties of Houghton's groups that are used are well known.

Some of the wild groups have a name. If `Γ` has finitely many ends, say `n`, and none of them is bare, `G(Γ)` is the group of all permutations of `n` rays that fix the `n` ends. E. Bashwinger and P. DeBonis (*Property Gamma and McDuff factors from shift-similar and Houghton-like groups*, arXiv:2611.09227, Section 3.1) call it `Sym_ends(X_n)`.

The alternative is about boards, not about all groups that contain `H_n`. Between `H_n` and `Sym_ends(X_n)` there are, for `n ≥ 2`, finitely generated groups that are not amenable, for example some of the Houghton-like groups of B. Mallery and M. C. B. Zaremsky (arXiv:2202.00822, Theorems 3.28 and 5.9, Corollary 5.11). By Theorem 1 no board has such a group.

## Priority

Searched on 2026-12-16: this repository, and the web for puzzle groups of infinite graphs, finitary alternating groups and sliding tiles, and puzzles on graphs with cut vertices; both readers searched independently. We found no earlier statement for infinite boards. MathSciNet was not checked.
