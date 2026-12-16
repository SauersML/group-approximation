---
rg: 2
id: op-infinite-sliding-puzzles-reach-what-ends-allow
kind: claim
title: On a full infinite board only the ways to infinity, and the corridors among them, limit what the sliding puzzle can reach
---

**In plain words.** Take an infinite board, for example an infinite chessboard, with a numbered tile on every square and no hole at all. In a finite puzzle nothing could move. Here a hole can come in from infinity, as in Hilbert's hotel: far out every tile of an infinite row moves one step outwards. Holes may come and go, infinitely often and at many places, but every square is used only finitely often, every tile moves only finitely often, and at the end the board is full again. Which rearrangements are possible?

On the infinite chessboard: all of them. In general the only obstacles are the ways to infinity of the board. Infinitely many tiles cannot change from one way to infinity to another, and in a corridor (a row of squares without any side exits) tiles cannot pass each other.

Pictures and an explanation for readers from school: [notes/sliding-puzzles](../notes/sliding-puzzles/README.md).

## Definitions

A *board* is an infinite connected graph `Γ` in which every vertex has finitely many neighbours. `V` is its set of vertices. At time 0 there is one tile on every vertex.

A *play* describes the positions of all tiles during the time from 0 to 1.

1. Every tile moves finitely often, each time along an edge to a vertex that is empty just before the move. No move happens at time 0 or 1.
2. There is never more than one tile on a vertex, and every vertex is used by only finitely many moves. (A move uses the vertex that the tile leaves and the vertex that it enters.)
3. At time 1 there is a tile on every vertex.

Its *result* is the permutation `π` of `V` that sends the starting vertex of every tile to its last vertex. The results of all plays form a group `G(Γ)`: play one after the other, or backwards. (Backwards is allowed: when a tile leaves a vertex, this vertex is empty for a moment, because nobody can enter an occupied vertex.) The *degree* of a vertex is the number of its neighbours.

An *end* of `Γ` is a class of rays (one-sided infinite paths without repetition), where two rays are equivalent if no finite set of vertices separates their tails. An end is *bare* if it contains a ray in which all vertices, except perhaps the first one, have degree 2 in `Γ`. We call such a ray a *corridor*.

## Statement

- **(a)** If `Γ` is a single ray, only the identity is possible.
- **(b)** If `Γ` is a line, infinite in both directions, exactly the shifts are possible, and `G(Γ) ≅ Z`.
- **(c)** Suppose that `Γ` has only one end, that this end is bare, and that `Γ` is not a ray. Then `Γ` consists of a finite connected graph `F` and a corridor that starts at a vertex `c ∈ F` of degree at least 3 in `Γ`. Exactly the permutations of `F ∖ c` are possible. So `G(Γ)` is the symmetric group of degree `|F| − 1`.
- **(d)** For all other boards `G(Γ)` consists of exactly those permutations `π` of `V` for which
  - *(ends)* for every finite set `S` of vertices and every connected component `C` of `Γ ∖ S`, only finitely many tiles go from `C` to its complement or back;
  - *(corridors)* in every corridor `r_0, r_1, r_2, …` there is an integer `m` such that `π(r_i) = r_{i+m}` for all large `i`.

The condition on ends says that `π`, extended by the identity on the set of ends, is a homeomorphism of the board with its ends added.

## Examples

- The infinite chessboard, the honeycomb, the cubic lattice in space, and the *comb* (a ray with one more vertex attached to every vertex): `G(Γ)` is the group of all permutations of `V`. They have one end, and it is not bare.
- The infinite ladder: all permutations that move only finitely many tiles from the left half to the right half or back.
- A star of `n ≥ 3` corridors: `G(Γ)` is Houghton's group `H_n`, the group of all permutations of `n` rays that are translations far out on every ray. The line with one more vertex attached to it gives `H_2`.
- A square with a corridor attached to one corner: `F` has 4 vertices, so `G(Γ)` is the symmetric group of degree 3.

## Finite puzzles and this one

Wilson (*Graph puzzles, homotopy, and the alternating group*, J. Combin. Theory Ser. B 16 (1974) 86–96) treats finite 2-connected graphs with one hole. Except for polygons and one graph with 7 vertices, all rearrangements with the hole back at its place are possible if the graph is not bipartite, and exactly the even ones if it is. If on an infinite 2-connected board with one hole only finitely many moves are allowed, Wilson's theorem gives the corresponding answer: with the hole back at its place, all permutations, or all even permutations, that move only finitely many tiles. With holes from infinity parity plays no role: several holes can be on the board at once, and if two holes have changed places, nobody sees it. The graph with 7 vertices is no exception any more. The only exceptional boards are the ray, the line, and finite graphs with one corridor.

A board that starts and ends with the same finite set of holes gives an isomorphic group: first let the holes go away to infinity, one after the other, and call them back at the end.

The groups themselves are compared in op-infinite-puzzle-boards-told-apart-by-ends.

## What is new and what is only well told

Houghton's groups, ends, and Wilson's theorem are well known, and that tiles cannot pass each other in a corridor is obvious. New, as far as we know, are the question for full infinite boards with holes that come in from infinity, the complete answer (a)–(d), and the description of Houghton's groups by sliding puzzles on star-shaped boards. That Houghton's group belongs to the star in another way, as the group of all permutations of its vertices that keep all but finitely many edges and the labels of all but finitely many vertices, is known (J. Lehnert and P. Schweitzer, Bull. London Math. Soc. 39 (2007) 235–241; see Y. Cornulier, *Near actions*, arXiv:1901.05065, Example 10.B.8).

## Priority

Searched on 2026-12-16: this repository, and the web for the fifteen puzzle, Wilson's theorem, sliding tokens and pebble motion on infinite graphs, with Houghton's groups, ends and Hilbert's hotel. The referee went through the titles, not the texts, of the papers that cite Wilson in two lists. We found no earlier statement of this kind. Nearly everything is about finite boards. O. N. Feldheim and S. Sodin, arXiv:2010.01552, use a fifteen puzzle on an infinite board, but ask how likely it is to be back at the start after `n` random moves. In a similar spirit, but for another toy, infinite sequences of moves are studied in *Solving infinitary Rubik's cubes*, arXiv:2502.01650. MathSciNet was not checked.
