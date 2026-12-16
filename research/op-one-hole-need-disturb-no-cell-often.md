---
rg: 2
id: op-one-hole-need-disturb-no-cell-often
kind: claim
title: If a free square can turn one domino floor into another at all, it can do so in such a way that no square of the plane is touched more than 32 times
distinct_from:
  op-one-free-square-makes-every-domino-floor: that shows that one passage can turn every floor of the plane into every other, with finitely many touches at each square; this bounds the number of touches at each cell by 8 times the number of its neighbours, on every board, so by 32 in the plane, and so answers the first open question there.
  op-domino-floors-of-a-strip-carry-one-number: that counts how many passages are needed on strips, with a constant that may depend on the width; this shows that for each single passage 32 is enough, whatever the width.
---

**In plain words.** The infinite chessboard is covered with dominoes. One free square comes in from infinity, wanders about while dominoes slide or turn into it, and disappears to infinity again. We know that it can turn every floor into every other in this way, and that each square of the board is disturbed only finitely often. But how often? Does a complicated change need more and more visits to the same squares?

No. There is a thrifty way for every task: no square is touched by more than 32 moves, whatever the two floors are. The same is true on every board, also on corridors, in space and on boards that look like trees: whatever one free square can do there at all, it can do in a thrifty way. Only the number 32 depends on how many neighbours a square has.

The reason is an old trick for mazes. Walk only into places where you have not been yet, and if there is no such place next to you, go back on your own trail. In a maze of dominoes this has a pleasant effect: when the free square goes back on its own trail, every domino on the trail returns to its old place. So the free square can look at everything and change only what shall be changed.

![A long random journey, and a thrifty one with the same result](../notes/domino/thrift.svg)

The picture shows a finite board of 21 × 21 squares.

## Definitions

A *board* is a connected graph `G` with white and black vertices, called cells, in which every edge joins a white cell to a black one and every cell `v` has a finite number `deg(v)` of neighbours. *Floor*, *floor with a hole*, *move*, *journey* and *passage* are defined as in op-one-free-square-makes-every-domino-floor and op-frozen-domino-floors-keep-all-but-one-line. The hole is white; for a black hole exchange the words white and black. A move from `s` through `t` to `s'` *touches* the cells `s`, `t` and `s'`, and no others.

## Statement

**Theorem 1 (finitely many moves).** Let finitely many moves lead from a floor with a hole `N` to a floor with a hole `N'`. Let `V` be the set of the white cells that are touched, together with the first place of the hole. Then at most `2(|V| − 1)` moves lead from `N` to `N'` that touch only cells which were touched before, each white cell `v` at most `2 deg(v)` times and each black cell at most twice.

**Theorem 2 (from infinity to infinity).** Let `M` and `M'` be floors of a board. If there is a passage from `M` to `M'`, then there is one that touches each white cell `v` at most `8 deg(v)` times and each black cell at most 8 times. If there is a journey from a floor with a hole `N` to `M'`, then there is one that touches each white cell `v` at most `4 deg(v)` times and each black cell at most 4 times.

**Corollary.**

1. Any two floors of `Z^d`, `d ≥ 2`, are joined by a passage that touches no white cell more than `16d` times and no black cell more than 8 times. In the plane these numbers are 32 and 8.
2. In a strip of any finite width each of the passages that are counted in op-domino-floors-of-a-strip-carry-one-number can be chosen in such a way that no cell is touched more than 32 times. This does not depend on the width.

**Theorem 3 (the degree matters).** For every `D ≥ 3` there are a board in which every cell has at most `D` neighbours, and two floors `M`, `M'` that are joined by a passage, such that in every passage from `M` to `M'` some cell is touched at least `2D − 2` times.

## What is new and what is known

*Known.* For finite graphs, also for those that are not bipartite, O. Aichholzer and others (*Flipping odd matchings in geometric and combinatorial settings*, arXiv:2508.18457, accepted for Graph Drawing 2025, Theorem 10) show that a number of moves which is linear in the number of vertices is always enough, if one matching can be turned into the other at all. They too send the hole on a depth-first tour that exchanges the cycles when it meets them and restores everything else. Theorem 1 is a version of this for boards with two colours, where the proof is shorter and one can count the touches at each cell. Depth-first search in a maze goes back to C. P. Trémaux in the 19th century.

*New, as far as we know:* the bound at each single cell, and Theorems 2 and 3 for infinite boards. We found no earlier statement.

## Who can use it

- *Infinite boards.* Theorem 2 needs nothing but a passage. So whoever finds a passage by any argument, for example with a limit or with compactness, gets a thrifty one without further work.
- *An answer to an open question.* On the page on the plane we asked between which floors there is a passage that touches every cell at most `n` times, for some `n`. The answer is: between all of them, in the plane already with `n = 32`, in `Z^d` with `n = 16d`. For smaller `n` we do not know it.

## Open questions

1. What is the smallest number that can stand in place of 32 in the plane?
2. Is there a similar theorem for boards that are not bipartite? For finite graphs the linear bound of the paper above is true there too.
3. For sliding puzzles with numbered tiles going back on the own trail also restores everything. But the change that is wanted is a permutation of the tiles, and it does not split into disjoint round trips that the free square makes once each. How often must a cell be touched there? *Answered in op-few-touches-means-bounded-traffic: up to a constant factor as often as the traffic demands, if all tiles walk to their places on the best paths. For some permutations no bound is enough.*

## Priority

Searched on 2026-12-16 on the web: reconfiguration of matchings that leave out one vertex, diameter of flip graphs, sliding-block puzzles with turning, and the searches of op-one-free-square-makes-every-domino-floor. MathSciNet was not checked.
