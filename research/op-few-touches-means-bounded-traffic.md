---
rg: 2
id: op-few-touches-means-bounded-traffic
kind: claim
title: One hole can rearrange the infinite sliding puzzle with a bounded number of touches at each square exactly if the tiles can walk to their places with bounded traffic
distinct_from:
  op-one-hole-is-enough-on-the-infinite-chessboard: that shows that one hole can make every rearrangement, with finitely many touches at each square; this asks for which rearrangements the number of touches can be bounded by one constant for all squares.
  op-one-hole-need-disturb-no-cell-often: that is about dominoes, where a constant is always enough; for numbered tiles this is false, and the claim says for which rearrangements it is true.
---

**Status: expected, not proved here. Filed on 2026-12-16 before the proof was written. There is a plan for a proof, which nobody has read yet.**

**In plain words.** The infinite chessboard is full of numbered tiles. One hole comes in from infinity, passes once, and leaves. It can bring the tiles into any order. But how often must it touch the same square? For some orders there is no bound. We expect a simple rule. Imagine that the tiles could walk freely, each on a path of its own to its new place. If the paths can be chosen such that no square lies on more than `m` of them, for some number `m`, then one hole can do the work with a bounded number of touches at each square. Otherwise it cannot.

## Expected statement

Let `d ≥ 2` and let `π` be a permutation of `Z^d`. We say that `π` has *bounded traffic* if there are a number `m` and for each cell `x` a path from `x` to `π(x)` such that every cell lies on at most `m` of these paths.

**Expected theorem.** There is a passage of one hole with the result `π` that touches no cell more than `n` times, for some `n`, if and only if `π` has bounded traffic. The smallest possible `n` and the smallest possible `m` differ at most by a factor that depends only on `d`.

## Examples

- *Every tile moves a bounded distance.* Then the traffic is bounded. So one hole should be able to move the whole plane one step to the right with few touches at each square. No finite number of rounds of swaps between neighbours can do this (op-crowds-on-lines-planes-trees-and-products).
- *Bounded distance is not necessary.* Exchange the tiles at `(4^k, 0)` and `(2 · 4^k, 0)` for all `k ≥ 1` and leave all others in place. The distances are not bounded, but the straight paths of different pairs are disjoint, so each cell lies on at most 2 paths.
- *A quarter turn of the plane does not have bounded traffic.* Of the tiles in a large square around the centre most have to walk a distance that is comparable to the side of the square.

## What is known

For finite boards D. Ratner and M. Warmuth (*The (n²−1)-puzzle and related relocation problems*, J. Symbolic Comput. 10 (1990) 111–137, Section 5) sketch an algorithm that is optimal up to a constant factor in the total number of moves. The hole walks along a spanning tree, carries tiles around the cycles of the permutation, and restores the rest on its way back. The plan for the proof uses the same idea. We found no earlier statement on the number of touches at each cell or on infinite boards. Searched on 2026-12-16 on the web; MathSciNet was not checked.
