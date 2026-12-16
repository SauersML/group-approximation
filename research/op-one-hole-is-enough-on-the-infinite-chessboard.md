---
rg: 2
id: op-one-hole-is-enough-on-the-infinite-chessboard
kind: claim
title: On the full infinite chessboard one single hole that comes in from infinity and leaves again can produce every rearrangement of the tiles
distinct_from:
  op-infinite-sliding-puzzles-reach-what-ends-allow: that allows infinitely many holes at the same time; this says how many holes are needed if they come one after the other.
---

**In plain words.** The infinite chessboard is full. One hole comes in from infinity, walks around, and leaves to infinity. It visits every square only finitely often. When it has gone, the tiles can stand in any order you like: you name the order before, all infinitely many tiles of it, and there is a walk of the hole that produces it. On boards with several ways to infinity more holes may be needed, and for a large class of boards we can say exactly how many.

![One hole puts one square ring after the other in order](../notes/sliding-puzzles/onehole.svg)

A simulation on a window of 23 × 23 squares. Only the colours are put in order here; the theorem puts every single tile in its place. The moves are counted from the first picture on.

## Definitions

Boards, plays, the group `G(Γ)`, ends and bare ends are defined in op-infinite-sliding-puzzles-reach-what-ends-allow. A *passage* is a play with exactly one hole that comes only once: the hole follows a walk `…, h(−1), h(0), h(1), …` along edges of `Γ`, infinite in both directions, that visits every vertex only finitely often, and when the hole goes from `h(i)` to `h(i+1)`, the tile at `h(i+1)` moves to `h(i)`. For `i → −∞` the hole comes from one end of `Γ`, for `i → ∞` it goes to an end, which may be the same.

We call a board *solid* if it is 2-connected, has only finitely many ends, and if there are finite sets `∅ = S_0 ⊆ S_1 ⊆ …` with union `V` such that every component of every `Γ ∖ S_n` is infinite and 2-connected. The chessboard, the honeycomb, the lattices `Z^d` for `d ≥ 2` and the ladder are solid. No end of a solid board is bare, because otherwise some component of some `Γ ∖ S_n` would be a ray, and a ray is not 2-connected.

For `π ∈ G(Γ)` and an end `e` of a solid board let `φ_e(π)` be the number of tiles that `π` brings out of a neighbourhood `C` of `e`, minus the number of tiles that it brings into `C`. Here `C` is a component of the complement of a finite set such that `e` is the only end in it; the number does not depend on `C`, because two such neighbourhoods differ by finitely many vertices, and as many tiles leave a finite set as enter it. `V` consists of a finite set and one neighbourhood for each end, so the sum of all `φ_e(π)` is 0. We say that `π` *disturbs* `e` if `π` moves infinitely many tiles in every neighbourhood of `e`.

## Statement

**Theorem 1.** Let `Γ` be a solid board with one end. Then every permutation of `V` is the result of one single passage.

**Theorem 2.** Let `Γ` be a solid board and `1 ≠ π ∈ G(Γ)`. The smallest number of passages which one after the other have the result `π` is

    max( 1, ½ Σ_e |φ_e(π)| + z(π) ),

where `z(π)` is the number of ends `e` with `φ_e(π) = 0` that `π` disturbs.

## Examples

- **Chessboard:** one hole, one passage, for every rearrangement, for example for the reflection of the whole board, and also for the exchange of two neighbouring tiles. If the board has one hole from the beginning, only finitely many moves are allowed, and the hole must come back to its place, this exchange is impossible, because it is odd.
- **Ladder:** if the tiles of the upper row move one step to the right and the lower row stays, one passage is enough. If both rows move one step to the right, two tiles pass the middle, and two passages are needed. If the order is changed infinitely often on both sides, but no tile changes sides, then two passages are needed and enough: one hole that comes from the left and goes back to the left, and one on the right. One hole cannot do both: if it goes back to the side from which it came, it makes only finitely many moves on the other side, because it walks through the middle only finitely often; and if it leaves on the other side, at least one tile changes sides.
- **Trees and stars** are not solid. There a passage from one end to another only shifts the tiles on the line between these two ends by one step, and a passage that goes back to the end from which it came changes nothing. So one passage is not enough for most rearrangements. On the star of three corridors finitely many passages one after the other still give the whole group `H_3`; for example, four of them exchange two tiles (op-infinite-puzzle-groups-houghton-or-huge).

## Idea

The hole comes in on a straight way. Then it puts the right tiles on a small square in the middle, and goes away from this square for ever. Next it puts the right tiles on the ring around the square, and so on. For each ring it has to fetch finitely many tiles, wherever they are. By Wilson's theorem it can do this up to one exchange of two tiles, and this error is moved to a ring farther out, again and again. After infinitely many steps every tile is at its place, and the error is nowhere.

In this way some cells may be touched very often. For which orders a bounded number of touches at each cell is enough is answered in op-few-touches-means-bounded-traffic: exactly for those for which the tiles can walk to their places with bounded traffic.

## Priority

Searched on 2026-12-16 together with the other pages on infinite sliding puzzles: the web, for sliding puzzles on infinite boards with infinitely many moves. We found nothing on this question. MathSciNet was not checked.
