# One bit over amenable torsion groups: notes on four roads

**Status: UNREAD NOTES, NOT PROOFS. Every road below has named gaps, and no step has been checked by anybody but the author.** They belong to the open claim `every-infinite-homogeneous-world-computes-despite-noise`. What is firm: the case of the line, `a-line-can-keep-one-bit-in-noise-gacs` (P. Gács 1986), and the groups that are not amenable, `non-amenable-groups-keep-every-pattern-in-noise`.

**The task.** `G` is infinite, finitely generated, amenable, and every element has finite order. Find a cellular automaton over `G` that keeps one bit under all small noise that is independent in space and time. The plan is to let a path through `G` carry the automaton of the line. The path is part of the starting pattern. Failures erase it, so it has to be drawn again from memory. Write `h(B)` for the number of letters, per step, that are needed to describe a piece of the path of length `B`.

## Road 1. Cheap paths
Every block of the path stores the course of itself and of its two neighbours, in compressed form.
- *Memory.* A block of level `k + 1` cuts its memory into shares and gives one to each of its blocks of level `k`, coded so that a bounded number of lost or wrong shares can be corrected. Then the price per place is about the sum of `h(B_k)` over the levels, and no factor per level is lost. So a path with a finite sum is needed.
- *Overlap.* The path need not be injective. If every place is visited at most `M` times, give it `M` layers.
- *Walks around trees.* Exact tilings of `G` with entropy zero, where each level merges whole tiles of the level before, are in print (T. Downarowicz, D. Huczek, G. Zhang, https://arxiv.org/abs/1502.02413, Theorem 5.2, seen in excerpts). Take a spanning tree that is a tree inside every tile, and walk around it.
- *Gaps.* (1) The walk may cross a tile many times quickly, and then a step is not cheap. (2) Tiles have to be connected. (3) One needs a rate for the number of shapes, not only entropy zero. (4) There are amenable groups whose Følner function grows faster than any given function, and there the sum may diverge.

## Road 2. Expansion between flat scales
If good Følner sets of the sizes `T_k` and `T_(k+1)` are very far apart, all finite sets of sizes in between have a large boundary. In this range the group behaves as if it were not amenable, and the proof for those groups uses expansion only for finite sets of wrong cells. So one level could bridge the whole range.
- *Gaps.* (1) Here the cells are tiles, and messages pass through other tiles, which may be destroyed. (2) A set of tiles has many neighbouring places, but they may lie in few neighbouring tiles; so expansion on the graph of tiles may be much worse. (3) A destroyed tile has no walls, and two neighbours can disagree about its shape.
- *If roads 1 and 2 both worked,* slow ranges of the Følner function would be handled by the first and fast ranges by the second, and every infinite finitely generated amenable group would keep one bit.

## Road 3. No empty space
In road 1 one path runs through `G` and the rest is blank. False pieces of path grow in the blank space, and they are many. Instead let every place lie on a true path: by B. Seward (*Burnside's problem, spanning trees and tilings*, Geom. Topol. 18, 2014) every infinite finitely generated group is a disjoint union of lines that move by bounded steps. An order on a living cell has no effect, so a false piece can grow only into holes of true lines.
- *The danger.* False cells in a large hole of one line stand beside true cells of others, and take each place that becomes empty there by a single failure.
- *Refusal.* A blank place accepts an order only if no other living neighbour claims the place for its own path; between two claims the one that is supported from both sides wins. A true line has living cells on both sides of a small hole, a false front only on one side. So short holes are closed by their own line.
- *Gaps.* (1) At the ends of large holes the true side is one-sided as well. (2) Both sides of a hole have to know that they belong together, which needs the memory of road 1. (3) "Hole" and "two-sided" have to be stated for blocks of every level.

## Road 4. The other sign
A proof that some such group cannot keep a bit would be as good. Nothing is known to us in this direction beyond monotone rules with two states (`memory-by-monotone-rules-needs-two-crossing-orders`).

## What the work on the line taught
- Every doubt should end in "nobody" or in death. All earlier versions of the proof for the line failed where a cell went on with a guess.
- A false piece must die by itself in bounded time, whatever its cells contain.
- A statement about why some space is hard has to be tested on a space where it is easy. Several of our short arguments about lines were true in the plane as well, and so said nothing.
