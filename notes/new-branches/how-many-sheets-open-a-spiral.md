# How many sheets open a spiral?

Draw a loop on a sphere with a few holes. It crosses itself, and because of the holes you cannot pull it free. But you may take several copies of the sphere, cut them open, and glue them to each other crosswise, like the floors of a car park. On such a covering the loop runs from floor to floor, and two pieces that crossed can now pass on different floors. Peter Scott proved in 1978 that every loop on every surface comes apart in this way, if there are enough floors. How many does it take?

![A spiral comes apart on two floors](how-many-sheets-open-a-spiral.svg)

## A spiral with a hole in every ring needs two floors, however many turns it has

One might expect that a longer spiral needs more floors. It does not. Two are enough for a million turns.

**Count corners.** The loop cuts the surface into regions. At each crossing there are four corners. Two of them can belong to the same region; then count both.

> A loop comes apart on two floors if every region without a hole has an even number of corners. If the loop is drawn with as few crossings as possible, this is also necessary.

*Why.* At a crossing the two strands must be on different floors. On a sphere every region is a disc, perhaps with holes. Walk around a region without a hole. At each corner you step from one strand to the other, so you change floors. When you are back you must be on the floor where you started, so the number of corners is even. A region with a hole asks for nothing: a walk around a hole may end on another floor. If all these conditions hold, the two floors can be glued together.

## What empty rings cost

In a spiral with at least three turns the rings in the middle have four corners. They are free. The ring next to the outside and the ring next to the centre have three. That is where the cost comes from:

> Let a spiral have `m` turns, holes outside and in the centre, and at least one more hole in between. Count the turns between the outside and the first ring with a hole, and the turns between the last ring with a hole and the centre. The larger of these two numbers plus one is the exact number of floors.

| Holes in a spiral with `m` turns | Floors |
|---|---|
| in every ring | 2 |
| outside, in the first ring, in the last ring, in the centre | 2 |
| outside, in the first ring, in the centre | `m` |
| only outside and in the centre | `m` |

## A part can be harder than the whole

Take a spiral with `m` turns, at least four, and holes only outside, in the first ring, in the last ring and in the centre. It opens on two floors. Now follow only its first `m-1` turns and go back to the start. This loop is a part of the big one, and it needs `m-1` floors.

This answers a question of Max Neumann-Coto and Macarena Covadonga Robles Arenas ([arXiv:1712.06671v2](https://arxiv.org/abs/1712.06671v2), introduction): can a part of a loop need more floors than the loop? Yes, and there is no limit to how many more.

## Exact statements

[loop-opens-in-two-sheets-iff-empty-regions-are-even](../../research/loop-opens-in-two-sheets-iff-empty-regions-are-even.md), with a [proof](../../research/loop-opens-in-two-sheets-iff-empty-regions-are-even-proof.md) that uses permutations, first homology and geodesics in the hyperbolic plane. There are also a bound for loops on a sphere with holes in terms of how deep the regions without a hole lie, and a family on closed surfaces. The formula for spirals was compared with a computer search in 103 small cases (up to 7 turns and 6 holes), without a difference.

## Open

1. **One more floor for each empty region?** On a sphere with holes, is the number of floors at most 2 plus the number of regions without a hole? It is known that it is at most the number of crossings plus 1. The new bound would be better as soon as more than three regions have holes. A computer search on the sphere with four holes, through 10338 loops with the four holes in four different regions, found no counterexample.
2. **Is three hard?** Whether two floors are enough is a count of corners. For three floors we know only a search through all ways to glue. Is there a quick test, or is the question as hard as colouring a map with three colours?
3. **A typical loop.** Take a long random loop on a sphere with three holes. How many floors does it need, compared with its length? The upper bounds are linear in the length of the word.
4. **Closed surfaces.** There the way to glue must respect one more equation. How many floors can this cost?

## Who could use it

People who study curves on surfaces: the corner count decides the first case by eye. Teachers: the picture explains what a covering is good for, with scissors and two sheets of paper.

## What was known

That a finite number of floors is enough is Scott's theorem (*Subgroups of surface groups are almost geometric*, 1978). On a sphere with holes the number of crossings plus 1 is always enough (Neumann-Coto and Robles Arenas, Proposition 8 and Theorem 2). For surfaces without holes that run out to infinity (cusps), an upper bound that is linear in the length of a geodesic is due to Patel; with such holes there is none (Gaster, Theorem 4). In general, upper bounds that are linear in the number of crossings are due to Aougab, Gaster, Patel and Sapir ([arXiv:1603.06303v1](https://arxiv.org/abs/1603.06303v1)) and to Neumann-Coto and Robles Arenas. Gaster ([arXiv:1501.00295](https://arxiv.org/abs/1501.00295)) found loops that need one floor more than they have crossings. They are the spirals in the third row of the table. That two floors are enough for some loops with many crossings was known too (Neumann-Coto and Robles Arenas, and Das and Kabiraj, [arXiv:2404.07627v3](https://arxiv.org/abs/2404.07627v3)). Lower bounds from group theory are in Gupta and Kapovich ([arXiv:1411.5523](https://arxiv.org/abs/1411.5523)). Neumann-Coto and Robles Arenas conjecture a bound of less than twice the number of times that the loop crosses a fundamental region (page 13); we do not settle it. On a sphere with holes it follows from their Proposition 8. In a few web searches on 16 December 2026 we found neither the corner count nor the formula for spirals. We read some of these papers only in part, so this is not a claim of priority.

**Status.** Proved in this project in December 2026 and read by one AI referee. No human expert has checked it.
