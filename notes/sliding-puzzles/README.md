# Sliding puzzles without end

![One hole passes through a star with three corridors](star.svg)

## For readers from school

The fifteen puzzle has 15 numbered tiles and one hole. A tile next to the hole can slide into it. Now take a board without end, put a tile on every square, and leave no hole. Can anything move?

Yes. Think of Hilbert's hotel, which is full and still finds a room: every guest moves one room further. In an infinite row every tile moves one step outwards, and of two tiles the one farther out always moves first: tile 1 after 1/2 minute, tile 2 after 1/3 minute, tile 3 after 1/4 minute, and so on. No tile is the very first to move, but after half a minute all have moved, and the first square is empty. A hole has come in from infinity. It can walk around, and it can leave again to infinity, and then the board is full again, but the tiles stand in a new order. Many holes may do this, even infinitely many. There are two rules: every square is used only finitely often, and every tile moves only finitely often.

Which orders can be reached?

- On the infinite chessboard: **every order whatsoever.** In the finite puzzle, with the hole back at its place, half of all orders are impossible. Here several holes can come in at once, and if two holes change places, nobody sees it. Even one single hole is enough, if it may make infinitely many moves: it finishes one square ring after the other, and if two tiles are left in the wrong order, it pushes this mistake farther and farther out, until it is nowhere.
- On an infinite ladder, infinitely many tiles cannot change from the left side to the right side, because all of them would have to use the same few squares in the middle. This is the only obstacle.
- In a corridor, where the squares form a single row, tiles cannot pass each other. If three corridors meet in one square, tiles can be exchanged there, but far out in each corridor the old order remains, only shifted. The possible orders form a famous group, found by Houghton in 1978 for quite different reasons.
- On a line that is infinite in both directions one can only shift. In a row that begins somewhere and never ends nothing can change at all. On a square with one corridor there are only 6 orders.

Apart from a row that is infinite on one or both sides, and finite boards with one corridor, the possible orders depend only on the ways to infinity, and on which of them are corridors. And if somebody tells you only how the orders are combined with each other, but not what the board looks like, you can find out exactly this: how many ways to infinity there are, how they lie together, and which are corridors.

## Six boards

![Six infinite boards and what can be reached on them](boards.svg)

## One hole is enough

![One hole puts one square ring after the other in order](onehole.svg)

On the infinite chessboard one single hole is enough for every order. On boards with several ways to infinity more may be needed. The picture is a simulation on a window of 23 × 23 squares. Only the colours are put in order here; the theorem puts every single tile in its place. The moves are counted from the first picture on.

You can also play with it: open [onehole.html](onehole.html) in a browser and slide the hole yourself. Whatever you do, it still finishes the heart.

## How often must the hole come back?

![Three rearrangements and their traffic](traffic.svg)

One hole can make every order. But how often must it come back to the same square? Imagine that the tiles could walk freely to their new places, also through each other. Count how many of them walk over each square. If the paths can be chosen such that this traffic stays below some number everywhere, then the hole can do its work with a bounded number of visits to each square. If not, then not.

So one hole can move the whole plane one step to the right with few visits everywhere. It can also exchange pairs of tiles that lie farther and farther apart. But for a quarter turn of the whole plane no number of visits is enough for all squares.

## Tame or wild

![Three corridors give a tame group, one open field gives a wild one](alternative.svg)

If all ways to infinity are corridors, the possible orders form a small, well understood group: one of Houghton's groups or a still simpler one. A single way to infinity that is not a corridor is enough to make the group huge. There is nothing in between.

## The theorems

- [What can be reached](../../research/op-infinite-sliding-puzzles-reach-what-ends-allow.md), with [proof](../../research/op-infinite-sliding-puzzles-reach-what-ends-allow-proof.md)
- [What the group knows about the board](../../research/op-infinite-puzzle-boards-told-apart-by-ends.md), with [proof](../../research/op-infinite-puzzle-boards-told-apart-by-ends-proof.md)
- [Tame or wild](../../research/op-infinite-puzzle-groups-houghton-or-huge.md), with [proof](../../research/op-infinite-puzzle-groups-houghton-or-huge-proof.md)
- [One hole is enough on the infinite chessboard](../../research/op-one-hole-is-enough-on-the-infinite-chessboard.md), with [proof](../../research/op-one-hole-is-enough-on-the-infinite-chessboard-proof.md)
- [Few touches mean bounded traffic](../../research/op-few-touches-means-bounded-traffic.md), with [proof](../../research/op-few-touches-means-bounded-traffic-proof.md) and a [program](../../research/artifacts/op-few-touches-means-bounded-traffic-check.py) that tests the construction on finite windows of the plane
