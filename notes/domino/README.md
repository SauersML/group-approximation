# The missing domino

![Long before, in the middle, and long after](journey.svg)

## For readers from school

The infinite chessboard is covered with dominoes, without gaps. One free square comes in from infinity. A domino next to it slides or turns into it, and now another square is free. So the free square wanders about, and in the end it disappears to infinity again. Which floor does it leave behind?

**Any floor you like.** You choose the floor before and the floor afterwards. One free square is enough, and it has to pass only once. No square of the board is disturbed more than finitely many times.

How can that be? The free square works from the outside to the inside and then from the inside to the outside. Imagine that you watch only the middle of the board. For a long time nothing happens there: the old floor lies in peace. But far away everything has been changed already, into plain columns of dominoes. The columns come nearer, until at some moment there is nothing but columns. Then the new floor begins to grow in the middle, and after some time nothing changes there any more.

The journey has no first step. That sounds strange, but it is the same with the whole numbers: …, −3, −2, −1, 0, 1, 2, 3, … also have no first one.

**What if there must be a first step?** Then it depends on the floor. Look for two dominoes that lie side by side and form a square. We assume that the floor repeats itself, like a wallpaper. If there is such a square somewhere, the free square can still make every other floor. If there is none, the floor is *frozen*. Then the free square can choose its way at each step, but it can never go round in a circle. It draws one endless line, or it goes back on its own way, and in the end at most this one line has changed.

![A frozen floor before and after](frozen.svg)

The colours in the pictures show in which direction a domino lies, seen from its white square of the chessboard: right, left, up or down. In a frozen floor there are only two colours, and they form staircases.

**In space** the same is true for bricks of size 2×1×1: one free cube is enough to turn every stack of bricks that fills the space into every other. On boards that look like a tree it is quite different: there one passage changes at most one line.

**In an endless corridor** infinity has a memory, and it remembers one number. Cut the corridor across, wherever you like, and look at the squares just left of the cut. Count the white ones whose domino is cut and the black ones whose domino is not cut. You get the same number for every cut. In a corridor with 5 rows it is one of 0, 1, 2, 3, 4, 5. A free square that passes changes it by 1, or not at all. If one floor has the number 1 and another one the number 4, exactly 3 passages are needed to turn the first into the second.

![A free square on its way through a corridor](strip.svg)

Try it with the picture: count at the dashed lines, and then at a line of your own.

**How often is a square disturbed?** Not often. For every task that is possible at all there is a thrifty way in which no square of the plane is touched by more than 32 moves. The free square uses an old trick for mazes: walk only into places where you have not been yet, and if there is none next to you, go back on your own trail. When it goes back, every domino on the trail returns to its old place. So it can look at everything and change only what shall be changed.

![A long random journey, and a thrifty one with the same result](thrift.svg)

The picture shows a finite board of 21 × 21 squares.

**You can also play with it:** open [play.html](play.html) in a browser and lead the free square yourself. Whatever you do, it still makes a heart from your floor, in at most 360 moves.

## The theorems

- [One free square turns every domino floor into every other](../../research/op-one-free-square-makes-every-domino-floor.md), with [proof](../../research/op-one-free-square-makes-every-domino-floor-proof.md)
- [Frozen floors keep all but one line](../../research/op-frozen-domino-floors-keep-all-but-one-line.md), with [proof](../../research/op-frozen-domino-floors-keep-all-but-one-line-proof.md)
- [Domino floors of a strip carry one number](../../research/op-domino-floors-of-a-strip-carry-one-number.md), with [proof](../../research/op-domino-floors-of-a-strip-carry-one-number-proof.md)
- [One free square need disturb no square often](../../research/op-one-hole-need-disturb-no-cell-often.md), with [proof](../../research/op-one-hole-need-disturb-no-cell-often-proof.md)

See also [sliding puzzles on infinite boards](../sliding-puzzles/README.md) and [infinite crowds](../crowd/README.md).
