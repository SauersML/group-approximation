# What an infinite crowd can do by swapping places

![Two rounds, two more rounds, and only the lowest row has moved](onerow.svg)

## For readers from school

An infinite crowd stands on a grid, one person on every point. At a signal everybody walks a few steps, at most ten, say, and afterwards again one person stands on every point. Call this a *move*.

Now the crowd shall do the same move in a different way. There are *rounds*. In each round some neighbours swap places, two by two, as many pairs at the same time as you like. (Neighbours are points that touch along a side or at a corner.) Can the crowd do every move in finitely many rounds?

**On a line: no.** Let everybody go one step to the right. Look at the gap between two points. In the move one person crosses it to the right and nobody to the left. In a swap across the gap one person goes to the right and one to the left. So after any number of rounds the balance at the gap is 0, and it should be 1. This balance is the only obstacle: if it is 0, finitely many rounds are enough.

**In the plane there is a surprise.** Let only one row go one step to the right, while everybody else stays. The balance argument seems to say no again. But four rounds are enough. First the rows 0, 2, 4, … go one step to the right and the rows 1, 3, 5, … one step to the left. That needs only two rounds of swaps between the two rows of each pair. Then the rows 1, 3, 5, … go to the right and the rows 2, 4, 6, … to the left. Now every row is back at its place, except row 0. Each row has passed on its debt to the next one, and there is no last row that would have to pay. It is Hilbert's hotel again.

**All rows together cannot do it.** To see why, give every square of the plane a height, like the heights on a map. If you step over a row that goes to the right, upwards, the height grows by 1. If only one row moves, the height is 0 below it and 1 above it. If all rows move, the height grows for ever. The rule for the whole plane: *finitely many rounds are enough exactly when the height stays between two fixed numbers.*

![Four moves in the plane and their heights](heights.svg)

**And on other networks?** There is one answer for all of them. Draw for every edge how many people cross it in one direction, minus those who cross it in the other. This is the *flow* of the move. Finitely many rounds are enough exactly when the flow can be put together from small whirls that do not pile up anywhere. On a tree there are no whirls, so every single edge must be balanced. On a network made from two branching trees, multiplied with each other like the two directions of the plane, every flow consists of small whirls. There the crowd can do every move.

## The theorems

- [Finitely many rounds are enough exactly when the flow consists of small whirls](../../research/op-crowd-moves-are-neighbour-swaps-up-to-flow.md), with [proof](../../research/op-crowd-moves-are-neighbour-swaps-up-to-flow-proof.md)
- [Lines, trees, planes and products](../../research/op-crowds-on-lines-planes-trees-and-products.md), with [proof](../../research/op-crowds-on-lines-planes-trees-and-products-proof.md)
