# Things only infinity can do

*Seven puzzles. A finite world fails at each of them, and one line says why. An infinite world succeeds. The last puzzle is the main theorem of this project. Nothing here is claimed to be new. Each part retells another page, which has the proof; only the remark on rings in part 4 is made here. Except for the hotel, the proofs were written and checked by AI agents, and no human expert has checked them. The authors of the pages have read their parts here, and their corrections are in.*

## 1. The full hotel

**The question.** Every room of a hotel has a guest, and one more guest arrives. Can everybody get a room alone, if the guests are willing to move?

![Every guest moves one room further, and room 1 is free](things-only-infinity-can-do/hotel.svg)

**Why finite fails.** Ten rooms cannot hold eleven guests, one in each.

**How infinity does it.** The rooms are 1, 2, 3, and so on without end. The guest of room 1 goes to room 2, the guest of room 2 to room 3, and so on. Everybody has a room, and room 1 is free.

This is Hilbert's hotel, about a hundred years old. More in [Section 7.1 of the book](book/07-laws-of-finiteness.md).

## 2. Bread on a street

**The question.** In the morning some houses of a street find one loaf of bread each, and the others find nothing. Neighbours may share over the fence. Can every house have exactly $1/\sqrt2 = 0.7071\dots$ of a loaf in the evening?

![Loaves that are √2 plots long, laid end to end along the street](bread-on-a-street.svg)

**Why finite fails.** Equal shares are loaves divided by houses. That is a fraction, and $1/\sqrt2$ is not.

**How infinity does it.** Imagine loaves that are $\sqrt2$ plots long, laid end to end along an endless street. A house finds a loaf if the middle of one lies on its plot, and in the evening it has what lies on its plot. Bread goes only to the house next door, and less than half a loaf crosses each fence.

Proof: [Bread on a street](bread-on-a-street.md).

## 3. The sliding puzzle

**The question.** Numbered tiles lie on a chessboard, and one square is empty. A tile next to the hole can slide into it. Can you exchange two neighbouring tiles, so that in the end everything else is as before?

![One hole puts one square ring after the other in order](sliding-puzzles/onehole.svg)

**Why finite fails.** The hole changes its colour, black or white, with each slide. So it is back home only after an even number of slides, and one exchange is odd.

**How infinity does it.** The board has no edge, and at first no square is empty. A hole comes in from infinity, puts one square ring after the other in order, and pushes the last mistake farther and farther out, until it is nowhere. Then the hole has left, too. In this way *every* order can be reached, and each tile moves only finitely often.

Proof: [One hole is enough on the infinite chessboard](../research/op-one-hole-is-enough-on-the-infinite-chessboard.md). For school: [Sliding puzzles without end](sliding-puzzles/README.md).

## 4. One row of a crowd

**The question.** A crowd stands on a grid, one person on each point. In a round, neighbours (along a side or at a corner) may swap places, two by two, as many pairs as you like. Can one row move one step to the right in four rounds, while everybody else ends where they began?

![Four rounds, and only the lowest row has moved](crowd/onerow.svg)

**Why finite fails.** In a room with walls, the last person of the row has nowhere to go. (If the rows close up to rings, each swap still makes one step to the right for one to the left, so somebody must walk nearly all the way round. With six or more places in a ring four rounds are too few for that.)

**How infinity does it.** First our row and every second row above it go right, and the rows between them go left. That takes two rounds. In two more rounds all of them go back, except our row. Each row pays the debt of the row below it, and there is no last row that would have to pay.

Proof: [Crowd moves are neighbour swaps up to flow](../research/op-crowd-moves-are-neighbour-swaps-up-to-flow.md), in the example. For school: [What an infinite crowd can do](crowd/README.md).

## 5. The network that halves

**The question.** Some places are linked to each other. Can you write a number on every place, not 0 everywhere, so that the numbers of its neighbours always add up to half of its own number?

![Left: the rule at one place. Right: whole numbers would have to be halved for ever](things-only-infinity-can-do/halves.svg)

*The numbers on the right are only an example of the halving.*

**Why finite fails.** If it worked, it would work with fractions, because the rule itself contains only whole numbers. Multiply by a common denominator, and it works with whole numbers. Each of them is twice the sum of its neighbours' numbers, so it is even. Halve them all, and the rule still holds, so they are even again, and so on for ever. Only 0 can be halved for ever and stay a whole number.

**How infinity does it.** There is an infinite network in which every place looks like every other one and has finitely many neighbours. On it there are such numbers, and they fade out: their squares have a finite sum. Far out they come as close to 0 as you like, but they are not all 0 there. A whole number that is not 0 is at least 1 or at most −1. So no common factor turns them all into whole numbers, and the halving cannot even begin. That only takes the obstacle away. On the endless chessboard, for example, there are still no such numbers that fade out. One needs a very special network.

This one is not easy, and its hard part is the work of others. (Without "they fade out" an endless row would do.) Proof: [Every totally real algebraic number is a note of some network](../research/cayley-graphs-can-have-the-eigenvalue-one-half.md). For students: [A note that no finite network can play](new-branches/a-note-no-finite-network-can-play.md).

## 6. The page that is locked

**The question.** Stiff diamond-shaped tiles are joined by hinges along their edges and cover a flat page, which may be endless. Can the page be locked, so that it does not fold at all, although every finite piece of it with at least two tiles folds?

![Pieces with 3, 7 and 17 rows fold less and less, and the whole page does not fold](../research/artifacts/op-rings/finite-pieces-fold-the-whole-does-not.svg)

**Why finite fails.** A finite page is one of its own finite pieces.

**How infinity does it.** In this pattern thin tiles leave little room for folding. Make every second tile of a row thinner and thinner, the farther the row is from the middle, as thin as you like in the end. A finite piece has a thinnest tile, and that leaves it some room. The whole page has tiles that are thinner than any given one, and no room is left.

Here infinity can do something by *not* being able to move. Proof: [An infinite pattern can be locked although every finite piece of it folds](../research/thin-tiles-lock-infinite-folding-patterns.md).

## 7. A group no finite crowd can imitate

**The question.** A group is a collection of moves that can be undone and done one after the other, like the turns of a Rubik's cube. Can every group be imitated by shuffles of finitely many cards, or by rotations in finitely many dimensions, with errors as small as we like, and so that different moves stay visibly different?

![Room 0 is divided like all the other rooms together, and so is room 1](things-only-infinity-can-do/rooms.svg)

**Why finite fails.** In a finite world a part that is as large as the whole *is* the whole.

**How infinity does it.** The group moves lamps in an endless hotel, in which each room is as large as all the rooms 1, 2, 3, ... together. So everything that is done in these rooms can also be done in room 1 alone, and in room 2 there is still a switch that does not notice it. Rotations are square tables of numbers. In an imitation, the tables that room 1 does not disturb would form a space just as large as the tables that none of the rooms 1, 2, 3, ... disturbs, and it contains them. So the two spaces are the same. But the switch belongs to the first and not to the second, because room 2 disturbs it.

This is the reason for imitations without errors. With errors that are small in every direction one has to count: from a largest space of tables that are hardly disturbed, of dimension $D$, one gets another one of dimension more than $\frac32D$. For shuffles, and for errors that are small only on average, counting is not enough, and a second proof weighs lists of tables. The full proof is in [lamps.pdf](short-proof/lamps.pdf), and there is [a story with pictures](short-proof/story.pdf) and [a page on what was checked](short-proof/README.md). It is not peer reviewed. The theorem is also proved in Lean, but no human expert has read the formal statement.

The first groups of this kind were found in 2026: by [OpenAI](https://cdn.openai.com/pdf/ten-proofs-oai.pdf) for shuffles, by [Liu](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf) for rotations with errors that are small on average, and, for rotations with errors that are small in every direction, by [Sauers, in this project](../research/finitely-presented-sofic-non-mf.md) (written proof and complete Lean proof that such groups exist public since 13 August, a Lean proof registered at Palomar on 24 August) and then by [Eckhardt](https://arxiv.org/abs/2608.28772) (28 August). If all finite groups may serve as copies, with any distance that multiplication does not change, it is open whether every group can be imitated. So "no finite crowd" means here: no shuffles and no rotations.

## What the seven have in common

A finite world keeps accounts. Guests and rooms, loaves and houses, odd and even, steps to the right and to the left, the thinnest tile, the size of a space: each time there is a last entry, and the sum must be right. In an infinite world a debt can be passed on for ever. The main theorem says that this is not only a trick with hotels. There are groups, generated by finitely many moves, whose rules cannot be kept, not even nearly, by shuffles or rotations of a world where the accounts must close, unless different moves become the same.

Votes and teams in an endless town are on a page of their own: [When can infinitely many people decide fairly?](when-can-infinitely-many-people-decide-fairly.md) There is more in [Games that only infinity can win](games-that-only-infinity-can-win.md) and in [Chapter 7 of the book](book/07-laws-of-finiteness.md). And if you meet an infinite group, [this map](new-branches/crossroads-for-infinite-groups.md) shows what you can ask about it.
