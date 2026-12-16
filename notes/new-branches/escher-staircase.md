# How few rises can pay for all the falls?

New branch. Written on 2026-12-16. *Proved here* means a written proof in this repository, checked by AI agents and by no human expert.

![A ring with seven steps down and one up; a crossing where one street becomes two, with five turns down and one up; a crossing where two streets become one, with six turns down](escher-staircase.svg)

## The picture

On Escher's staircase everybody walks down and still comes back to the start. That is impossible. But a finite world can come close: on a ring of 8 steps, one step up pays for seven steps down, and on longer rings it pays for more.

Now give the walker several moves instead of one. The moves obey rules, and rules make shortcuts. **Can the share of rises still be as small as one likes?** For some rules yes, for others no.

Take a town with three streets at each crossing. A walker goes along a street and turns left or right at its end, but never turns back. Give each street a height for each direction, as you like. In a finite town of any size, and for any choice of heights, the turns that go up are more than 1/11 of those that go down, if any go down at all. And 1/11 cannot be replaced by a larger number.

Nothing in the rules seems to force this. No sequence of left and right turns brings the walker home in all towns. So there is no closed walk, the same for all towns, on which one could say "what goes down must come up".

**Why 1/11?** Look at one crossing. Each street carries a number for "in" and a number for "out". Suppose that on two of the streets "in" is at most "out", and not all four numbers are equal. Then one of the two turns between them goes up. So a crossing without a rise has at most one street with "in" below "out". But seen from its other end, a street has "in" and "out" exchanged. So half of all street ends have "in" below "out", which is one and a half at each crossing on average. (Streets with two equal numbers need a little more care.) The cheapest mixture is: half of the crossings have one such street and no rise, half have two such streets and one rise. That makes 1 rise and 11 falls at two crossings. The picture shows the two kinds.

## The question: zero or positive?

Let `G` be a group and `P` a finite set of generators, the moves. Let the moves act on finite sets so that the rules of `G` hold better and better (different elements may act alike), and put any function `h` on these sets. The **climbing number** `kappa(G, P)` is the largest `c` between 0 and 1 such that

    rises  >=  c · falls  -  (an error that tends to 0).

If it is 0, one can go down almost for ever. If it is positive, a quantity that almost never rises almost never changes. **Which of the two holds depends only on the moves that one can compose from `P`**, the semigroup of `P`. The exact value belongs to the group together with its moves.

| World | Moves | Climbing number |
|---|---|---|
| the integers; the free group with two generators | the generators | 0 |
| any amenable group | any | positive exactly if each move can be undone by moves |
| any group with an amenable quotient in which some move cannot be undone by moves | any | 0 |
| a certain finitely generated simple group that is not amenable | a certain finite set | 0 |
| the free group with two generators | eight words, no product of which is 1 | positive, between 1/1000 and 28/109 |

**Eight words.** Take any two permutations `a` and `b` of a finite set and any quantity on the set. Put `s = a^(-1) b a`: first `a`, then `b`, then `a` backwards. If the quantity almost never rises under the eight words `a`, `b s`, `b^(-1) s`, `b^2 s`, `b^(-2) s`, `b s^(-1)`, `b^(-1) s^(-1)`, `b a^(-2) b a`, then it almost never changes, although no product of these words leads back to the start for all permutations `a` and `b`.

**The number can be computed.** Here are exact values.

| World | Moves | Climbing number |
|---|---|---|
| a ring of `m` steps | one step | `1/(m-1)` |
| any group | each move has its inverse among the moves | 1 |
| a town with `d` streets at each crossing | all turns except the U-turn | `k/(7k+4)`, `k = floor((d-1)/2)`: 1/11, 1/11, 1/9, 1/9, 3/25, ... for `d = 3, 4, 5, 6, 7, ...`, tends to 1/7 |
| `PSL_2(Z)` | the two shears `[1 1; 0 1]` and `[1 0; 1 1]` | 1/11, since this is the town with `d = 3` |
| `SL_2(Z)` | the same two shears | 1/23 |

In `SL_2(Z)` a matrix and its negative are different, and this alone lowers the number from 1/11 to 1/23. Small examples mislead: on the 12 lines modulo 9 the best ratio is exactly 1/5 (all cases were tried), and a computer search on pairs of numbers modulo a prime, which is not a proof, stopped at about 1/6. No finite world with these exact rules reaches 1/23.

All this is proved here: [the towns and the shears](../../research/climbing-number-of-no-u-turn-moves.md), [the simple group and the eight words](../../research/climbing-number-zero-without-amenable-quotient.md).

## Three open problems

1. **When is the number 0?** An amenable quotient is one reason, and the simple group shows that it is not the only one. But there too an amenable group hides behind the scene: it moves the points on each orbit. Is this always so? *First step:* the free group with the three moves `a`, `b` and `w = c (ab)^(-1)`, where `c = [[a,b],[a,b^(-1)]]`. In every nilpotent quotient all moves can be undone by moves, and in every metabelian one `c = 1` and `w` undoes `ab`. So these quotients see nothing. Is the number 0 or positive, or can the moves be undone in the free group itself?
2. **More relations, more rises?** The number of `SL_n(Z)` with all moves `e_ij(1)` is 1/23 for `n = 2`, and it never goes down when `n` grows. (Leave out one coordinate in all possible ways, and take the average.) Does it tend to 1, or does it stay away from 1? *First step:* one family of finite worlds, for all `n`, with a ratio below a constant smaller than 1.
3. **How few words are enough?** Find fewer than eight words that generate the free group, with a positive number, although no product of them is 1. Two are not enough. *First step:* three words and a computer.

## Who could use it

- *Orders on groups.* When does a group carry an invariant random order in which all given moves go down? This is an all-or-nothing question ([Glasner, Lin and Meyerovitch](https://arxiv.org/abs/2205.09205); [Alpeev](https://arxiv.org/abs/2206.14177)). "Zero or positive" is a version for finite worlds with errors and ties.
- *Computer networks.* If messages wait for each other in a circle, nothing moves any more. The classical cure forbids some turns, so that the allowed turns only go down in some ranking (Glass and Ni, 1992). If a turn is always forbidden in both directions, a network with three links at each node has to give up at least 1/6 of its turns, and this is exact for some networks ([Levitin, Karpovsky, Mustafa and Zakrevski, 2006](https://jgaa.info/index.php/jgaa/article/download/paper134/2843)). If each direction counts for itself, the exact bound is half of that: 1/12, and `k/(8k+4)` for `d` links. A real network also needs that each node still reaches each other node. We did not ask for this, so it is the next question on that side.
- *Imitation of groups by finite sets.* Many arguments follow a quantity that cannot rise and conclude that it is constant. A positive climbing number is this argument with errors allowed.

## What was known

For a single finite graph the count is an old problem under two names: forbidden turns, and feedback arc sets of the non-backtracking digraph. The bound for `d = 3` and `d = 4` follows from the paper of 2006, and for turns with a direction from [Galby, Sharma and van der Steenhoven](https://arxiv.org/abs/2611.06250) (2026), if no two heights are equal and the graph is simple. That an invariant order on the free group can fail to extend to a random total order is a theorem of Alpeev (2022). That nilpotent quotients see nothing in problem 1 follows from a theorem on semigroups in nilpotent groups ([Shafrir](https://arxiv.org/abs/2402.07337), Corollary 1). In a few searches we found no earlier definition of the number for groups, no proof that the constants 1/11 and 1/23 are exact, and no example like the simple group. We read excerpts of most papers, so this is not a claim of priority. The exact credit is on the two pages with the proofs.
