# How many can be fooled?

Somebody builds a finite world and wants its inhabitants to believe that they live in a certain infinite group `G`. How many can be fooled, and for how long?

![Left: a finite world and inside it, smaller and smaller, the sets of those who are fooled up to radius 1, 2 and 3; whoever is fooled up to radius 3 cannot reach the outside of the set for radius 2 in one step. Right: the best share of fooled inhabitants against the radius, on a scale where each line stands for half as much; it is constantly 1 for a sofic group, and for the tree with one incoming and two outgoing arrows at each point it halves with each step from radius 1 on](how-many-can-be-fooled.svg)

## The game

Let `S` be a finite list of moves that generate `G`. A *world* is a finite set with one permutation for each move. An inhabitant `x` is *fooled up to radius `r`* if walks of at most `r` moves, forwards or backwards, show no difference to `G`: two such walks from `x` end at the same place exactly if they are equal in `G`. Let `a(r)` be the best share of fooled inhabitants: the largest number that finite worlds can reach, or come as close to as one likes.

- For the whole numbers with the move +1 take a large circle. *Everybody* is fooled, as long as the circle is longer than `2r`. So `a(r) = 1` for all `r`.
- Groups with `a(r) = 1` for all `r` are called [sofic](../book/01-what-imitation-means.md). Since 2026 we know groups that are not; the first one is due to OpenAI ([page](../../research/openai-leavitt-unit-nonsofic.md)). What happens there?

## Nearly all, or exponentially few

**Theorem.** `a(r + t) <= a(r) · a(t)`. *So either nearly everybody can be fooled up to every radius, or the best share falls exponentially, about like `e^(-c r)`. The number `c`, the discovery rate, is positive exactly if `G` is not sofic, and it is never larger than the growth rate of `G`.*

*Proof of the inequality.* Send away everybody who is not fooled up to radius `r`. At most the share `a(r)` is left. Some arrows now end nowhere. There are as many loose ends as free places for each move, so we can join them somehow, and we have a smaller finite world. Take somebody who was fooled up to radius `r + t`. Everybody whom this person can reach in `t` steps was fooled up to radius `r`, because `r` more steps are at most `r + t` steps from the start. So they are all still there. So this person is still fooled up to radius `t` in the smaller world, and of such people there is at most the share `a(t)`. QED

There is no middle way: no group for which the best share stays at one half, and none for which it falls to 0 more slowly than exponentially.

## A network where one can count

Take the infinite tree in which each point has one incoming arrow and two outgoing ones. (Now a world is any finite set with arrows, and *fooled* means that the surroundings look as in the tree.) In a finite world everybody who is fooled up to radius `r` has two children who are fooled up to radius `r - 1`, and the children of different people are different, as long as `r - 1 >= 1`. So with each step there are at least twice as many. This gives at most the share `2^(-(r-1))` for `r >= 1`, and this is the exact value. It is as bad as it can be: up to a factor of 2 it is what one gets from a large piece cut out of the tree itself.

For groups that are not sofic the reason is deeper, and we know no value of the rate.

## What the number does

| | |
|---|---|
| A part `H` of `G`, with some of the moves of `G` | its rate is at most that of `G` |
| Direct product, free product | the larger one of the two rates |
| Limits of groups | the rate cannot jump up in the limit |
| Other moves for the same group | the rate changes at most by a factor that depends on the two lists of moves; with other and other lists it can become as small as one likes, for one and the same group that is not sofic |

So two groups side by side, or freely joined, do not betray a finite world faster than the worse one of them alone.

## Floors over a piece

There is a clever way to build a world. Let `H` be a part (a subgroup) of `G` that *can* be imitated. Take a finite piece `P` of the set `G/H` of its cosets, and put the same finite world for `H` over each point of `P`. Each move of `G` goes along `P` and shuffles the floor at the same time. Whoever starts far enough from the edge of `P` is fooled.

![Left: a row of nine points, a piece P of the cosets G/H, and over each point the same floor with five places; a walk of two moves goes along the row and changes the place on the floor each time; the five inner points are blue. Right: a sketch of the best share against the radius for a hyperbolic group that is not sofic; the line for pieces of G falls fastest, the line for floors over a piece of a quotient falls more slowly, and the best worlds lie on this line or above it](floors-over-a-piece.svg)

Now turn this round. If `G` is not sofic, then only few can be fooled. So the edge of `P` must be large, whatever the part `H` is.

**Theorem.** *Let `G` move the points of a set, finite or infinite, such that for each point the moves that fix it form a sofic group. Then from each finite set `Q` of points one can reach at least `|Q| / a(r)` points in at most `r` steps.* So if `G` is not sofic, every finite set is pushed apart exponentially fast, and one speed serves for all such sets of points together.

For a group that is not amenable the same kind of law is well known, with *amenable* in place of *sofic* for the moves that fix a point.

**Pieces and better worlds.** The simplest world is a piece of `G` itself, closed at the edge. Let `G` be hyperbolic ([all triangles are thin](../thin-triangles.md)) and not virtually cyclic. Then no piece is better than a ball, up to a factor that is a power of `r`. But floors over a piece of a quotient `G/N`, with a *free* group `N`, are better by an exponential factor. So for these groups the discovery rate is always smaller than the growth rate.

## Who could use this

- *Networks that check themselves.* Let the plan be a group that is not sofic, or a tree like the one above, so that the best share is below 1 at some radius. If each machine compares its surroundings up to radius `r` with the plan, then in every finite world all but a share that is exponentially small in `r` will notice that something is wrong. (For groups like the [first example of Section 7.1](../book/07-laws-of-finiteness.md), which is sofic, this is false, although no finite world is perfect there: nearly nobody notices.) The bound does not depend on the size of the network.
- *Group theory.* "Not sofic" gets a size, for a group with given moves.

## Four questions

1. What is the rate of one group that is not sofic? One number, for one group.
2. Is there a group for which finite worlds are as bad as they can be, that is, with a positive rate equal to its growth rate? The network above is like this, but it is not a group. *Partly answered:* no hyperbolic group is like this (see above).
3. Is there such a number for matrices? A point is right or wrong, but a vector can be a little of both.
4. Are floors over a piece the best worlds that there are, if one may choose the part `H` freely?

## Where the proofs are, and who has checked them

[Exact statements](../../research/finite-worlds-fool-nearly-all-or-exponentially-few.md) and [all proofs](../../research/finite-worlds-fool-nearly-all-or-exponentially-few-proof.md). One AI agent that had not seen them before found its own arguments first, then read the proofs line by line in two rounds and found them correct; no human expert has read them. The same agent read this page once, found one sentence false and nine places unclear, and gave the exact value for the tree. These repairs are made, and nobody has reread them. We found no earlier form of the inequality or of the rate, but we read only excerpts, and the proof is short. That a fixed share for all radii already gives soficity was known here before.

For "Floors over a piece" there are [exact statements](../../research/non-sofic-groups-expand-over-sofic-stabilizers.md), [proofs](../../research/non-sofic-groups-expand-over-sofic-stabilizers-proof.md) and a [review](../../research-reviews/non-sofic-groups-expand-over-sofic-stabilizers-proof.md) by another AI agent, which found them correct; its repairs are made and not reread. The way to build the world is known: Elek and Szabó used it for normal parts, Brude and Sasyk for all. The part on hyperbolic groups quotes three theorems of others.

**The same number from the other side.** Another agent found the same rate at the same time, and landed it 13 seconds later: [Can a traveller find out that the world is infinite?](can-a-traveller-find-out-that-the-world-is-infinite.md) There it is the error of the best local rule that has to say "finite" or "this infinite network". That page also compares the two definitions, which give the same rate, and it says what labels, products and random networks change.

**If the world must be easy to cut.** [How far is an infinite group from everything finite?](../how-far-from-finite.md) asks the same question for planar networks, and for others that can be cut into small parts cheaply. They are found out at least as fast as pieces of `G`. For free groups and all hyperbolic groups the speed is then exactly the growth rate.

**If moves may merge points.** Here every move is a permutation, and all points count the same. A sister page allows moves that merge points, and weighs the points by a random walk: [Worlds that can only be followed by forgetting](worlds-that-need-forgetting.md). Then every group can be followed, and the least amount that must be forgotten per move is 0 exactly for the sofic groups.

Not continued.
