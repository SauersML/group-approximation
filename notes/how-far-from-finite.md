# How far is an infinite group from everything finite?

**In one sentence: it depends on what the finite things may be; with planar networks, and with all networks that are easy to cut, a lie about an infinite network is found out at least as fast as with pieces cut out of it, and for free groups and all hyperbolic groups this speed is exactly the growth rate.**

![Two panels. Left: a finite tree with three branches at each inner place; only the places in the middle, far from the edge, are coloured, since only they see what they would see in the infinite tree. Right: the best share of deceived places against the distance up to which they look, on a scale where each line stands for a factor of ten. For all finite networks it stays at 1. For pieces of the tree it halves with each step. For planar networks it lies in a narrow strip above the line for the pieces.](how-far-from-finite.svg)

## The question

Somebody builds a finite network that pretends to be a given infinite network `Y`, in which all places look alike. We count the *deceived* places: those from which everything up to the distance `r` looks as in `Y`. What is the best share that can be reached, and how fast does it fall when `r` grows?

It falls like `e^(-delta r)`. The number `delta` tells how far `Y` is from everything finite: the larger it is, the faster a lie is found out. (See [How many can be fooled?](new-branches/how-many-can-be-fooled.md) and [Can a traveller find out that the world is infinite?](new-branches/can-a-traveller-find-out-that-the-world-is-infinite.md))

But what is "everything finite"? Let us take three answers.

1. **Pieces:** finite pieces cut out of `Y` itself. Most places of a piece may lie near its edge, and there the lie is found out.
2. **Networks that are easy to cut:** for example all planar networks (they can be drawn on paper without crossings). One can cut them into small parts by removing only few connections, if no place has more than a fixed number of neighbours.
3. **All finite networks.**

## Planar networks are found out as fast as pieces

Let `Y` be the tree in which each place has three neighbours.

- *With pieces* one can come as close to the share `2^(-r)` as one likes, but not above it: the number of places at least doubles with each step away from the deceived ones.
- *With all finite networks* everybody can be deceived. There are large networks in which each place has three neighbours and which have no short cycles. From each place they look like the tree. So the share is 1 for every `r`.
- *With planar networks?* A planar network can have cycles, and cycles save places. For small distances this helps: in a large piece of the hexagonal grid nearly every place looks up to distance 2 as in the tree. But not for long. **Theorem.** *The best share is again `2^(-r)`, up to a constant factor: it is never more than `900 * 2^(-r)`.* (The factor is also at most `2 r^1.5`, which is better up to `r = 58`.)

*Why.* Take the deceived places and everything near them. There are no short cycles there. But a planar network without short cycles has hardly more connections than places (this is Euler's formula). The deceived places have three neighbours each, so there are many connections. So there must be nearly twice as many places one step further out, and so on. This gives the factor `2 r^1.5` in half a page. For the constant factor one looks more closely: a cycle near the outside must reach far inside, where there are few places, so there are very few such cycles ([statement](../research/cycles-help-planar-networks-by-a-constant-factor.md), [proof](../research/cycles-help-planar-networks-by-a-constant-factor-proof.md)).

The same holds in general, with another proof. **Theorem.** *Let `Y` be any infinite network in which all places look alike. Take any family of finite networks that can be cut into small parts by removing few connections, and that contains with each network also its parts. Then the share of deceived places falls at the same exponential rate as for pieces of `Y`, or it is 0 from some distance on.* There is nothing between. For the network of a free group, or of any hyperbolic group ([all triangles are thin](thin-triangles.md)), this rate is exactly the growth rate `v` of the network: there are about `e^(v r)` places up to the distance `r`, and the best share falls about like `e^(-v r)`. For example, for the network of eight-gons with eight at each corner (the group of a closed surface with two holes; this network is planar) the best share of a planar network falls by a factor of about 6.98 with each step. (This is the growth found by J. Cannon, the largest solution of `x^4 - 6x^3 - 6x^2 - 6x + 1 = 0`.)

**A good lie needs a network that is hard to cut.** Turn the theorem round. If finite networks deceive, for larger and larger distances, exponentially larger shares than pieces can, then they contain networks that cannot be cut cheaply into parts of bounded size. The best-known examples are *expanders*, which are used in computer science for exactly this strength, but there are others.

**A use in geometry.** *Property A* of G. Yu is a weak form of amenability that is much used for large-scale geometry and for operator algebras. It is known that finite networks do not have it together, with the same bounds for all, if every place sees a tree up to larger and larger distances. The theorem gives a sharper border. *An exponentially small share of deceived places is enough: any share of at least `e^(-c r)` with a fixed `c` below the growth rate `v`.* For trees and for all hyperbolic groups this border is exact, since the balls of `Y` have property A together and reach a share of about `e^(-v r)` ([statement](../research/property-a-networks-pretend-no-better-than-pieces.md)).

**Between the two.** For the tree with three neighbours the speed is 0 if all finite networks are allowed, and `log 2 = 0.693` for planar networks. Is there something between? Yes: *each number from 0 to `log 2` is the speed for some family of finite networks* (that contains with each network also its parts). These families cannot be cut into small parts. One takes networks in layers, without short cycles. In some layers each place has one parent above and two children below, in the others two parents and one child. The speed is the rate at which the layers grow: `log 2` if all are of the first kind, 0 if both kinds are equally frequent, and every value between for the mixtures.

## The random walker

Now let somebody walk at random instead of looking everywhere, and look around only a little at each moment. For how many places will this walker most likely notice nothing up to the time `t`? This share falls like `e^(-F t)`. With pieces of the network of a hyperbolic group, `F` is exactly the *entropy* `h` of the walk (after `t` steps the walker is at one of about `e^(h t)` typical places).

Another page shows that for all finite worlds `F` is the least amount that a finite machine must forget per move if it is to keep up with the walk ([Worlds that can only be followed by forgetting](new-branches/worlds-that-need-forgetting.md), [the theorem](../research/forgetting-is-the-exponent-of-a-random-traveller.md)). So there is one table.

| who looks | pieces of the network of a hyperbolic group | all finite worlds |
|---|---|---|
| somebody who sees everything up to a distance | growth `v` | `delta` |
| somebody who walks at random, and gets away from the start by `l` per step | entropy `h` | `F`, the least forgetting |
| the law between the two | `h <= l v` (Guivarc'h, 1980) | `F <= l delta` |
| for which groups (now all groups) does neither share fall exponentially? | the amenable ones | the sofic ones |

**Are `delta` and `F` one number?** No. `F` depends on how the walker walks, and `delta` does not. The law in the table bounds `F` by `delta`. We know no formula that gives one from the other.

## Weights

There is another way to see `delta`. Allow a finite world in which some places count more than others. By how much must the weight be allowed to change in one step, so that a world can deceive nearly everybody (counted by weight)? *Every factor above `e^delta` is enough, and none below it.*

Finite networks with such weights were introduced by G. Elek ([arXiv:1908.10170](https://arxiv.org/abs/1908.10170)). He conjectured, as we read it, that each action of a group whose densities stay between `1/K` and `K` is a limit of finite networks with weights of this kind. This is false for every `K > 1`. Since 2026 groups are known that are not sofic (the first one is due to OpenAI, [page](../research/openai-leavitt-unit-nonsofic.md)). A free action of such a group that preserves the measure is a counterexample, for a suitable choice of the generators: near it the weights would have to be nearly constant, and then one could do without them. This says nothing about actions without an invariant measure.

## What we do not know

- For all finite worlds we know no value of `delta` that is not 0 for a group. For `F` there is one: for Deligne's group in genus `g >= 5`, which is not sofic, and for certain walks with infinitely many kinds of steps, `F` is `g + 1` times the sum of the positive Lyapunov exponents ([statement](../research/delignes-group-forgets-the-entropy-of-the-lagrangians.md)). For some homogeneous networks that do not come from groups, both numbers are known: if the symmetries form an amenable group, they can be read off from one step ([statement](../research/amenable-networks-betray-themselves-by-one-step.md)). For planar worlds, and the other families above, we know `delta` for all hyperbolic groups: it is `v` if the family contains all pieces, and infinite otherwise.
- For families that cannot be cut into small parts we have no formula for the speed in terms of the price for cutting.
- What is the best constant for planar networks and the tree? Does the best share times `2^r` have a limit?

## Where the proofs are, and who has checked them

- Networks that are easy to cut: [statement](../research/small-separators-pretend-no-better-than-pieces.md), [proof](../research/small-separators-pretend-no-better-than-pieces-proof.md), [review](../research-reviews/small-separators-pretend-no-better-than-pieces-proof.md).
- Property A: [statement](../research/property-a-networks-pretend-no-better-than-pieces.md), [proof](../research/property-a-networks-pretend-no-better-than-pieces-proof.md), [review](../research-reviews/property-a-networks-pretend-no-better-than-pieces-proof.md).
- Weights and pieces: [statement](../research/discovery-rate-by-weights-and-by-pieces.md), [proof](../research/discovery-rate-by-weights-and-by-pieces-proof.md), [review](../research-reviews/discovery-rate-by-weights-and-by-pieces-proof.md).

Independent AI readers checked these proofs by hand and found them correct, some after small repairs; the exactness of the border for hyperbolic groups was read by no second reader. Two of them also read earlier versions of this page and found several sentences false or too strong; these are repaired, and nobody has read the page after that. No human expert has checked any of this.

That planar networks can be cut into small parts is due to Lipton and Tarjan. That limits of such networks can be cut too is due to Schramm and to Benjamini, Schramm and Shapira. So it was known that the share tends to 0, if `Y` is not amenable (this means: if each finite set of places has relatively many neighbours outside). The values for pieces put theorems of Haagerup, Jolissaint, de la Harpe, Kaimanovich, Vershik and Derriennic together. We found no earlier statement about the rate in planar networks in three web searches on 16 December 2026; we do not claim priority.
