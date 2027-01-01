---
rg: 2
id: cheap-self-copying-says-nothing-about-quotients
kind: claim
title: "Cheap self-copying does not give property (T): a finitely generated simple sofic group copies itself 2^k times for O(k) letters and has an unbounded action on a Hilbert space, and every finitely generated group with finite abelianization is a retract of such a copier"
distinct_from:
  one-inequality-behind-both-copying-borders: "That gives almost fixed points for actions of the group that contains the conjugators. This shows that nothing more follows for the copied group."
  proper-actions-make-every-copying-expensive: "That excludes proper actions. This shows that cheap copies leave quotients completely free."
---

**The question.** `N` commuting copies of a group `A` inside itself, made for fewer than `sqrt(N)` letters, exclude
the Haagerup property (`proper-actions-make-every-copying-expensive`). Do they force property (T), or fixed points for
actions on Hilbert spaces, trees or other nonpositively curved spaces?

**Answer. No**, not even for simple groups. And they force nothing on quotients.

**Definitions.** As in `proper-actions-make-every-copying-expensive`: an inner copying map is a homomorphism
`D = f_1 ... f_N T : A -> A` with injective `f_i`, and the images of the `f_i` and of `T` commute. Its cost is the
largest word length of `D(s)`, `s` a generator, and `p_A(N)` is the least cost.

**Theorem 1 (simple groups).** Let `A` be the group of `cheap-copying-one-way-in-a-sofic-group`: the alternating
group of the area preserving elements of Brin's `2V` supported in a square. It is finitely generated, infinite,
simple, sofic, and `p_A(N) = O(log N)`. **It does not have property (T)**: it has an affine isometric action on a
Hilbert space with unbounded orbits.

The action is the obvious one. An element cuts the square into rectangles and moves each to a rectangle of the same
area, which stretches it by `2^c` in one direction and squeezes it by `2^c` in the other. The function `c` on the
square is square integrable and adds up under composition. It is not a difference `xi o g - xi`, because a function
that does not change under all exchanges of rectangles of the same shape is constant.

By Shalom's theorem `A` then also has an affine action without almost fixed points. So in
`one-inequality-behind-both-copying-borders` it is needed that the larger group, which holds the conjugators, acts:
for actions of `A` alone the conclusion "cheap copies give almost fixed points" is false.

**Theorem 2 (quotients).** Let `H` be a finitely generated group with finite abelianization. There is a finitely generated nonabelian
group `A` with finite abelianization, with a retraction `A -> H`, and with `p_A(N) = O(log N)`. The copies can be made
by conjugation inside a larger finitely generated group.

The group is `A = H x B`, where `B = LC(X,H) x| 2V` is the group of locally constant maps from the Cantor square `X` to
`H`, extended by Brin's group `2V`.

**Consequences of Theorem 2.** Take `H = PSL(2,Z) = Z/2 * Z/3`. Then `A` surjects onto a virtually free group. So `A` does not have
property (T), it acts on a tree and on a Hilbert space without a fixed point, and `p_A(N) = O(log N)`. So no condition
of the form `p_A(N) <= c(N)` with `c(N) -> infinity` at least like `log N` implies property (T), Serre's property FA,
or the fixed point property on any class of spaces that `PSL(2,Z)` moves. This disproves the guess "if
`p_A(N) = N^a` with `a < 1/2` then `A` has property (T), and if `a = 0` then `A` has fixed points on every nonpositively
curved space of filtrations", also when the copies are made by conjugation.

**What survives.** If the copies are made by conjugation in `G`, then every affine isometric action of `G` on a Hilbert
space has almost fixed points for `A` (`one-inequality-behind-both-copying-borders`). The theorem shows that actions of
`A` alone cannot be reached in this way: the action of `A` through `H` does not extend.

**A second consequence.** `H` is a subgroup of `B`, which is perfect. So every finitely generated group embeds in a
finitely generated perfect group that copies itself for `O(log N)` letters. If `2V` has property (T), so does `B`
(`labelled-brin-groups-inherit-property-t`), while `A = H x B` has it only if `H` does. The two groups have the same
kind of price. So the price does not see property (T).

**So the price does not decide property (T), even for simple groups.** `2V` copies itself into disjoint rooms for
`O(log N)` letters and has property (T) (`brin-2v-has-kazhdan-t`). The group of Theorem 1 has a price of the same
kind and does not have it.

**What was known.** `B` is a labelled Brin group. Its logarithmic copies for `2V` are those of
`cheap-symmetric-copies-kill-matrix-models`, and Burillo and Cleary (arXiv:0810.3926) have the device for one element.
That measure preserving full groups with a nonzero
exponent cocycle act on `L^2` is the standard Koopman construction; we claim no novelty for it, only for its use
against this question. The same function `c` is the anisotropy cocycle in the attempts
of `brin-thompson-groups-nv-are-a-t-menable`. Belk and Zaremsky (arXiv:2001.04579) embed every finitely generated group in a finitely generated simple group of the
same family. We did not find the question, or this answer, outside this repository. Literature checked 2027-01-01 by
one web search.

**Status.** Written proof by one AI agent. No person has checked it. Not in Lean. The consequence on property (T) of
`B` rests on the pages cited there.

**Open.** Is there a condition on a group with `p_A(N) = o(sqrt N)`, short of naming its actions, that gives property
(T)?
