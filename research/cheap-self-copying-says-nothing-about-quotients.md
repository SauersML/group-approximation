---
rg: 2
id: cheap-self-copying-says-nothing-about-quotients
kind: claim
title: "Every finitely generated group with finite abelianization is a retract of a finitely generated group that copies itself for O(log N) letters, so cheap self-copying does not imply property (T) or fixed points"
distinct_from:
  one-inequality-behind-both-copying-borders: "That gives almost fixed points for actions of the group that contains the conjugators. This shows that nothing more follows for the copied group."
  proper-actions-make-every-copying-expensive: "That excludes proper actions. This shows that cheap copies leave quotients completely free."
---

**The question.** `N` commuting copies of a group `A` inside itself, made for fewer than `sqrt(N)` letters, exclude
the Haagerup property (`proper-actions-make-every-copying-expensive`). Do they force property (T), or fixed points for
actions on Hilbert spaces, trees or other nonpositively curved spaces?

**Answer. No.** They force nothing on quotients.

**Definitions.** As in `proper-actions-make-every-copying-expensive`: an inner copying map is a homomorphism
`D = f_1 ... f_N T : A -> A` with injective `f_i`, and the images of the `f_i` and of `T` commute. Its cost is the
largest word length of `D(s)`, `s` a generator, and `p_A(N)` is the least cost.

**Theorem.** Let `H` be a finitely generated group with finite abelianization. There is a finitely generated nonabelian
group `A` with finite abelianization, with a retraction `A -> H`, and with `p_A(N) = O(log N)`. The copies can be made
by conjugation inside a larger finitely generated group.

The group is `A = H x B`, where `B = LC(X,H) x| 2V` is the group of locally constant maps from the Cantor square `X` to
`H`, extended by Brin's group `2V`.

**Consequences.** Take `H = PSL(2,Z) = Z/2 * Z/3`. Then `A` surjects onto a virtually free group. So `A` does not have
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

**What was known.** `B` is a labelled Brin group. Its logarithmic copies for `2V` are those of
`cheap-symmetric-copies-kill-matrix-models`, and Burillo and Cleary (arXiv:0810.3926) have the device for one element.
Belk and Zaremsky (arXiv:2001.04579) embed every finitely generated group in a finitely generated simple group of the
same family. We did not find the question, or this answer, outside this repository. Literature checked 2027-01-01 by
one web search.

**Status.** Written proof by one AI agent. No person has checked it. Not in Lean. The consequence on property (T) of
`B` rests on the pages cited there.

**Open.** Is there a finitely generated **simple** group `A` with `p_A(N) = o(sqrt N)` without property (T)?
