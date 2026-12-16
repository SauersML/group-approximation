---
rg: 2
id: climbing-number-zero-without-amenable-quotient
kind: claim
title: "Endless descent needs no amenable quotient: a finitely generated simple group that is not amenable has climbing number 0 for some moves, and eight words in the free group, no product of which is 1, have a positive one"
distinct_from:
  climbing-number-of-no-u-turn-moves: that defines the climbing number and computes it for towns without U-turns and for the shears; this shows that the known reason for the value 0, an amenable quotient, is not the only one.
  no-one-way-streets-for-sl2z: that asks whether amenable quotients decide when there are one-way streets; this answers no.
artifacts:
  - experiments/climbing-number-2026-12-16/eight_words.py
---

**Setting.** `G` is a group and `P` a finite set of generators, the moves; `S` is the semigroup that `P` generates. The climbing number `kappa(G, P)` is defined on `climbing-number-of-no-u-turn-moves`. It is 0 if finite sets can imitate `G` so well that some function almost never rises under the moves and still falls often. It is positive if `S = G`. It is 0 if in some amenable quotient of `G` the image of `S` is not a group. We asked whether this is the only reason for 0.

**Theorem 1 (no).** There are a finitely generated simple group `G` that is not amenable and a finite set `P` of generators with `kappa(G, P) = 0`.

The only amenable quotient of `G` is the trivial group. So amenable quotients see nothing here.

*In plain words.* `G` acts on a space, and on each single orbit it only uses moves of an amenable group `Q`: at each place a group element does what some element of `Q` does, and which one depends on the place. `Q` has an order in which one can go down for ever. The moves in `P` are chosen such that they go down at every place. A finite piece of an orbit, cut out along `Q`, is then a finite set on which everything falls except near the border. But `G` as a whole has no quotient that shows this order.

**Theorem 2 (free groups, positive number).** Let `F` be the free group with generators `a, b`. We read words from right to left, as moves. Put `s = a^(-1) b a` and

    P = { a,  b s,  b^(-1) s,  b^2 s,  b^(-2) s,  b s^(-1),  b^(-1) s^(-1),  b a^(-2) b a }.

Then `P` generates `F`, no product of elements of `P` is 1, and `kappa(F, P) >= 1/1000`.

So take any two permutations of a finite set, of any size, and any quantity on the set. Add up the shares of the points at which it rises under each of the eight words. Then the shares at which it changes under them add up to at most 1000 times as much. There is no closed walk that explains this: all products of the eight words are reduced words that begin with `a` and do not end with `a^(-1)`. It follows that in each amenable quotient of `F` the image of the semigroup of `P` is the whole quotient.

**Corollary (Alpeev, with another order).** Let `vg < g` for all `g` in `F` and all products `v` of the eight words. This is a partial order on `F`, invariant under right multiplication, and no random total order with law invariant under right multiplication extends it. The proof takes half a page.

**Example (abelian quotients do not decide).** Let `P = {a, b, w}` in `F`, `w = [a,b] (ab)^(-1)` with `[a,b] = ab a^(-1) b^(-1)`. In every abelian quotient of `F` the product `abw` is 1, so the image of the semigroup is a group. Still `kappa(F, P) = 0`: let `a` act on the line by `y -> 3y + 1` and `b` by `y -> y + 1`. Then `a, b, w` move the point 0 to 1, 1 and 2/3. They generate a solvable group of affine maps, and the elements that move 0 to the right form a semigroup without 1.

**Nilpotent quotients never help.** If the image of the semigroup of `P` in the abelianization of `G` is a group, then so is its image in every nilpotent quotient. This is a theorem of D. Shafrir, https://arxiv.org/abs/2402.07337, Corollary 1: a submonoid of a finitely generated nilpotent group that covers the abelianization is the whole group. So in the free group one has to look at metabelian quotients first, as in the example, and then further. For `a`, `b` and `c (ab)^(-1)` with `c = [[a,b],[a,b^(-1)]]` metabelian quotients show nothing either. We do not know whether this triple has the number 0, or whether 1 is a product of these moves.

**What remains of the question.** In Theorem 1 the reason for 0 is still an amenable object, namely the orbits of an action.

1. Is `kappa(G, P) = 0` only if `G` has a measure preserving action with amenable orbit relation in which the moves in `P` go down in some measurable field of weak orders on the orbits, and at some places strictly? (The converse holds: such an action gives 0. The proof is at the end of the proof page.)
2. Is there an algorithm that decides `kappa(F, P) = 0` for finite sets `P` in a free group?
3. What is the smallest number of words that generate the free group, no product of which is 1, with a positive climbing number? Eight are enough. For these eight the number is at most `28/109`, by an action on 20 points. (Two are not: two words that generate `F` are free generators, and the number is 0.)

**What was known.** A. Alpeev, https://arxiv.org/abs/2206.14177, Theorem B, proved that the free group with two generators has an invariant partial order that no invariant random total order extends. He lifts the example of Glasner, Lin and Meyerovitch, https://arxiv.org/abs/2205.09205, from `SL_3(Z)`. The order in the corollary is explicit and the proof is short and independent of `SL_3(Z)`. The proof of Theorem 2 gives more: ties are allowed, and this is what one needs for finite sets with errors. His Theorem C, that an ergodic orbit relation has the extension property exactly if it is amenable, is close in spirit to Theorem 1. The group in Theorem 1 is the commutator subgroup of a topological full group. It comes from theorems of Matui, Nekrashevych, Elek and Monod, and Kerr and Naryshkin, cited in the proof. Searched on 2026-12-16: this graph and one web search on invariant random orders for simple groups and topological full groups. A later search on semigroups in nilpotent groups found the theorem of Shafrir; we read only excerpts of it. We found no earlier statement of Theorem 1; we read excerpts, and of the papers cited the parts that we use.

**Credit inside the project.** The author had Theorem 1, the example with another word, and a version of Theorem 2 with a finite set that was not explicit, by a count of street ends in the Cayley tree and a limit argument. The eight words, their proof and the number were found by the AI referee of that version, and the short proof of the corollary by a second reader. The author checked them, and then a second reader.

## Attempts

* *Is 0 always seen on amenable orbits (question 1)?* In a finite model with few rises every level set `{h <= t}` is almost invariant. So the model splits into almost invariant slices, but a slice can still be large and complicated inside. We have no way to replace a slice by a small one if the moves are words in the generators and not free generators.
