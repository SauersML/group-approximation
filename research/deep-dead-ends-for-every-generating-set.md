---
rg: 2
id: deep-dead-ends-for-every-generating-set
kind: claim
title: "There are finitely generated groups in which, for every finite generating set, one must go back arbitrarily far to leave some dead ends; almost all limits of non-cyclic torsion-free hyperbolic groups are like this"
distinct_from:
  no-dead-ends-and-still-thick-spheres: "that has groups with thick spheres and no dead ends for one generating set; here the dead ends are arbitrarily deep, for every generating set"
  tidy-walks-through-one-ended-groups: "that is about walks through all elements and about connected spheres; it says nothing about the depth of dead ends for every generating set"
---

**In plain words.** In a maze you may stand at a place from which every way leads back towards the entrance first. How far back must you go before you can get away for good? In the Cayley graph of an infinite group this number is called the *retreat depth* of the place. It is never more than half of the way to the entrance. In some groups it has no bound. But in the examples where we know the answer, such as the lamplighter group, this depends on the choice of the generators, that is, on which streets one draws: with other generators for the same group the deep dead ends are gone. In 2016 Brieussel and Gournay asked whether there is a group where no choice of generators helps. There is. In fact, in a natural space of groups almost every group is like this.

**Words.** `S` is a finite generating set of an infinite group `G`, `|g|_S` is the word length and `B_S(r)` the ball. The *retreat depth* `rd_S(g)` is the least `d ≥ 0` such that `g` lies in an infinite component of the Cayley graph without `B_S(|g|_S - d - 1)`.

## Statement

1. **One step.** Let `G` be a torsion-free hyperbolic group that is not cyclic, `S` a finite generating set, `d` a number and `M` a finite subset of `G`. Then `G` has a quotient `G'`, again hyperbolic, torsion-free and not cyclic, such that `G -> G'` is injective on `M` and some `x` in `G'` has `rd_S(x) > d`. One can take `G' = G/<<y_1 = y_2 = ... = y_N>>` for suitable `y_i` in `G`.
2. **All generating sets.** Each such `G` has an infinite quotient `Γ`, injective on a given finite subset of `G`, such that for *each* finite generating set `S` of `Γ` the retreat depth `rd_S` is unbounded on `Γ`.
3. **Almost all groups.** Let `k ≥ 2`, and let `𝓗_k` be the closure of the set of all torsion-free hyperbolic groups that are not cyclic in the space of groups with `k` marked generators. The groups in `𝓗_k` with unbounded retreat depth for each finite generating set form a dense `G_δ` subset of `𝓗_k`.

DERIVATION
deep-dead-ends-for-every-generating-set-proof

## The idea

Take a new element `x`, and for each `z` of length `R` a long irregular element `u_z`, all of about the same length `L`, much larger than `R`. Add the relations `x z = u_z`. Now a whole sphere around `x`, of radius `R`, lies at distance about `L` from 1, and `x` itself at distance about `L + R`. So every way out of `x` leads back by about `R`. By small cancellation nothing else gets shorter, and the new group is again hyperbolic.

This works for *every* generating set of the group, so one can treat one generating set after another. A deep dead end can be seen in a finite ball, so later steps do not destroy it if their relations are long enough.

**The gluing lemma** behind this may be useful elsewhere (Lemma 1 of the proof). If `y_1, ..., y_N` in a hyperbolic group `G` have small cancellation in the sense that the relators `x y_i^-1` satisfy `C(ε, μ, ρ)` over `G * <x>`, and have comparable lengths, then in `G/<<y_1 = ... = y_N>>` the common image of the `y_i` has length exactly `min |y_i|_S`.

## The question that this answers

J. Brieussel and A. Gournay, *Connectedness of spheres in Cayley graphs*, arXiv:1606.02506, section 9 (Algebra and Discrete Mathematics 26, 2018), Question 9.2: "Is there a group which never has connected spheres? never has bounded retreat depth?"

* The second half is answered by item 2: yes.
* The first half is easier. It follows quickly from Lemma 3.24 of Olshanskii, Osin and Sapir (arXiv:math/0701365); see `no-dead-ends-and-still-thick-spheres`. The groups there are other groups.

The authors name a likely candidate for both, lamps on a tree. We say nothing about that group. (A hint that it may depend on the generators: E. Silva, arXiv:2206.08775v2, Section 5.1, shows that lamps `Z/2` over the virtually free group `Z/8 * Z/2`, with the standard generators, have uniformly bounded depth, hence bounded retreat depth. That is another group, so it proves nothing about lamps over a free group.) (The question has the same number and the same words in the journal version, page 240 and following; compared by pal-scout.)

**What was known** (from search excerpts, except for the source itself and the quoted places in Silva's paper, which we read):

* *The nearest paper in print* is E. Silva, *Dead ends on wreath products and lamplighter groups*, arXiv:2206.08775v2. Question 4.16 there (p. 20) asks, for a group `A` with unbounded retreat depth for `S_A`: "Does every lamplighter group `A ≀ B` admit a standard generating set with unbounded retreat depth?" The text goes on: "So far we have seen that this holds for `B` a free group with a free generating set (Proposition 3.3), but to our knowledge there are no other known examples." This is about *some* generating set, not about all of them, and it does not answer Question 9.2.
* *Depth in the other sense* is the distance from `g` to the nearest longer element. For this, Warshall (arXiv:math/0703926) showed that the discrete Heisenberg group has unbounded depth for every finite generating set. Its retreat depth is bounded for every finite generating set (also stated by Silva, p. 10).
* The lamplighter group has unbounded retreat depth for its usual generators, and bounded depth for others (Warshall, arXiv:0808.2789).
* Riley and Warshall (arXiv:math/0504121): a finitely presented group whose depth is unbounded for one generating set and at most 2 for another.
* In a hyperbolic group the depth is bounded for each generating set. So the groups `Γ` here are limits of groups without the property.

**Searched on 16 December 2026:** six web searches on dead ends, retreat depth and strong depth for all generating sets, and on generic marked groups. We found no earlier answer. Six papers that cite the source are listed in Semantic Scholar (arXiv:1810.04593, 2107.06326, 2206.08775, 2210.14300, 2511.01851, 2603.01866); pal-scout searched the text of all six. Only Silva's paper (2206.08775) speaks about retreat depth, see above; the others cite the source in passing. The one citing paper in Math-Net.Ru is the first of them.

## A way to handle "for every generating set"

Properties of Cayley graphs often change with the generators, and it is hard to say something about all generating sets of one group. Item 3 shows a way around this. Suppose that

* a property of a group with a generating set can be seen in a finite ball, and
* in some class of groups, near each group with *any* generating set there is another group of the class that has the property for the *same* generating set.

Then almost every group in the closure of the class has the property for all its generating sets at the same time. In the second condition the generating set is arbitrary but fixed, and one may change the group. This is much easier than to fix the group.

(The space of marked groups, and closures of classes of hyperbolic groups in it, have been used in this way before, for example by Champetier, by Osin, and by Minasyan, Osin and Witzel.)

## What it is not

The groups `Γ` of item 2 are not finitely presented. Otherwise the direct limit would stop, and `Γ` would be one of the hyperbolic groups on the way, in which the depth of dead ends is bounded. For finitely presented groups the question is open. For a *single* generating set there are finitely presented examples: [Diestel–Leader groups](finitely-presented-with-unbounded-retreat-depth.md). (Brieussel and Gournay knew none in 2016.)

## Attempts

1. **One group for both halves of Question 9.2.** We do not have one. The known groups that have connected spheres for no generating set are direct limits `G_1 -> G_2 -> ...` of groups with infinitely many ends, where `G_n -> G_(n+1)` is injective on a ball that is chosen large enough after `G_n` is known. (Without this growth condition it can fail: surface groups are limits of free groups in the space of marked groups, and have connected spheres.) So one would like to do the step of item 1 inside the class of groups with infinitely many ends. For quotients of a free group `F` this fails with the gluing used here. If `F/<<y_z = y_(z')>>` splits freely because all `y_z^-1 y_(z')` lie in a proper free factor, then (for `S` a basis of `F`) all words of length up to about `R` can be read from the base point of the Stallings graph of this factor. The graph is finite and has a vertex of smaller valence, because a proper free factor has infinite index. So it has at least about `R` vertices of full valence, and the rank of the factor grows with `R`. But this rank must be smaller than that of `F`. *What would revive it:* splittings over finite groups that grow, as in the lamplighter group, or another kind of dead end.
2. **To cut the spheres of a hyperbolic group with one end by long relations.** On the scale below the length of the new relations the group looks as before, and there the edge of the unbounded part outside a ball stays connected. So only a design on the scale of the relations themselves can cut the sphere. In a surface group one long relation `y = y'` seems to be enough, because two points cut a circle. In general one needs a set of gluings that separates the boundary, and we did not find a way to make the two sides match.
3. **Retreat depth close to half of the length** (Question 9.3 of the same paper). Here the ratio `rd(x)/|x|` is small, since `L` is much larger than `R`. If one takes `L = cR` with random `u_z` over a free group, a count of diagrams with three cells suggests that `|x|` stays `L + R` only for `c ≥ 2`, which would give the ratio 1/3. Nothing of this is proved. *Since then:* the ratio 1/2 is attained exactly by [lamps on a ring](retreat-depth-can-be-half-the-length.md), with a new group for each length. Ratios tending to 1/2 in [one group](one-group-with-retreat-depth-near-half-the-length.md) are possible too, by a choice of the ends of the relators with the local lemma.

## Open problems

1. Is there one group that never has connected spheres and never has bounded retreat depth?
2. Is there a finitely presented group with unbounded retreat depth for all finite generating sets? For one generating set the answer is yes: [Diestel–Leader groups](finitely-presented-with-unbounded-retreat-depth.md).
3. Which other properties of Cayley graphs, known to depend on the generators, hold for all generating sets of almost every limit of hyperbolic groups?
