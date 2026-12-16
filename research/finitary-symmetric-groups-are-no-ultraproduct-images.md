---
rg: 2
id: finitary-symmetric-groups-are-no-ultraproduct-images
kind: claim
title: "Finitary symmetric groups, infinite direct sums of S_3 and some free Burnside groups are not homomorphic images of countable ultraproducts"
---

**What others had first.** Item 1 of the theorem, and with it part (b) of Bergman's question, was proved by Nilradical v2.0.0, an AI project of Aluna Rizzoli, on 12 December 2026, with a proof in Lean: [Finitary permutations and images of ultraproducts](https://nilradical.ai/results/kourovka-21-11b/). They leave part (a) out. This page is of 16 December 2026. What it adds are items 2 and 3 and the corollary, which is about part (a).


An ultraproduct of countably many groups is huge and can solve endless lists of equations. Its homomorphic images can do the same. Here are three kinds of groups that cannot, so they are not such images.

**Theorem.** The following groups are not homomorphic images of a nonprincipal ultraproduct of a countable family of groups.

1. The group of all permutations of `X` that move only finitely many points, for every infinite set `X`.
2. The direct sum of infinitely many copies of the symmetric group `S_3`.
3. The restricted wreath product of `S_3` with `B`, for every infinite group `B` of finite exponent prime to 6.

The same holds for every ultraproduct with respect to an ultrafilter that is not countably complete.

**Corollary.** The free Burnside group with 4 generators and exponent 3990 is not such an image. For by a theorem of Adian the free Burnside group `B` with 2 generators and exponent 665 is infinite. The wreath product of `S_3` with this `B` has 4 generators, and its exponent divides `6 * 665 = 3990`. So it is a quotient of the free Burnside group in question, and a quotient of an image is an image.

**The questions.**

- G. M. Bergman, *Homomorphisms on infinite direct products of groups, rings and monoids*, Pacific J. Math. 274 (2015), 451-495, [arXiv:1406.1932](https://arxiv.org/abs/1406.1932), Question 18; also Kourovka Notebook, Problem 21.11 ([arXiv:1401.0300](https://arxiv.org/abs/1401.0300), version of December 2026): "Can some or all groups of the following sorts be written as homomorphic images of nonprincipal ultraproducts of countable families of groups? (a) Infinite finitely generated groups of finite exponent. (b) For an infinite set X, the group of those permutations of X that move only finitely many elements." **Part (b): no, for every infinite `X` (Nilradical was first). Part (a): not all of them. Whether some of them are such images stays open.** (The words are those of the Kourovka Notebook. In the arXiv text of the paper, part (a) reads "An infinite finitely generated Burnside group?"; for this reading see the corollary.)
- S. M. Corson, *On homomorphic images of ultraproducts*, J. Algebra 681 (2025), 306-317, [arXiv:2503.09228](https://arxiv.org/abs/2503.09228), Question (B) in Section 3: "Is there a bounded torsion group which is not a ui-group?" (A ui-group is an image of a nonprincipal ultraproduct over the natural numbers; bounded torsion means finite exponent.) **Yes: the direct sum of infinitely many copies of `S_3`, of exponent 6.**

**The idea, for copies of S_3.** In `S_3` let `a = (2 3)` and `b = (1 2)`. The equation `H [a,H] b = 1` has no solution `H` in `S_3`. Take the elements `a_n`, `b_n` that are `a`, `b` in the `n`-th copy and trivial in the others, and look at the endless list

    h_0 = h_1 [a_0,h_1] b_0,    h_1 = h_2 [a_1,h_2] b_1,    h_2 = h_3 [a_2,h_3] b_2,    ...

In an image of an ultraproduct every such list has a solution. But the `n`-th equation makes `h_n` nontrivial in the `n`-th copy, and the equations before it do not touch this copy. So `h_0` is nontrivial in every copy, and it does not lie in the direct sum. Every step leaves a mark, and no other step removes it.

For permutations one needs a word that leaves a mark on five given points and changes nothing elsewhere, whatever the permutation `H` does with these points. There is one.

Compare: a direct sum of infinitely many copies of a finite *abelian* group is an image of such an ultraproduct (Bergman, in the paper above). So it matters that `S_3` is not abelian.

**What was known.**

- That images of nonprincipal countable ultraproducts solve endless lists of equations: such groups are called *Higman-complete* (W. Herfort and W. Hojka, *Cotorsion and wild homology*, Israel J. Math. 221 (2017), 275-290); for ultraproducts see Corson's paper. We know the first paper only from the second.
- Bergman's Corollary to Lemma "ultra": a group of permutations that has an element with exactly one infinite cycle is not such an image. This includes the full symmetric group.
- Corson: a direct sum of groups of finite, but unbounded, exponent is not such an image.
- G. R. Conner, S. M. Corson and C. Kent, *Homomorphisms from topological groups to inverse limits*, [arXiv:2607.01411](https://arxiv.org/abs/2607.01411): Grigorchuk's group is not, and other residually (bounded torsion) groups with abelian subgroups of infinite exponent are not. The three kinds of groups above are not covered: the first is not residually of this kind, and the other two have finite exponent.

**Status.** Proved in `finitary-symmetric-groups-are-no-ultraproduct-images-proof`. The proof is elementary and complete; only the corollary uses Adian's theorem, which we quote from memory (S. I. Adian, *The Burnside problem and identities in groups*, 1979). An AI agent wrote a first proof of part 1 for countable `X`. Its first AI reader found it correct, and also found the word for five points that settles all infinite `X`. The author then added parts 2 and 3. A second AI reader, who was not shown the first proof or its review, recomputed every step of the present proof by hand, tested the two words by computer, and found it correct. That reader also proposed the corollary. A few wordings and the corollary were added afterwards and have not been read again. No human expert has read it, and there is no formal proof. For items 2 and 3 and the corollary we found no earlier answer (item 1: see the top of the page) in sixteen web searches (of which we read only the summaries) and in the sources of the papers of Bergman, Corson, and Conner, Corson and Kent.

**Answered since.** All free Burnside groups with at least 2 generators whose exponent has an odd divisor of at least 665 are not such images: `countable-ultraproduct-images-obey-finite-counting`. This contains the corollary above.

**What stays open.** Is there an infinite finitely generated group of finite exponent that *is* such an image? Is the infinite finitary alternating group one? (Our word uses transpositions.) Corson's Question (A): if an image has elements of unbounded finite order and is a torsion group, does it contain a nontrivial divisible subgroup?

## Attempts

- The first version of this page (16 December 2026) answered part (b) without naming Nilradical. Our searches had not found its page.
