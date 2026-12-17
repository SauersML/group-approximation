# What is left

*16 December 2026. The honest end of [the map](ga-field-map-2026-12-15.md).*

**How did it go?** The questions that started this field are answered, almost all of them in 2026, and mostly not by us. Not every group is sofic, hyperlinear or MF. Hyperlinear is more than sofic. A local rule can lose nothing and still miss a pattern. Thompson's groups and all groups with one relator are sofic. [The theorems of 2026](theorems-of-2026.md) says who proved what. This repository added examples, shorter proofs, some proofs in Lean, and answers to smaller printed questions; the map has a row for each.

**What is left?** Our tables still have many cells with the word "open". They are not independent. We went through them and asked: which answer would settle which others? Eight questions stand behind most of the cells. A list at the end has the cells that hang on none of them.

![Eight questions, the cells that hang on them, and the arrows between them](what-is-left.svg)

*A solid arrow means: one answer at its tail, the one that the table of arrows names, settles the cell at its head or a part of it, and there is a proof, here or on the linked page. A dashed arrow is not proved. The numbers are those of the table of arrows.*

**Words.** *Sofic*: finite permutations imitate the group. *Hyperlinear*: unitary matrices do, with errors that are small on average. *MF*: unitary matrices do, with errors that are small in the worst direction. A group *forgives small mistakes* for one of these ways of measuring if every good imitation is close to one without mistakes; here it may first be made a little larger. Books say *flexibly stable*. A group is *residually finite* if each element other than 1 survives in some finite quotient. It is *hyperbolic* if its [triangles are thin](thin-triangles.md). It has *property (T)*, or is *rigid*, if in every action by rotations a vector that is nearly fixed is [near a fixed one](almost-at-rest.md). A *lattice* is a discrete subgroup that comes back near every place of a larger continuous group, as the integers do in the line; `SL_d(Z)`, the integer matrices with determinant 1, is one, and so is `Sp(2g,Z)`, those that respect a certain area form in dimension `2g`. "Bad" in the picture means: not hyperlinear. More is in [step 6 of the reading order](learn-from-zero.md) and on the page [Which groups forgive small mistakes?](new-branches/which-groups-forgive-small-mistakes.md)

## A. Can a finite hidden part spoil a group?

**The question.** Let `G` be a group and `N` a finite cyclic normal subgroup such that `G/N` is hyperlinear. Is `G` hyperlinear?

**Who asked.** Arzhantseva, Berlai, Finn-Sell and Glebsky, [arXiv:1802.04688](https://arxiv.org/abs/1802.04688), Question 4.1 (2018). They ask it for sofic groups too, and write that even `|N| = 2` seems to be open.

**What is known.**
- For *sofic* the answer is no, given [Thom's preprint](https://arxiv.org/abs/2612.24298) of December 2026: take Deligne's extensions of `Sp(2g,Z)`, `g ≥ 5`, by a cyclic group of order at least 3. They give order 2 as well: let `E` be the extension by `Z`; by the same preprint `E/4Z` is not sofic, and `E/2Z`, its quotient by a subgroup of order 2, is residually finite. Other examples for order 2 are [double covers](../research/double-covers-over-z-inverse-p-are-nonsofic.md).
- For *MF* the answer is [no](../research/mf-passes-down-but-not-up-along-finite-kernels.md), already for order 2, [even if `G/N` is residually finite](../research/rf-group-with-non-mf-finite-central-extension.md).
- For *hyperlinear* the way down is [known](../research/central-quotients-preserve-hyperlinearity.md): if `G` is hyperlinear, so is `G/N` (for `N` in the centre see the link; the general case is note (m) on [this page](change-of-clothes.md)). The way up is known if [`G` is MF](../research/mf-hyperlinear-of-finite-normal-quotient.md), and for central `N` if `G/N` is `SL(n,Z)` or belongs to one of several other classes (Chakraborty and Flores, [arXiv:2609.40246](https://arxiv.org/abs/2609.40246), a preprint).
- Thom's preprint says on p. 11 that A. Dogon has proved a theorem on `Sp(16,Z)` from which the answer no follows by arrow 1. The proof is not public yet. It would give the answer no for `|N| = 2` too, and for every prime order:
- *From `Z` to order `p`.* Let `E` be a countable group that is not hyperlinear, with an infinite cyclic central subgroup `C` such that `E/C` is hyperlinear, and let `p` be a prime. Then for some `k ≥ 1` the group `E/p^k C` is not hyperlinear, but its quotient by the subgroup `p^(k-1) C / p^k C` of order `p` is. *Proof.* `E` embeds in the product of the groups `E/p^k C`, `k ≥ 0`, so one of them is not hyperlinear. Take the smallest such `k`. ∎ The same holds for sofic groups. The idea is not new: the authors of the question use it after Question 4.1, and Dogon and Vigdorovich ([arXiv:2506.20843](https://arxiv.org/abs/2506.20843), Theorem 1.3) for finite kernels. A second AI agent has read this proof: correct.

**Why our tools stop.** To show that a group is not hyperlinear we copy a noncommuting pair to many places at once, or we use a very rigid subgroup. We know no group that is bad only because of a finite part, and a no to A is just such a group. The only way that we know to recognize one is to know *all* imitations of the quotient, and this is question B.

**What an answer gives.** A no fills six cells of our table [What survives a change of clothes](change-of-clothes.md) at once (arrow 2). It would say that a drawing of the group without labels does not show whether matrices can imitate it. A yes would be a new way to build imitations, and by arrow 1 no `Sp(2g,Z)` with `g ≥ 2` would forgive small mistakes of matrices.

**A sister question.** *Has some `Sp(2g,Z)`, `g ≥ 2`, a finite central extension that is not MF?* Our examples for MF were built for the purpose and say nothing about these classical groups. Bachner, Dogon and Lubotzky ([arXiv:2508.17392](https://arxiv.org/abs/2508.17392)) have a conjecture from which such examples among related groups follow. If the answer to A is no because of a finite central extension of `Sp(2g,Z)`, then the answer here is yes (arrow 3).

## B. Do the great lattices forgive small mistakes?

**The question.** For matrices: is some `SL_d(Z)` with `d ≥ 3`, or some `Sp(2g,Z)` with `g ≥ 2`, flexibly stable in the normalized Hilbert-Schmidt norm? For permutations: are `SL_3(Z)` and `Sp_4(Z)` flexibly stable?

**Who asked.** Dogon and Vigdorovich, [arXiv:2506.20843v1](https://arxiv.org/abs/2506.20843v1), Problem 1.3 (2025), for matrices and all higher rank lattices. The flexible notion is from Becker and Lubotzky, [arXiv:1809.00632](https://arxiv.org/abs/1809.00632) (2018). Bowen and Burton, [arXiv:1906.02172](https://arxiv.org/abs/1906.02172) (2019), derived a nonsofic group from it for permutations and `d ≥ 5`, and did not know whether `d = 3, 4` is possible.

**What is known.** Without enlarging the matrices or the set the answer is no (Becker and Lubotzky). For permutations it is yes for `SL_d(Z)`, `d ≥ 6`, and `Sp(2g,Z)`, `g ≥ 5` (Thom's preprint); `d ≥ 4` and `g ≥ 3` are announced there. For matrices no case has a public proof.

**Why our tools stop.** Thom's proof first repairs the simplest elements, those that add a multiple of one row to another. It uses that each of them commutes with a large rigid subgroup, which works on other rows. In `SL_3(Z)` and `Sp_4(Z)` there is no infinite subgroup of this kind. For matrices there is a further problem: a point is moved or not, but a vector can be moved a little, and little errors can add up.

**What an answer gives.** Arrows 1, 4, 5 and 9, and perhaps 10. It is the question with the most arrows.

## C. Can matrices imitate every hyperbolic group?

**The question.** Is every hyperbolic group hyperlinear? Is every one MF?

**Who asked.** Douglas and Mghirbi list the first one as open for a group of OpenAI (*Non-soficity of OpenAI's torsion-free hyperbolic group*, version 1.2.1, Section 7, 2026). It is a child of a question of Gromov, whether every hyperbolic group is residually finite. We found no older place in print.

**What is known.** Some hyperbolic groups are not residually finite (OpenAI, September 2026), and some are [not sofic](../research/nonsofic-hyperbolic-group.md) (Sandhu and Thom; Douglas and Mghirbi). There is an exact translation: some hyperbolic group is not hyperlinear [if and only if](../research/nonhyperlinear-hyperbolic-iff-stable-quotientless.md) some hyperbolic group that is not residually finite forgives small mistakes of matrices (arrow 6).

**Why our tools stop.** Copying needs two noncommuting pairs that commute with each other. In a hyperbolic group elements that commute lie almost on one line, so [there is no room for this](../research/three-rooms-contain-a-free-group.md). The known hyperbolic groups that are not sofic fail because dimensions over a finite field do not add up. Over the complex numbers dimensions add up in every group ([step 9 of the reading order](learn-from-zero.md)), so this argument says nothing about unitary matrices.

**What an answer gives.** In the usual models of random groups almost every infinite group is hyperbolic, so a yes would be a theorem on typical groups. A no would also settle whether a group that is not hyperlinear can have only elements of finite order, or finite exponent, or no free subgroup of rank 2 (arrow 8). A yes would show that hyperlinear groups need not count correctly in the sense of question G (arrow 16).

Not pursued by us.

## D. Is a proper action on a Hilbert space enough?

**The question.** A countable group has the *Haagerup property* if it acts on a Hilbert space by maps that keep distances, so that for each `R` only finitely many elements move a given point by less than `R`. Is every such group sofic? Hyperlinear? MF?

**Who asked.** Pestov, [arXiv:0804.3968](https://arxiv.org/abs/0804.3968), Question 9.5 (2008), for sofic and hyperlinear.

**What is known.** Amenable groups and free groups have the property and are fine in all three senses. Thompson's group `V` has it and is sofic (a preprint); whether `V` is MF is open.

**Why our tools stop.** Of the [three reasons](new-branches/only-two-reasons.md) that we know for a group not to be sofic, the first is that it is copied too cheaply. In a group with the Haagerup property [`N` copies cost at least about `√N`](../research/haagerup-groups-pay-sqrt-n-for-copies.md), for the kind of subgroup that our criterion uses, and this is too much for it. The second needs an infinite rigid subgroup, and there is none. The third, dimensions over a finite field that do not add up, is not excluded. In the other direction nobody knows how to turn the action into permutations: the proof for `V` is special. One thing is [not checked](which-classes-are-safe.md): whether one of the known groups in which every nontrivial finitely generated subgroup maps onto the integers, and which are not hyperlinear, has the Haagerup property. If so, the answer to D is no. There is also [one group](../research/bi-orderable-haagerup-group-with-invisible-centre.md) that has the Haagerup property and an order from both sides, and a central element that dies in every finite, solvable or amenable quotient. We do not know whether it is sofic or hyperlinear. If it is not, the answers to D and to E are both no.

**What an answer gives.** A yes gives finite models to all groups that act properly on a CAT(0) cube complex, in one stroke. A no is a [fourth reason](../research/haagerup-groups-without-broken-laws-are-sofic.md), or the third one in a new place. Arrows 12 and 13.

## E. Does an order that is respected from both sides protect a group?

**The question.** A group is *bi-orderable* if it has a total order such that `a < b` implies `cad < cbd`. Is every bi-orderable group sofic, or at least hyperlinear?

**Who asked.** We found no place in print. For the larger class of groups with an order respected from one side, Goldbring, Kunnawalkam Elayavalli and Lodha, [arXiv:2006.14048](https://arxiv.org/abs/2006.14048), Corollary 1.3.7, state that either all are sofic or the typical one is not.

**What is known.** With an order from one side a group can fail to be hyperlinear, even if [every nontrivial finitely generated subgroup maps onto the integers](../research/fp-locally-indicable-group-that-is-not-hyperlinear.md). A bi-orderable group can [fail to be MF](../research/bi-orderable-group-that-is-not-mf.md), even if it is sofic.

**Why our tools stop.** Our criterion needs a central element `c ≠ 1`, and in a bi-orderable group [it forces `c = 1`](../research/locally-indicable-group-that-is-not-hyperlinear.md). A yes cannot come from finite or amenable quotients alone, since [one such group](../research/lodha-moore-group-is-bi-orderable-and-not-lea.md) has finite pieces that fit into no amenable group. [Another one](../research/bi-orderable-haagerup-group-with-invisible-centre.md) has a central element that dies in every finite, solvable or amenable quotient; it tests D and E at once. What was tried is on [the page of the question](../research/bi-orderable-groups-are-hyperlinear.md).

**What an answer gives.** The last step of a ladder on which every other step was climbed this year: torsion-free, unique products, order from one side. A yes also settles the maps of the line with finitely many linear or projective pieces (arrow 14).

## F. Can finite groups imitate everything, if any distance is allowed?

**The question.** A group is *weakly sofic* if finite groups imitate it, each with some distance that does not change under multiplication from either side. Is every group weakly sofic?

**Who asked.** Glebsky and Rivera, [arXiv:0709.0026](https://arxiv.org/abs/0709.0026) (2008). Their Conjecture 4.5 says no.

**What is known.** It is the last class without an example outside. The answer is no exactly if some simple group with two generators has [no imitation by matrices over finite fields](../research/non-weakly-sofic-iff-non-finite-field-linear-sofic-group.md), with rank as the distance. Four of the twenty comparisons between sofic, hyperlinear, MF, weakly sofic and linear sofic over the complex numbers [are still open](../research/approximation-classes-have-only-known-inclusions.md). Two of them hang on F, and examples for these two would settle all four (arrow 15).

Not pursued by us.

## G. Who can count?

**The question.** A *local rule* recolours a group with finitely many colours; the new colour at a place depends on the old colours nearby. Suppose that it never merges two patterns. Does it reach every pattern if the group is hyperlinear? If it is MF? If it is weakly sofic, or linear sofic over a field?

**Who asked.** Gottschalk (1973) for all groups. Gromov and Weiss proved it for sofic groups. Pestov remarks in 2008 (arXiv:0804.3968, Section 6) that a counterexample would give groups that are not sofic, "though perhaps not necessarily non-hyperlinear". We found no place that asks it for the four classes one by one.

**What is known.** For all groups the answer is no (OpenAI, September 2026), and [some hyperbolic groups](../research/direct-finiteness-fails-in-every-positive-char.md) are counterexamples (Mghirbi and Douglas, a preprint). Nobody knows whether these are hyperlinear. But some groups that are not hyperlinear [still have the property](../research/fp-surjunctive-nonhyperlinear-group-exists.md). For each of the four classes [the question is open](../research/only-soficity-forces-surjunctivity.md).

**Why our tools stop.** The proof for sofic groups counts the patterns on a finite set. If only matrices are given, there is no set, and nothing to count.

**What an answer gives.** A yes would be the first theorem of this kind that uses matrices in place of points. A yes for hyperlinear groups also gives a hyperbolic group that is not hyperlinear (arrow 16). A no for one of the classes would show that its kind of imitation is not enough for counting.

## H. Which Lie groups can be imitated?

**The question.** Take a connected simple Lie group and forget its topology. Is it sofic exactly if it is a group of matrices? Is it hyperlinear exactly then?

**Who asked.** In this form it is a question of this project. For imitations that respect the topology Bowen and Burton, [arXiv:2106.09118](https://arxiv.org/abs/2106.09118), Section 4.1 (2021), ask four questions.

**What is known.** For sofic the answer is [yes if the real rank is at least 6](../research/simple-lie-group-of-rank-six-is-sofic-iff-linear.md), given Thom's preprint, and mostly in rank 5. For example the universal cover of `SL(6,R)` is not sofic. So a connected Lie group can be as bad as a discrete one. In the sense of Bowen and Burton too: [there is one](../research/connected-lie-group-that-is-not-sofic.md) that is not sofic. This answers their Problem 4, and Problem 1 already for connected Lie groups. Groups of matrices are always sofic, so also hyperlinear. Open are, for sofic, real rank 1 to 4 and the Lie algebras `so(p,5)`, `p ≥ 5`; for hyperlinear, every group that is not one of matrices; and their Problems 2 and 3.

**Why our tools stop.** The proofs for simple groups go through arithmetic subgroups, with entries in `Z` or `Z[1/p]`, and through Thom's theorem. In small rank, and for matrices, its analogue is missing; for `Sp(2g,Z)` this is question B again.

**What an answer gives.** A test by eye: look whether the group is one of matrices. Arrows 9 and 11.

## The arrows

| | If | then | Proof |
|---|---|---|---|
| 1 | some `Sp(2g,Z)`, `g ≥ 2`, forgives small mistakes of matrices (B) | the answer to A is no, with a residually finite `G/N` and central `N` | Dogon and Vigdorovich, arXiv:2506.20843, [quoted here](../research/hs-stability-forces-nonhyperlinear-central-extension.md) |
| 2 | the answer to A is no | six cells for "hyperlinear" are "no": commensurable up to finite kernels, same bare Cayley graph, uniform lattices in one group, orbit equivalent, measure equivalent, quasi-isometric | [the table](change-of-clothes.md), note (m) |
| 3 | the answer to A is no because of a finite central extension of some `Sp(2g,Z)`, `g ≥ 2`; by arrow 1 this follows from B | this extension is not MF | below |
| 4 | some `SL_d(Z)`, `d ≥ 3`, forgives small mistakes of matrices (B) | five of the six cells of arrow 2, all but the first | [page](../research/hyperlinearity-not-visible-in-unlabelled-cayley-graphs.md), no second reader |
| 5 | `SL_3(Z)` forgives small mistakes of permutations (B) | `SL_3(Z)` has a measure-preserving action that is not sofic | [page](../research/sl3z-nonsofic-action-from-stability-in-finite-actions.md); a [weaker property](../research/sl3z-is-stable-in-finite-actions.md) of `SL_3(Z)` is enough |
| 6 | some hyperbolic group that is not residually finite forgives small mistakes of matrices | some hyperbolic group is not hyperlinear (C), and conversely | [page](../research/nonhyperlinear-hyperbolic-iff-stable-quotientless.md) |
| 7 | a free Burnside group with at least two generators and large odd exponent is not hyperlinear | some hyperbolic group is not hyperlinear (C) | [page](../research/nonsofic-free-burnside-gives-nonsofic-hyperbolic-group.md) |
| 8 | some hyperbolic group is not hyperlinear (C) | some infinite group of finite exponent is not hyperlinear. It has only elements of finite order, and no free subgroup of rank 2 | below |
| 9 | some `Sp(2g,Z)`, `g ≥ 2`, forgives small mistakes of matrices (B) | Deligne's extension for this `g` is not hyperlinear, so neither is the universal cover of `Sp(2g,R)` (H) | Dogon, arXiv:2211.10492, [quoted here](../research/dogon-sp2g-weak-ucp-nonhyperlinear.md); he uses a notion of stability that is equivalent for these groups |
| 10 | `Sp_4(Z)` forgives small mistakes of permutations (B) | Deligne's extensions for `g = 2` are not sofic | **not proved.** One needs [one more inequality](../research/stable-finite-actions-extension-sofic-iff-class-norm-vanishes.md), a lower bound on all finite actions |
| 11 | Deligne's extension of `Sp(2g,Z)` by `Z` is not sofic, or not hyperlinear, for some `g` | the same holds for every larger `g`, and for the universal cover of `Sp(2g,R)` (H) | [page](../research/deligne-cover-hyperlinearity-is-monotone-in-genus.md); the extension is a subgroup of the cover. This settles one family of groups in H |
| 12 | every group with the Haagerup property is sofic (D) | so are all lattices in products of two locally finite trees, among them the simple ones of Burger and Mozes and [Radu's group](../research/radu-bmw-lattice-sofic.md) | such a lattice acts properly on the product, a CAT(0) cube complex, so it has the property (classical) |
| 13 | Thompson's group `V` is not MF. For this it is enough that the lifts of the circle group `T` to the line form a group that is not MF | the answer to D for MF is no | `V` has the Haagerup property (Farley); for the second sentence see [this page](../research/lifted-thompson-t-mf-radical-dichotomy.md) |
| 14 | every bi-orderable group is sofic, or hyperlinear (E) | so are all groups of increasing homeomorphisms of the line with finitely many linear or projective pieces | below |
| 15 | some hyperlinear group is not weakly sofic, or some MF group is not | the answer to F is no. Both together settle all four open comparisons | [page](../research/approximation-classes-have-only-known-inclusions.md) |
| 16 | every hyperlinear group is surjunctive, that is, the answer to G for hyperlinear groups is yes | some torsion-free hyperbolic group is not hyperlinear (C), and it has cohomological dimension 2 | [some torsion-free hyperbolic groups](../research/direct-finiteness-fails-in-every-positive-char.md) with a finite 2-dimensional classifying space are not surjunctive (preprint of Mghirbi and Douglas) |

The groups behind arrow 16 give the same for the other classes in G: if all of these groups are MF, or weakly sofic, then the answer to G for this class is no. Between C, D, E, F and G we know no other arrow.

**Proof of 3.** Let `E` be the extension; it is not hyperlinear. Its quotient `Sp(2g,Z)` is residually finite, so it is hyperlinear. If `E` were MF, then `E` would be hyperlinear, [by a result of Bachner, Dogon and Lubotzky](../research/mf-hyperlinear-of-finite-normal-quotient.md). QED

**Proof of 8.** By the theorem behind arrow 6 there is an infinite hyperbolic group `H` with property (T) that has no homomorphism to a hyperlinear group except the trivial one. It is not virtually cyclic, because an infinite virtually cyclic group does not have property (T). By a theorem of Ivanov and Olshanskii (Trans. Amer. Math. Soc. 348 (1996), 2091-2138) there is a number `n ≥ 1` such that the quotient `Q` of `H` by all `n`-th powers is infinite. If `Q` were hyperlinear, the map from `H` to `Q` would be trivial, and `Q` would have one element. So `Q` is not hyperlinear. Each element of `Q` has an order that divides `n`, and a free group of rank 2 has elements of infinite order. QED

**Proof of 14.** Let `f ≠ 1` be such a homeomorphism. It has finitely many pieces, and on each piece it is the identity or has at most two fixed points. So the set of points that `f` moves has finitely many components; let `I(f)` be the leftmost one. On `I(f)` either all points move to the right, and we call `f` positive, or all move to the left. Exactly one of `f` and `f⁻¹` is positive. If `f` and `g` are positive, so is `fg`: to the left of `I(f)` and `I(g)` nothing moves, and right after that `f` and `g` move points to the right or not at all, and at least one of them moves them. If `f` is positive and `h` is increasing, then `I(hfh⁻¹) = h(I(f))`, and there points move to the right again. So "`f < g` if `gf⁻¹` is positive" is a total order respected from both sides. QED (This order is well known.)

## Cells that hang on none of the eight

| Open | What is near |
|---|---|
| Is every group with one relator MF? | all are [sofic](../research/one-relator-groups-sofic.md) (Son, preprint) |
| Two torsion-free groups with the same bare Cayley graph, only one of them sofic. One pair settles [three cells](change-of-clothes.md) | exists with torsion, and [up to bi-Lipschitz maps](../research/torsion-free-bilipschitz-pair-only-one-sofic.md) |
| A group with 2 to 12 relators that is not hyperlinear | exists [with 13](../research/nonhyperlinear-groups-with-few-relators.md), not with one |
| A group that acts faithfully on a tree of degree 3 to 9 and is not hyperlinear | exists [in degree 10](../research/tree-group-of-degree-ten-is-not-hyperlinear.md) |
| A group of C¹ maps of an interval that is not hyperlinear | exists for [continuous maps](how-smooth-can-a-bad-group-be.md) |
| A group that is not hyperlinear, although all its proper subgroups are | exists [for sofic](../research/ersoy-nonsofic-tarski-monsters.md) (Ersoy, preprint). It hangs on C in part: a torsion-free hyperbolic group, not cyclic, without nontrivial homomorphisms to hyperlinear groups has a quotient of this kind |
| Is every action of `F_2 x F_2` that preserves a probability measure sofic? | a yes would make [Radu's group sofic](../research/radu-bmw-lattice-sofic-from-f2xf2-paunescu-class.md) |
| Is [Higman's group](../research/higman-group-is-sofic.md) with four generators sofic? | [yes with five or more](../research/higman-groups-on-five-or-more-generators-are-sofic.md) |
| How hard is it to recognize sofic and hyperlinear groups from finitely many relations? | [exact answer for MF](ga-field-map-2026-12-15.md), row 6.4 |

Rows of the map whose last column says only "Open" are not pursued by us.

Strong convergence, where not only traces but all norms must be right, has its own table with its own central question, the product of two free groups: [Who is heard?](who-is-heard.md)

## If you want to choose one

B has the most arrows, and one half of it is done for large `d` and `g`: the half with permutations. In D a yes would be the most useful answer of all. In E we found the least literature.

## How sure is this?

"Open" means that our pages and our searches, last on 16 December 2026, show no answer. We read the wording of the questions of A, B and H and of the papers of Bowen and Burton in the papers themselves, and so those of D and G in Pestov's guide; the wording of F and of Corollary 1.3.7 we have from our own pages. Thom's paper and all other papers of 2026 are preprints. The proofs of arrows 3, 8 and 14 are short and written here; the other proofs are on the linked pages, some of which have had no second reader. The list of cells was made by hand from [the map](ga-field-map-2026-12-15.md), [change of clothes](change-of-clothes.md), [which classes are safe](which-classes-are-safe.md), [which properties a bad group can have](which-properties-can-a-bad-group-have.md) and [how smooth it can be](how-smooth-can-a-bad-group-be.md), so a cell may be missing.

## Who has checked this page

Written by one AI agent. One other AI agent read it once, compared arrows 1, 2, 4 to 7, 9 to 11, 13 and 15 with their pages, checked the proofs of 3, 8 and 14 line by line, and found them right. (Arrow 12 rests on a classical fact that it did not look up.) It also found six false sentences around them, one of them a question that was already answered on another page, and one missing arrow (number 16). All this is repaired; the repairs were not reread. The papers behind arrows 1, 8 and 9 were not read again for this page, only our quotations of them. No human expert has read it.
