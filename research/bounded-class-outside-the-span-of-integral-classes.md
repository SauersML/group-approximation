---
rg: 2
id: bounded-class-outside-the-span-of-integral-classes
kind: claim
title: A finitely generated group with a bounded real class of degree two that is no real combination of integral classes
---
**Which question this answers, and which not.** This is not the main question of Frigerio and Sisto ([arXiv 2003.01146](https://arxiv.org/abs/2003.01146), Question 1.1; the numbers here are those of the journal, and the arXiv version has 1, 2 and 16 for 1.1, 1.2 and 1.16). That one asks whether the Euler class of a quasi-isometrically trivial central extension is always bounded; in other words, for a finitely generated group G, whether every weakly bounded class in H²(G; ℤ) is bounded. The authors answered it themselves, with no, by a finitely generated group (Theorem 1.2), and D. Ascari and F. Milizia did by a finitely presented group ([arXiv 2207.03972](https://arxiv.org/abs/2207.03972), Theorem 1.1). This page answers only their Question 1.16: is each bounded real class a real combination of bounded integral classes, and is the same true for weakly bounded classes? No, for both.

**Definitions.** A class in Hⁿ(G; ℝ) is *integral* if it is in the image of Hⁿ(G; ℤ). It is *bounded* if it has a bounded cocycle, and *weakly bounded* if it has a cocycle ω for which ω(G, g_2, …, g_n) is a bounded set for all fixed g_2, …, g_n. Bounded classes are weakly bounded.

**Statement.** Let G be the group with generators a_1, a_2, a_3, a_4, t and the relators

r_i = [tⁱa_1t⁻ⁱ, a_2] · [tⁱa_3t⁻ⁱ, a_4], i = 1, 2, 3, …

1. There is a bounded class α in H²(G; ℝ) that is not in the ℝ-linear span of the integral classes.
2. For every n ≥ 4 there is a finitely generated group with a bounded class in Hⁿ( · ; ℝ) that is not in the ℝ-linear span of the integral classes. For every n ≥ 2 there is a countable group with this property.

**The question it answers.** R. Frigerio and A. Sisto, *Central extensions and bounded cohomology*, Annales Henri Lebesgue 6 (2023), 225–258, [arXiv 2003.01146](https://arxiv.org/abs/2003.01146), Question 1.16 on page 231 (Question 16 in the arXiv version):

- (1) Does every bounded class in Hⁿ(G; ℝ) belong to the ℝ-linear span of the integral bounded classes?
- (2) Does every weakly bounded class in Hⁿ(G; ℝ) belong to the ℝ-linear span of the weakly bounded integral classes?

Both answers are no, already for n = 2 and a finitely generated group. The question is printed for all groups G, and for countable groups the answer takes a few lines: a free product of countably many surface groups has a bounded class whose values on the surfaces are linearly independent over ℚ. The finitely generated case is the point of this page. **Finitely presented groups:** in degree 2 the answer to (1) is no as well, by another group: `simplicial-volumes-of-one-group-accumulate-at-zero`. In every degree n ≥ 3 both answers are no: `bounded-classes-outside-integral-span-every-degree` (by pal-scout). In degree 2 the answer to (2) is no too: `weakly-bounded-classes-not-rational-degree-two`. For (1) there are also finitely presented examples with finitely generated homology in every degree n ≥ 2; for n = 3 see `bounded-classes-of-degree-three-not-rational`. The group G of this page is not finitely presented, because H_2(G; ℚ) has infinite dimension: with finitely many classes c_i up to linear dependence the values of α could not be linearly independent over ℚ. The class α is bounded, and it is not even in the span of all integral classes.

**Idea.** Each relator r_i is the image of a closed surface of genus two, so it gives a homology class c_i. For every m there is a homomorphism from G to a wreath product of a surface group with ℤ/m. It sees the surface c_i if m divides i, and otherwise it does not see it at all. This gives for every m a bounded class with the value 1 on c_i for m | i and the value 0 for the other i. An infinite sum of these classes with small coefficients is still bounded. Its values on c_1, c_2, … can be made linearly independent over ℚ. A finite real combination of integral classes cannot have such values.

**What stays open.** If H_n(G; ℝ) has finite dimension, for example if n = 2 and G is finitely presented, the argument of this page gives nothing. For finitely presented groups G with this property, C. Löh (*The spectrum of simplicial volume with fixed fundamental group*, [arXiv 2205.14877](https://arxiv.org/abs/2205.14877), Theorem 1.7 and the remark after it) shows that (1) is equivalent to a gap at zero for the ℓ¹-seminorm on integral homology classes, and for n ≥ 4 also to a gap for the simplicial volumes of manifolds with fundamental group G. That paper states this case as open. For n = 2 and for every n ≥ 4 the answer to (1) is no: `simplicial-volumes-of-one-group-accumulate-at-zero`. Frigerio and Sisto wanted (2) in order to show that exactness of Hⁿ_b → Hⁿ → Hⁿ_(∞) over ℤ implies exactness over ℝ. We do not decide whether this implication holds. It cannot be proved in this way: the answer to (2) is no here, and for finitely presented groups by `weakly-bounded-classes-not-rational-degree-two`.

**A shorter way to (2) alone** (remark of the referee). For the group G = F/N of Section 4 of Frigerio and Sisto, take bounded real numbers α_i that are linearly independent over ℚ, and the homomorphism N → ℝ that is trivial on [F, N] and has the value α_i on their relator r_i. By their Proposition 4.7 it is bounded by a constant times the word length, so its class is weakly bounded, by part 1 of `undistorted-central-subgroup-splits-off-coarsely`. It is not in the span of the integral classes, by the same argument as here. For (1) one needs a bounded class, and for this we use the wreath products.

**Search for earlier answers (2026-12-16).** We searched the text of nine papers that cite Frigerio and Sisto, made one web search and one search of arXiv abstracts, and looked at the titles in our own graph. This was a short search. We found no earlier answer, and neither did the referee.

**Attempts: earlier wording.** Until 16 December 2026 this page opened with the definitions and did not mention Question 1.1 of Frigerio and Sisto. This could be read as if their main question were answered here. It also said: "One case is left open for finitely presented groups: (2) in degree 2." This case has been answered since then, see above.
