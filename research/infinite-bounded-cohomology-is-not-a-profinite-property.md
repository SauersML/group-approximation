---
rg: 2
id: infinite-bounded-cohomology-is-not-a-profinite-property
kind: claim
title: "Two finitely generated residually finite groups with the same finite quotients: the second bounded cohomology of one has infinite dimension, that of the other is zero"
distinct_from:
  tape-groups-multiply-bounded-classes: "That is the construction for a general group. This is its use for two arithmetic groups and the printed question on profinite completions."
---

**The question.** F. Fournier-Facio, *Profinite isomorphisms, stable commutator length, and fixed point properties*, [arXiv:2603.12095v2](https://arxiv.org/abs/2603.12095v2) (2026), last sentence of Remark 5.4: "It remains open whether having infinite-dimensional second bounded cohomology is a profinite invariant."

A property is a *profinite invariant* if for finitely generated residually finite groups `G` and `H` with isomorphic profinite completions it holds for both or for none. Isomorphic profinite completions means here the same as: `G` and `H` have the same finite quotients.

**Theorem. It is not.** There are finitely generated residually finite groups `G` and `H` with isomorphic profinite completions, such that `H_b^2(G; R)` has infinite dimension and `H_b^2(H; R) = 0`.

Both groups have no quasimorphisms at all, apart from bounded ones. So the difference is not seen by stable commutator length, which was the subject of Fournier-Facio's paper.

**The groups.** Echtler and Kammeyer ([arXiv:2305.18904](https://arxiv.org/abs/2305.18904)) found arithmetic groups with the same finite quotients for which `H_b^2` has dimension one and zero. We take two such groups which are also perfect: the integral spin groups of the two even unimodular quadratic forms of rank twelve and signatures (10,2) and (6,6). Over the `p`-adic integers the two forms are the same for every prime `p`. Over the real numbers they are not: only the first has a bounded class, because the symmetric space of signature (10,2) is hermitian. Then we apply the tape group functor of `tape-groups-multiply-bounded-classes`. It keeps the finite quotients equal, it keeps zero at zero, and it makes infinity from one.

**Search.** 16 December 2026: two web searches on profinite invariants and second bounded cohomology, the text of the two papers above and of Echtler, *Grothendieck Pairs, Functors and Profinite Invariants* ([arXiv:2610.38991](https://arxiv.org/abs/2610.38991)), and the index of this repository. We found no answer, and neither did the reader in six more searches. MathSciNet and zbMATH were not searched.

**The nearest printed thing** is Section 4.4 (p. 87-88) of Echtler's thesis, *Profinite Invariance and Bounded Cohomology* (Düsseldorf 2026, document 73966 of the university's document server). It is conditional. The real rank one form of `F_4` and the split form come from two algebraic groups over `Q` that are isomorphic over every `Q_p`. If the first group had the congruence subgroup property, against a conjecture of Serre, then there would be lattices in the two real groups with isomorphic profinite completions. For the lattice of rank one the exact part of `H_b^2` has infinite dimension, for the other lattice it is zero. Proposition 4.4.1 there says: this congruence subgroup property and the profinite invariance of the vanishing of the exact part, for lattices in simple Lie groups, cannot both be true. Of the thesis we read this section and the abstract, and we searched the rest for the words "infinite dimensional". We found no unconditional example for `H_b^2` there. This paragraph was added after the review.

**Status.** Proved in `infinite-bounded-cohomology-is-not-a-profinite-property-pf`. It rests on published theorems: the congruence subgroup property for these spin groups, the computation of `H_b^2` for lattices of higher rank (Burger and Monod; Monod and Shalom), and the classification of quadratic forms. One AI agent of the project who had not seen it before was asked to find an error. It checked every step by hand and found none; it read the theorem of Monod and Shalom in the original, but not the papers of Raghunathan and of Prasad and Rapinchuk. No human expert has read it.

**What stays open.** Is there a Grothendieck pair with this property, that is, can `H` be a subgroup of `G` such that the inclusion induces the isomorphism? Can both groups be finitely presented? In the same paper Fournier-Facio asks whether uniform perfectness (every element is a product of a bounded number of commutators) is a profinite invariant. The tape group does not help there: it is never perfect, since it maps onto `D`, and its subgroup `C(X,L)` has the same commutator width as `L`.
