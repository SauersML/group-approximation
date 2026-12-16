---
rg: 2
id: loch-ness-monster-group-has-index-two-subgroups
kind: claim
title: "The mapping class group of the surface of infinite genus with one end has subgroups of index 2, as many as it has subsets"
artifacts:
  - research/artifacts/infinite-surfaces/rings.svg
---

![Rings around a point of the surface. The k-th ring carries k different patterns, and the homomorphism asks how many of them occur an odd number of times](artifacts/infinite-surfaces/rings.svg)

Let `L` be the surface of infinite genus with one end and without boundary (the Loch Ness monster), and `Map(L)` the group of its orientation-preserving homeomorphisms up to isotopy.

**Orientation.** All statements on this page are about this group: only classes that preserve the orientation are in it. If the classes that reverse the orientation were admitted, then `Map(L)` would be a subgroup of index 2 in the larger group, and the question for the larger group would have an easy answer. The theorem says that `Map(L)` itself has a subgroup of index 2.

**Theorem.** `Map(L)` has a subgroup of index 2. More precisely, there are `2^(2^(aleph_0))` homomorphisms from `Map(L)` onto the group with two elements. All those that we construct are trivial on the mapping classes with compact support, so their kernels are dense and not open. The same holds for `L` with one puncture.

**Consequence.** The abelianization of `Map(L)` is not divisible. Domat and Dickmann had shown that it is a direct sum of a rational vector space of dimension `2^(aleph_0)` and a group `B` whose divisible subgroups are all torsion; so `B` is not zero.

**In plain words.** The symmetries of a surface with infinitely many handles can be divided into even and odd ones, such that even times odd is odd. No odd one can be found by looking at a bounded part of the surface: there every symmetry looks even. The sign is not given by a formula. It exists by the axiom of choice, like a sign for infinite sums.

**The idea.** Take infinitely many rings around a point, one behind the other. In the `k`-th ring choose `k` patterns (pieces of axes of pseudo-Anosov maps). For a symmetry `h` ask for each pattern whether it occurs an even or odd number of times on the way from a base point to its image under `h`. This gives `k` bits for the `k`-th ring. For a product of two symmetries the bits almost add up: on the triangle of the three ways only the places near its middle are wrong, and these are at most six, for every `k`. So if we neglect any bounded number of wrong bits, we have a homomorphism. And there is a symmetry for which all `k` bits in every ring are 1.

**The question.** Chandran, Patel and Vlamis, [Infinite-type surfaces and mapping class groups: open problems](https://www.patelp.com/uploads/2/5/7/9/25792573/inftypeproblems.pdf), Question 2.4: "Does the mapping class group of the Loch Ness monster surface have any proper finite-index subgroups? Does the abelianization have any torsion?" The theorem answers the first half with yes. That half is printed again as Problem 2.39 (b) in *K3: A New Problem List in Low-Dimensional Topology* (Baykur, Kirby and Ruberman, American Mathematical Society, 2026; [preliminary version](https://bpb-us-e2.wpmucdn.com/websites.umass.edu/dist/b/22144/files/2026/04/K3-problem-list-watermarked.pdf#page=117), p. 117). On the second half, and on who is credited with it, see `loch-ness-monster-abelianization-has-torsion`. The list of Chandran, Patel and Vlamis does not say whether its mapping class groups contain classes that reverse the orientation. We use the convention of Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), p. 1: "The mapping class group, denoted Map(S), of a surface S is the group of orientation preserving homeomorphisms of S up to isotopy".

**What was known.**

- Domat, with an appendix by Domat and Dickmann, *Big pure mapping class groups are never perfect*, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Theorem A.1: `Map(L)` has the abelianization described above. In particular it has many homomorphisms to the rational numbers. These give subgroups of countably infinite index, but none of finite index.
- Vlamis, *Three perfect mapping class groups*, New York J. Math. 27 (2021), 468-474, [arXiv:2012.05993](https://arxiv.org/abs/2012.05993), Theorem 1.1 and Corollary 1.2: if a Cantor set is removed from the sphere, the plane or the interior of the closed disc, the mapping class group has no proper subgroup of finite index. This does not contradict the theorem above. Those surfaces have genus 0, and the proof uses a theorem of Mann: every homomorphism from the groups of the first two surfaces to a separable topological group is continuous. For `L` this is false, as the homomorphisms of Domat and Dickmann show (p. 471 there).
- Patel and Vlamis, [arXiv:1703.02665](https://arxiv.org/abs/1703.02665), Proposition 4.6: the group of mapping classes with compact support has no finite quotients. This fits: our homomorphisms are trivial there.
- Discontinuous homomorphisms to finite groups were known for other surfaces: for some spheres with infinitely many punctures see Mann, [arXiv:2003.01173](https://arxiv.org/abs/2003.01173), Examples 2.2 and 2.3 (p. 2 and 3), who applies an ultrafilter to permutations of the ends, while `L` has only one end; and for surfaces with infinitely many ends of infinite genus see Dickmann, [arXiv:2306.02599](https://arxiv.org/abs/2306.02599). There, Corollary 1.1 says that for discs with handles, which have noncompact boundary, there are no proper subgroups of finite index. On half-planes with handles in `L` our homomorphisms are therefore trivial.
- Palmer and Wu, *Big mapping class groups with uncountable integral homology*, [arXiv:2212.11942](https://arxiv.org/abs/2212.11942), find torsion in the abelianization for genus 2.
- The tools are not new: the projection axioms of Bestvina, Bromberg and Fujiwara, in the exact form of [arXiv:1711.08722](https://arxiv.org/abs/1711.08722), and counting of patterns as for quasimorphisms. A quasimorphism to the integers is only known up to a bounded error, which destroys parity. With many patterns in each ring the error is a bounded number of wrong bits instead, and parity survives.

**What stays open.**

- Is there torsion of odd order in the abelianization of `Map(L)`?

The first version of this page asked two more questions. Does the abelianization have torsion? Yes, elements of order 2, see `loch-ness-monster-abelianization-has-torsion`. It also asked whether every finite quotient of `Map(L)` is abelian. The answer is no: every finite group is a quotient, see `loch-ness-monster-group-maps-onto-every-finite-group`.

**Status.** Proved in `loch-ness-monster-group-has-index-two-subgroups-proof`. Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader found that one reference (finiteness of large projections) had a constant that depends on the surface, which is not enough. This is repaired with a direct argument that the reader proposed, and so are its smaller points; it has not read the repaired text. A second AI reader, who checked the theorem on finite quotients, read the repaired argument and found it correct; two clauses were added after that. The review, with attempts to contradict the theorem, is in `research-reviews/loch-ness-monster-group-has-index-two-subgroups-proof.md`. Searched on 16 December 2026 with WebSearch (finite-index subgroups, finite quotients, abelianization and torsion for big mapping class groups and the Loch Ness monster surface) and in the papers named above: we found no earlier answer to the first half of the question. The [problem list of the American Institute of Mathematics](http://aimpl.org/genusinfinity/4/) on surfaces of infinite type asks for finite non-abelian quotients of `PMap(S)` or `Map(S)` (Problem 4.35).
