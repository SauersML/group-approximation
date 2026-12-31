---
rg: 2
id: even-rank-one-lattices-are-measure-equivalence-rigid
kind: claim
title: "Measure equivalence rigidity for the full isometry groups of real hyperbolic 2k-space and complex hyperbolic k-space, k >= 3, without integrability"
artifacts: []
distinct_from:
  quaternionic-lattices-are-measure-equivalence-rigid: "That page has the statement for Sp(n,1) and F_4(-20), where integrability is automatic, and for all rank one spaces of real dimension at least 4 under the assumption of integrability. Here nothing is assumed about integrability, for real hyperbolic spaces of even dimension at least 6 and complex hyperbolic spaces of complex dimension at least 3."
---

## Theorem

Let `H` be real hyperbolic space of even dimension at least 6, complex hyperbolic space of complex dimension at least 3, quaternionic hyperbolic space of quaternionic dimension at least 2, or the Cayley hyperbolic plane. Write `G = Isom(H)` for its full isometry group.

**Every countable group measure equivalent to a lattice in `G` admits a homomorphism to `G` with finite kernel and lattice image.** Neither the given lattice nor the image is required to be cocompact. There is no integrability assumption.

In fact `G` is taut. Every measure equivalence coupling of `G` with itself admits a unique measurable map to `G`, up to null sets, equivariant for left and right translation. The conclusion concerns the full group. In particular, a lattice in `SU(k,1)` projects with finite kernel to a lattice in `PU(k,1)`, which has index two in the full complex hyperbolic isometry group. The conclusion allows antiholomorphic isometries.

[Read the proof](even-rank-one-lattices-are-measure-equivalence-rigid-proof.md). For an ergodic self-coupling of a torsion-free cocompact lattice in the identity component, the natural map has an integer degree. Its pullback on middle-dimensional L² harmonic forms multiplies the integral pairing by that degree. Step 4 proves that the projected pullbacks with bounded coefficients span a dense subspace. Since the pairing is nondegenerate, the degree cannot be zero. The proof uses [Lemmas 1–4 of the companion proof](quaternionic-lattices-are-measure-equivalence-rigid-proof.md), which also gives a different argument for the quaternionic and Cayley cases.

**Status, 31 December 2026.** The real cases of even dimension at least 6 and the complex cases of complex dimension at least 3 have a [complete Lean proof](https://github.com/SauersML/group-approximation/tree/palomar-packages/rank-one-me-rigidity-real-complex): both lattice statements and tautness of the full isometry groups. The theorems have no hypotheses beyond these dimensions and no integrability assumption, and preflight is green. The Lean proof shows that the natural map has nonzero degree in both directions, so it does not need the Euler characteristic step of the written proof. The package also ports von Neumann algebra hull and dimension chase code from [constantterm/gln](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0), in `Dimension/`; the final proof does not use it. The [first AI review](../research-reviews/even-rank-one-lattices-are-measure-equivalence-rigid-proof.md) concerns the earlier version of the written proof. The [second AI review and revision notes](../research-reviews/even-rank-one-lattices-are-measure-equivalence-rigid-proof-2.md) cover the bounded-operator argument now in Step 4. No human expert has reviewed this work.

## What was known

- *The question.* R. Zimmer, *Strong rigidity for ergodic actions of semisimple Lie groups*, Ann. of Math. 112 (1980), 511-529, Section 6, asked whether strong rigidity for orbit equivalence extends to lattices in groups of rank one other than `PSL_2(R)` (we know this from Bader, Furman and Sauer, p. 2).
- *With integrability, real case.* U. Bader, A. Furman and R. Sauer, [*Integrable measure equivalence and rigidity of hyperbolic lattices*](https://arxiv.org/abs/1006.5193), Invent. Math. 194 (2013), 313–379. Their Theorems A and B give the classification for finitely generated groups under integrable measure equivalence and 1-tautness in real dimensions at least 3. They discuss removing integrability on pp. 2 and 8 of arXiv v2 and the complex case on p. 10. We use their reduction from tautness to classification (Theorem 2.1 and Proposition 2.9).
- *With integrability, complex case.* A. Savini’s [2020 announcement](https://arxiv.org/abs/2003.05237) was withdrawn in 2022 because of an issue with Lemma 3.7. No result from it is used. The [companion proof](quaternionic-lattices-are-measure-equivalence-rigid-proof.md) explains the methodological debt.
- *Another assumption in place of integrability.* A. Savini ([arXiv:2205.03653](https://arxiv.org/abs/2205.03653), Theorems A and B) proves trivializability results for rank-one cocycles under additional hypotheses on the target and an invariant field of projective measures.

## What the argument adds

- *Nonzero degree.* Theorem 4.11 of Bader, Furman and Sauer, based on their [companion paper](https://arxiv.org/abs/1003.1562), gives degree `±1` via bounded cohomology for integrable ergodic self-couplings of fundamental groups of closed oriented negatively curved manifolds. Here the signed count of preimages is detected by the middle L² pairing.
- *L² cohomology under measure equivalence.* D. Gaboriau, [*Invariants ℓ² de relations d’équivalence et de groupes*](https://www.numdam.org/item/PMIHES_2002__95__93_0/), Publ. Math. IHES 95 (2002), 93–150, §4.3 and Theorem 6.3, uses approximations to handle unbounded chain maps and proves proportionality of L²-Betti numbers. This already implies the equality of fundamental domain measures in Step 5. Step 4 also identifies the closed span obtained from the particular geometric pullback.
- *Products in cohomology.* Related results under stronger relations between groups include work by R. Sauer, *Homological invariants and quasi-isometry* ([arXiv:math/0312129](https://arxiv.org/abs/math/0312129), Theorems 1.5 and 5.1), for the real cohomology ring of nilpotent groups under quasi-isometry; K. Medynets, R. Sauer and A. Thom ([arXiv:1508.07578](https://arxiv.org/abs/1508.07578), Lemma 6.1), for cup products with bounded coefficients; T. Gotfredsen and D. Kyed ([arXiv:1904.03862](https://arxiv.org/abs/1904.03862), Theorem B), for reduced real cohomology under uniform measure equivalence.
- *Natural maps* are due to G. Besson, G. Courtois and S. Gallot, their use for measurable cocycles to A. Savini ([arXiv:1909.07712](https://arxiv.org/abs/1909.07712)). Further credits are on the two proof pages.

## Prior-art search

As of 30 December 2026, we found no earlier proof or counterexample for the stated real and complex cases without integrability. The search also found no earlier use of the middle L² pairing to force nonzero degree for these couplings. Priority remains subject to further literature review.

The 17 December search covered the web, arXiv, DataCite including Zenodo, GitHub and Semantic Scholar citation lists. The [30 December review](../research-reviews/even-rank-one-lattices-are-measure-equivalence-rigid-proof-2.md) adds OpenAlex, MathOverflow, a zbMATH title search and follow-up checks of the literature. MathSciNet and Google Scholar were not searched directly.

## Not covered

Real hyperbolic spaces of odd dimension and of dimension 4, and the complex hyperbolic plane.
