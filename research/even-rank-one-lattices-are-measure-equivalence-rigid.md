---
rg: 2
id: even-rank-one-lattices-are-measure-equivalence-rigid
kind: claim
title: "Every countable group that is measure equivalent to a lattice in SO(2k,1) or SU(k,1), k >= 3, is itself such a lattice up to a finite group, without any integrability assumption"
artifacts: []
distinct_from:
  quaternionic-lattices-are-measure-equivalence-rigid: "That page has the statement for Sp(n,1) and F_4(-20), where integrability is automatic, and for all rank one spaces of real dimension at least 4 under the assumption of integrability. Here nothing is assumed about integrability, for real hyperbolic spaces of even dimension at least 6 and complex hyperbolic spaces of complex dimension at least 3."
---

**Status, 2026-12-17.** Open claim. Read in full by one independent AI reader, who found it correct. A second reading was started and did not take place. No human expert has read it, nothing of it is in Lean, and the search for earlier work isn't finished.

## Statement

*Let `H` be the real hyperbolic space of even dimension `N >= 6`, the complex hyperbolic space of complex dimension at least 3, the quaternionic hyperbolic space of quaternionic dimension at least 2, or the Cayley plane. Then `Isom(H)` is taut in the sense of Bader, Furman and Sauer, without any integrability. Hence every countable group that is measure equivalent to a lattice in `Isom(H)` is, up to a finite normal subgroup, a lattice in `Isom(H)`.*

Proof: `even-rank-one-lattices-are-measure-equivalence-rigid-proof`. It uses Sections 1 to 4 and 8 of `quaternionic-lattices-are-measure-equivalence-rigid-proof`. For the quaternionic spaces and the Cayley plane the statement is already on the page `quaternionic-lattices-are-measure-equivalence-rigid`, with another proof.

## What was known

- *The question.* R. Zimmer, *Strong rigidity for ergodic actions of semisimple Lie groups*, Ann. of Math. 112 (1980), 511-529, Section 6, asked whether strong rigidity for orbit equivalence extends to lattices in groups of rank one other than `PSL_2(R)` (we know this from Bader, Furman and Sauer, p. 2).
- *With integrability, real case.* U. Bader, A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of hyperbolic lattices* ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193), Invent. Math. 194 (2013), 313-379; pages here are those of arXiv version 2), Theorem A: for lattices in `Isom(H^n)`, `n >= 3`, the classification of all finitely generated groups in the class of integrable measure equivalence. Their reduction from arbitrary groups to couplings of one lattice with itself is used here unchanged. About dropping the assumption they write (p. 2): "It remains possible, however, that the L1-integrability assumption is superfluous for lattices in Isom(H^n), n >= 3." On the version for all finitely generated groups they write (p. 8): "We do not know whether Theorem D remains valid in the broader ME category, that is, without the L1-condition", and that it does if the condition can be removed from their Theorem B, the tautness of `Isom(H^n)`. About complex hyperbolic spaces they write (p. 10) that the question of rigidity, also with an integrability assumption, "remains open".
- *With integrability, complex case.* Announced by A. Savini, arXiv:2003.05237 (2020), withdrawn by its author in 2022; no statement from that paper is used. A proof is on the page `quaternionic-lattices-are-measure-equivalence-rigid` (Theorem 1), with the details of what it owes to that paper.
- *Another assumption in place of integrability.* A. Savini ([arXiv:2205.03653](https://arxiv.org/abs/2205.03653), 2022, Theorems A and B): Zariski dense cocycles with unbounded image of lattices in `SO(n,1)`, `n >= 3`, and `SU(n,1)`, `n >= 2`, are trivializable, if there is an equivariant field of probability measures on a projective space that is invariant under a simple non-compact subgroup, and if the target satisfies a further condition.
- *We know of no earlier proof without integrability* for the real and complex hyperbolic spaces above, and of no counterexample for `n >= 3`; the search isn't finished, see below.

*Credits for the proof page,* which is kept exactly as it was read:

- *That the degree is not 0.* For integrable couplings this was known in another form: by Theorem 4.11 of Bader, Furman and Sauer (from their paper [arXiv:1003.1562](https://arxiv.org/abs/1003.1562)) an ergodic integrable coupling of the fundamental group of a closed oriented negatively curved manifold with itself has degree `±1` in bounded cohomology.
- *L² cohomology under measure equivalence.* D. Gaboriau, *Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHES 95 (2002), 93-150 (known to us from quotations): the L²-Betti numbers of measure equivalent groups are proportional. This also gives `m(X) = m(Y)` in Step 5, which the page proves again.
- *Products in cohomology, not only dimensions,* were used before under stronger relations between groups: R. Sauer, *Homological invariants and quasi-isometry* ([arXiv:math/0312129](https://arxiv.org/abs/math/0312129), Theorems 1.5 and 5.1), for the real cohomology ring of nilpotent groups under quasi-isometry; K. Medynets, R. Sauer and A. Thom ([arXiv:1508.07578](https://arxiv.org/abs/1508.07578), Lemma 6.1), for cup products with bounded coefficients; T. Gotfredsen and D. Kyed ([arXiv:1904.03862](https://arxiv.org/abs/1904.03862), Theorem B), for reduced real cohomology under uniform measure equivalence.
- *Natural maps* are due to G. Besson, G. Courtois and S. Gallot, their use for measurable cocycles to A. Savini ([arXiv:1909.07712](https://arxiv.org/abs/1909.07712)). Further credits are on the two proof pages.

*Searched on 17 December 2026:* the web, arXiv, DataCite with Zenodo, GitHub, and, in Semantic Scholar, the titles that cite Bader, Furman and Sauer, Sauer's paper on measured groupoids, and Gaboriau 2002; for 2024 to 2026 also arXiv by subject. *Still to come:* OpenAlex and MathOverflow. *Not searched:* MathSciNet, zbMATH, Google Scholar.

## Not covered

Real hyperbolic spaces of odd dimension and of dimension 4, and the complex hyperbolic plane.
