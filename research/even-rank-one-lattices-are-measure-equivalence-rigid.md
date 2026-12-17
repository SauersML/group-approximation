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

- U. Bader, A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of hyperbolic lattices* ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193), Invent. Math. 194 (2013), 313-379), proved this for real hyperbolic spaces of every dimension at least 3 under the assumption of integrability. Their reduction from arbitrary groups to couplings of one lattice with itself is used here unchanged.
- D. Gaboriau, *Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHES 95 (2002), 93-150: the L²-Betti numbers of measure equivalent groups are proportional.
- The natural maps are due to G. Besson, G. Courtois and S. Gallot, their use for measurable cocycles to A. Savini ([arXiv:1909.07712](https://arxiv.org/abs/1909.07712)). Further credits are on the two proof pages.
- We know of no earlier proof; the search is running.

## Not covered

Real hyperbolic spaces of odd dimension and of dimension 4, and the complex hyperbolic plane.
