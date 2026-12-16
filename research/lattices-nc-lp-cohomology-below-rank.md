---
rg: 2
id: lattices-nc-lp-cohomology-below-rank
kind: claim
title: Below the rank, the cohomology of a lattice in a simple Lie group with coefficients in a noncommutative L^p space comes from the invariant vectors, for 1 < p < infinity (Bader; Bader-Bader-Bader-Sauer)
distinct_from:
  blsw-real-lattice-frobenius-stability: that is a stability theorem in the Frobenius norm, which rests on Hilbert space coefficients (p = 2); this is the cohomology statement for every finite p > 1.
---
**Statement.** Let `Γ` be a lattice in a simple Lie group `G` of real rank `r`, let `M` be a von Neumann algebra and `1 < p < ∞`. For every
linear isometric action of `Γ` on `L^p(M)` and every `j ≤ r − 1`, the inclusion of the invariant vectors induces an isomorphism
`H^j(Γ, L^p(M)^Γ) ≅ H^j(Γ, L^p(M))`.

**Source.** U. Bader, *Higher Property T and Below-Rank Phenomena of Lattices -- An Extract*, Proceedings of the ICM 2026, vol. 4, pp. 24--40,
doi:10.1137/25M1806983, Theorem 1.9. The same statement is Theorem 11 of U. Bader and R. Sauer, *Higher property T and below-rank phenomena of
lattices*, arXiv:2511.20192v4 (10 March 2026). The source also treats `p = 1`, and `p = ∞` for the left action of a group of unitaries. Neither is imported.

**Trust.** Both texts give a sketch and refer for the proof to joint work of S. Bader, Sh. Bader, U. Bader and R. Sauer, listed there as
"in preparation". Their preprint arXiv:2609.24951v2 (14 December 2026) proves vanishing for commutative `M` and `V = L^p(M)` when `V^Γ = 0`
(Theorem 1.14 and Corollary 5.15) and does not state the noncommutative case. So for noncommutative `M` this node rests on an announced theorem with a published sketch.
The sketch treats `V^Γ = 0`. It does not spell out the passage to `V^Γ ≠ 0`, which is the case used in `higher-rank-lattices-are-schatten-p-stable`; for `p > 1`
one expects it from the invariant complement of `V^Γ` in a superreflexive space (Bader-Furman-Gelander-Monod). That complement is in general not a
noncommutative `L^p` space itself, so the absence of almost invariant vectors has to be shown for it too. This is not written out in the sources or here.
