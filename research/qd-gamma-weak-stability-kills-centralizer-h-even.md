---
rg: 2
id: qd-gamma-weak-stability-kills-centralizer-h-even
kind: claim
title: A weakly matricially stable quasidiagonal group with a gamma-element has no positive even rational cohomology in any torsion centralizer
distinct_from:
  weak-matricial-stability-kills-centralizer-even-cohomology: that is the case of finitely generated linear groups; this is the general statement, whose hypotheses are quasidiagonality and a gamma-element.
  dadarlat-matricial-stability-obstruction: that imports Dadarlat's theorem on the cohomology of the whole group, which is the case g = 1 here; this treats the centralizer of every finite-order element.
---
**Credit.** The obstruction half is due to Weinberger, Wu and Yu, arXiv:2610.17196 (12 October 2026), Theorem 5.2: the
delocalized character of a genuine finite-dimensional unitary representation has no component of positive
cohomological degree, for every countable group and every finite-order `g`. The case `g = 1` of the statement below is
Dadarlat, arXiv:2007.12655, Theorem 1.2. Two of his theorems, 4.1 (due to Kasparov) and 4.6, are cited in the proof and
carry it. Weinberger-Wu-Yu also realize every equivariant K-theory class by quasi-representations when `G` has the
Haagerup property and is QR-quasidiagonal (Theorems 10.3 and 10.4; the latter in a quantitative form). The lift to a telescope in Step 2 of our proof is
their Lemma 10.7, which they state for Haagerup groups while noting the general kernel `(1 − γ)KK^G`. What this node adds is
the realization without the Haagerup property for torsion elements `g ≠ 1`, rationally and for one class at a time, from a
gamma-element and quasidiagonality of `G`. For `g = 1` Dadarlat's Theorem 4.6 already does this. Infinite groups with property (T), such as `SL_n(Z)` for `n ≥ 3`, are not Haagerup.

Let `G` be a countable discrete group that is quasidiagonal in Dadarlat's sense (for example residually finite)
and admits a gamma-element (for example `G` embeds uniformly in a Hilbert space). Suppose one of the following.
- **(W)** `G` is weakly matricially stable: for every sequence of unital completely positive maps
  `φ_n : C*(G) -> M_(k_n)` with `‖φ_n(st) − φ_n(s)φ_n(t)‖ -> 0` for all `s, t ∈ G`, there are homomorphisms
  `σ_n, π_n` of `G` into unitary groups `U(N)` with `‖φ_n(s) ⊕ σ_n(s) − π_n(s)‖ -> 0` for all `s ∈ G`.
- **(U)** the same for every sequence of maps `φ_n : G -> U(k_n)` in place of ucp maps. Matricial stability is the
  case where no `σ_n` is needed. (U) implies (W), by taking unitary parts of polar decompositions.

Then `H^(2k)(Z_G(g); Q) = 0` for every finite-order `g ∈ G` and every `k ≥ 1`.

All norms are operator norms, and convergence is pointwise on `G`.

**Literature check, 2026-12-15.** The parts of arXiv:2610.17196 that bear on this were read: Sections 1, 2.2, 2.4, 5
and 10.1-10.2, Remark 9.14, and a text search of the rest for lattices, property (T), gamma-elements and centralizers, which found no
such application. The arXiv listing for matricial stability and quasi-representations, the OpenAI catalog of 11 December
2026, and web searches showed no paper with this statement. Its ingredients are standard, so an unnoticed or folklore
source is possible.
