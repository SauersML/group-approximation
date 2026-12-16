---
rg: 2
id: higher-rank-lattices-are-schatten-p-stable
kind: claim
title: Given an announced cohomology theorem, lattices of real rank at least three with H^2(Γ;R) = 0, among them SL_n(Z) for n >= 4, are stable in every unnormalized Schatten p-norm with 1 < p < infinity
distinct_from:
  blsw-real-lattice-frobenius-stability: that is the case p = 2; this is every finite p > 1, which that paper says it could not reach.
  sln-z-not-matricially-stable-for-n-at-least-4: that is the failure of stability in operator norm, p = infinity; this is every finite p.
  deligne-symplectic-covers-are-not-schatten-approximated: that concerns central extensions of Sp_2g(Z) and p <= 2.
---
**Conditional** on `lattices-nc-lp-cohomology-below-rank`, a theorem that is announced with a sketch. The case `p = 2` is unconditional and published:
`blsw-real-lattice-frobenius-stability`.

Let `Γ` be a lattice in a connected simple Lie group with finite centre and real rank at least 3, and suppose `H^2(Γ;R) = 0`. This holds when the
group is not of Hermitian type, for example for `SL_n(Z)` and for every lattice in `SL_n(R)`, `n ≥ 4`. Let `<X | R>` be a finite presentation of `Γ`.
Let `‖A‖_p = Tr(|A|^p)^(1/p)` and let `‖·‖` be the operator norm. A map `φ : X -> U(k)` is extended to the free group on `X`.

**Statement.** For every `1 < p < ∞` and `η > 0` there is `ε > 0` such that, for every `k` and every `φ : X -> U(k)` with
`‖φ(r) − 1‖_p < ε` for all `r ∈ R`, there is a homomorphism `π : Γ -> U(k)` with `‖φ(x) − π(x)‖_p < η` for all `x ∈ X`.

**In operator norm.** For the same `ε`: if `‖φ(r) − 1‖ < ε k^(-1/p)` for all `r ∈ R`, then some homomorphism `π` has `‖φ(x) − π(x)‖ < η` for all
`x ∈ X`. So if a sequence of maps has defect tending to zero and stays away from all representations in operator norm, then its defect is not
`O(k^(-a))` for any `a > 0`.

**Sources and trust.** This combines the cohomology theorem `lattices-nc-lp-cohomology-below-rank`, which is announced with a sketch, with the criterion
of De Chiffre-Glebsky-Lubotzky-Thom and Lubotzky-Oppenheim. No novelty is claimed. Bader-Lubotzky-Sauer-Weinberger (arXiv:2303.08943v2) wrote that
they did not know how to prove this for any `p ≠ 2`; the ICM article and
arXiv:2511.20192v4 discuss the link between such vanishing and stability, but do not state this consequence.

**With an upper example (conditional as well).** Take a torsion-free cocompact lattice in `SL_5(R)`, which has rank 4 and is not Hermitian. By the
unconditional node `cocompact-lattice-almost-reps-far-at-log-squared-defect` it has, for some `C, ε_0 > 0` and dimensions `k -> ∞`, maps of operator-norm defect at most
`C (log k)^(-2)` that are not within `ε_0` of any representation. By the present node, for `η ≤ ε_0` and every finite `p > 1`, every map of defect below
`c(p, η) k^(-1/p)` is within `η` of one. Where the threshold lies in between is open.

**Not pursued.** One could try to let `p` grow like `log k` and so reach defects down to a negative power of `log k`. This was planned but not carried out,
because it would only narrow that range: by `sln-z-not-matricially-stable-for-n-at-least-4` a correction cannot exist for every defect that tends to zero. The
first open step is a spectral gap for approximate actions with constants polynomial in `p`.

**Not covered.** `ε` depends on `p` in an unknown way, and the statement fails for `p = ∞`: see `sln-z-not-matricially-stable-for-n-at-least-4` and
`cocompact-lattice-almost-reps-far-at-log-squared-defect`.
