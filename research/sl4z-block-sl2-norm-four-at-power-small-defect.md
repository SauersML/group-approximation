---
rg: 2
id: sl4z-block-sl2-norm-four-at-power-small-defect
kind: claim
title: Matrix models of the reduced C*-algebra of SL_4(Z) have operator-norm defect larger than every negative power of the dimension (conditional on an announced cohomology theorem)
distinct_from:
  sl4z-block-sl2-norm-four-at-frobenius-small-defect: that gives the bound c k^(-1/2), from Frobenius stability; this gives c_p k^(-1/p) for every finite p, from Schatten p-stability.
  sl4z-corona-representations-have-block-sl2-norm-four: that asks for norm four with no condition on the rate and is open.
---
Fix a finite presentation `<X | R>` of `SL_4(Z)` with `S, T ∈ X`, where `S, T` generate the upper-left block `SL_2(Z)`. For `φ : X -> U(k)` put
`z_φ = φ(S) + φ(S)* + φ(T) + φ(T)*`. Let `κ < 4` be the norm of `S + S^-1 + T + T^-1` in the regular representation.

**Statement.** For every `1 < p < ∞` there is `c_p > 0` such that every `φ : X -> U(k)` with `‖z_φ‖ ≤ (4 + κ)/2` has
`‖φ(r) − 1‖ ≥ c_p k^(-1/p)` for some `r ∈ R`.

**Consequence.** Let `(φ_n)` lift a unital embedding of `C*_r(SL_4(Z))` into a matrix corona `prod M_(k_n) / sum M_(k_n)`, and let
`δ_n = max_r ‖φ_n(r) − 1‖`, with `log(1/0) = ∞`. Then `k_n -> ∞` and `log(1/δ_n) / log k_n -> 0`.

**What it does not say.** It does not exclude models whose defect decays like a power of `1/log k`. So the question whether `C*_r(SL_4(Z))` is MF
stays open. It inherits the trust level of `lattices-nc-lp-cohomology-below-rank`.
