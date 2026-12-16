---
rg: 2
id: sl4z-block-sl2-norm-four-at-frobenius-small-defect
kind: claim
title: Almost representations of SL_4(Z) with small Frobenius defect give the block SL_2(Z) Laplacian norm close to four, so matrix models of the reduced algebra have operator-norm defect at least a constant times k^(-1/2)
distinct_from:
  sl4z-corona-representations-have-block-sl2-norm-four: that asks for norm four in every operator-norm asymptotic homomorphism and is open; this proves it only when the defect tends to zero in the unnormalized Frobenius norm.
  sl4z-representations-have-sl2-invariant-vectors: that is the theorem for genuine finite-dimensional representations; this extends its norm conclusion to maps with small Frobenius defect.
  blsw-real-lattice-frobenius-stability: that is the general stability theorem; this is its consequence for the norm of one element and for the size of defects in MF models.
---
Fix a finite presentation `<X | R>` of `SL_4(Z)` with `S, T ∈ X`, where `S, T` generate the upper-left block `SL_2(Z)`.
For `φ : X -> U(k)`, extended to the free group on `X`, put `z_φ = φ(S) + φ(S)* + φ(T) + φ(T)*`.

**Statement.** For every `η > 0` there is `ε > 0` such that, for every `k ≥ 1` and every `φ : X -> U(k)`,
if `‖φ(r) − 1‖_F < ε` for all `r ∈ R`, then `‖z_φ‖ ≥ 4 − η`. Here `‖·‖_F` is the unnormalized Frobenius norm and `‖·‖` the
operator norm.

**Consequence for matrix models.** Let `κ < 4` be the norm of `S + S^-1 + T + T^-1` in the regular representation. There
is `c > 0` such that every `φ : X -> U(k)` with `‖z_φ‖ ≤ (4 + κ)/2` has, for some `r ∈ R`,
`‖φ(r) − 1‖ · rank(φ(r) − 1)^(1/2) ≥ c`, and so `‖φ(r) − 1‖ ≥ c k^(-1/2)`.
In particular this holds for all large `n` when `(φ_n)` lifts a unital embedding of `C*_r(SL_4(Z))` into a matrix corona
`prod M_(k_n) / sum M_(k_n)`.

**Sources.** This is a short combination of two theorems: Frobenius stability of lattices of rank at least 3 (Bader-Lubotzky-Sauer-Weinberger,
arXiv:2303.08943, Theorem 1.3) and the fixed vector for the block `SL_2(Z)` (Magee-de la Salle, arXiv:2312.03220, Theorem 1.1). No novelty is claimed.

**What it does not say.** The constants are not explicit. Models whose defect tends to zero more slowly than `k^(-1/2)`
are not excluded, so whether `C*_r(SL_4(Z))` is MF stays open.
