/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The determinant inequality for barycentres: statements

For a probability measure on the boundary of a hyperbolic space of real dimension `N` over the
real or complex numbers, the quaternions or the octonions (`δ = 1, 2, 4, 8`), let `H` be the mean
of `dβ ⊗ dβ` and `K` the mean of the Hessians of the Busemann functions `β`. Then `H` is positive
semidefinite of trace one and `K = (1 - H) + (δ - 1) T(H)`, where `T` is a linear map on matrices
that keeps positivity, the trace and the identity. This file states, for every such `T`,

* `DetOfImage`: `det H ≤ det (T H)`;
* `EigenInequality`: the inequality for the eigenvalues, in one variable each;
* `DetInequality`: `√(det H) / det K ≤ (√N / (N + δ - 2)) ^ N`, with equality only at `H = 1 / N`;
* `JacobianBound`: the matrix form of `|Jac F| ≤ 1` for natural maps, with its case of equality.

No geometry is used. The inequality for `K` is due to G. Besson, G. Courtois and S. Gallot
(Geom. Funct. Anal. 5 (1995), 731-799, Appendix B), and for the octonions to Y. Ruan
(Math. Z. 306 (2024), Paper No. 4, Corollary 4.9, arXiv:2203.14418). `DetOfImage` is the case of
matrices of a theorem of S. Nayak (J. Funct. Anal. 274 (2018), 2978-3002, arXiv:1704.05421,
Corollary 4.16).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

universe u

/-- A linear map on real square matrices that sends positive semidefinite matrices to positive
semidefinite ones, keeps their trace, and fixes the identity. -/
structure Bistochastic {n : Type u} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) : Prop where
  pos : ∀ A : Matrix n n ℝ, A.PosSemidef → (T A).PosSemidef
  trace : ∀ A : Matrix n n ℝ, A.PosSemidef → (T A).trace = A.trace
  one : T 1 = 1

/-- The mean Hessian `K = (1 - H) + (δ - 1) T(H)` as a function of `H`. -/
def meanHess {n : Type u} [Fintype n] [DecidableEq n] (δ : ℝ)
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (H : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - H) + (δ - 1) • T H

/-- `T` does not lower the determinant of a positive semidefinite matrix. -/
def DetOfImage : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ)
    (H : Matrix n n ℝ), Bistochastic T → H.PosSemidef → H.det ≤ (T H).det

/-- Let `l` be `N ≥ 3` positive numbers with sum one and `α ≥ 1 / (N - 1)`. Then the sum of
`α log l_j - log (1 - l_j)` is largest exactly when all `l_j` are `1 / N`. -/
def EigenInequality : Prop :=
  ∀ (n : Type u) [Fintype n] (α : ℝ) (l : n → ℝ), 3 ≤ Fintype.card n →
    1 / ((Fintype.card n : ℝ) - 1) ≤ α → (∀ j, 0 < l j) → ∑ j, l j = 1 →
    ∑ j, (α * Real.log (l j) - Real.log (1 - l j)) ≤
      Fintype.card n * (α * Real.log (1 / Fintype.card n) - Real.log (1 - 1 / Fintype.card n)) ∧
    (∑ j, (α * Real.log (l j) - Real.log (1 - l j)) =
      Fintype.card n * (α * Real.log (1 / Fintype.card n) - Real.log (1 - 1 / Fintype.card n)) →
      ∀ j, l j = 1 / Fintype.card n)

/-- The determinant inequality with its case of equality. Here `N` is the size of the matrices,
`1 ≤ δ` and `δ + 2 ≤ N`; so `N ≥ 3` for `δ = 1`, `N ≥ 4` for `δ = 2`, and `(δ, N)` may be
`(4, 4 n)` with `n ≥ 2` or `(8, 16)`. If `det K = 0`, then the quotient is `0` in Lean and the
statement is trivial. Nothing is lost by this: `1 - H` and `T(H)` are positive semidefinite, so
`K v = 0` with `v ≠ 0` gives `H v = v`. As the trace is one, `H` is then the projection onto the
line of `v`, and `det H = 0` too. -/
def DetInequality : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (δ : ℝ)
    (H : Matrix n n ℝ), Bistochastic T → 1 ≤ δ → δ + 2 ≤ Fintype.card n →
    H.PosSemidef → H.trace = 1 →
    Real.sqrt H.det / (meanHess δ T H).det ≤
      (Real.sqrt (Fintype.card n) / (Fintype.card n + δ - 2)) ^ Fintype.card n ∧
    (Real.sqrt H.det / (meanHess δ T H).det =
      (Real.sqrt (Fintype.card n) / (Fintype.card n + δ - 2)) ^ Fintype.card n ↔
      H = (1 / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ))

/-- The matrix form of the Jacobian bound for natural maps. `D` is the derivative, `h = N + δ - 2`,
`K D = h C` is the derivative of the equation of the barycentre, `C` is the mean of
`dβ_(Φ b)(w) dβ_b(v)`, and the hypothesis on `C` combines two facts. By the inequality of
Cauchy and Schwarz the square of that mean is at most `w · H w` times the mean of `dβ_b(v) ^ 2`; and
at the source point the mean of `dβ_b(v) ^ 2` is `|v| ^ 2 / N`, because the measure there is
invariant under the isotropy group, which is transitive on directions.

If the largest eigenvalue of `H` is below one, that is, if `1 - H` is positive definite, then
`|det D| ≤ 1`, and if `|det D| = 1`, then `D` is orthogonal. -/
def JacobianBound : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (δ : ℝ)
    (H C D : Matrix n n ℝ), Bistochastic T → 1 ≤ δ → δ + 2 ≤ Fintype.card n →
    H.PosSemidef → H.trace = 1 → (1 - H).PosDef →
    meanHess δ T H * D = ((Fintype.card n : ℝ) + δ - 2) • C →
    (∀ v w : n → ℝ, (w ⬝ᵥ C *ᵥ v) ^ 2 ≤ (w ⬝ᵥ H *ᵥ w) * ((v ⬝ᵥ v) / Fintype.card n)) →
    |D.det| ≤ 1 ∧ (|D.det| = 1 → Dᵀ * D = 1)

end QuaternionicCayleyMERigidity.Lib.Taut.Det
