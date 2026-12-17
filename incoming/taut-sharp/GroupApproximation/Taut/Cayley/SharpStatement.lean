import GroupApproximation.Taut.Cayley.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# The determinant inequality with the exponent `δ / (N + δ - 2)`: statements

Let `H` be positive semidefinite of trace one and `K = (1 - H) + (δ - 1) T(H)`, where `T` is a
linear map on matrices that keeps positivity, the trace and the identity. `DetInequality` bounds
`√(det H) / det K`. Here the power `1 / 2` of `det H` is replaced by `δ / h` with `h = N + δ - 2`.
As `det H ≤ N ^ (-N)`, the smaller the exponent, the stronger the inequality; for `δ + 2 ≤ N` one
has `δ / h ≤ 1 / 2`.

G. Besson, G. Courtois and S. Gallot, Geom. Funct. Anal. 5 (1995), 731-799, have this exponent for
the real, complex and quaternionic hyperbolic spaces; this is said by Y. Ruan, arXiv:2203.14418,
p. 25, Remark (2). For the Cayley plane, where `δ / h = 8 / 22`, the exponent proved there is
one half, or slightly less.

Nothing here says that `δ / h` is the smallest possible exponent.
-/

noncomputable section

open Matrix MeasureTheory

namespace GroupApproximation.Taut.Cayley

universe u

/-- The determinant inequality with the exponent `δ / (N + δ - 2)` and its case of equality, for
matrices of size `N ≥ 3` and `δ ≥ 1`. If `det K = 0`, then `H` is a projection of rank one and
`det H = 0`; both parts are trivial there, since a quotient by 0 is 0 in Lean. -/
def SharpDetInequality : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (δ : ℝ)
    (H : Matrix n n ℝ), Det.Bistochastic T → 1 ≤ δ → 3 ≤ Fintype.card n →
    H.PosSemidef → H.trace = 1 →
    H.det ^ (δ / (Fintype.card n + δ - 2)) / (Det.meanHess δ T H).det ≤
      ((Fintype.card n : ℝ) ^ (((Fintype.card n : ℝ) - 2) / (Fintype.card n + δ - 2)) /
        (Fintype.card n + δ - 2)) ^ Fintype.card n ∧
    (H.det ^ (δ / (Fintype.card n + δ - 2)) / (Det.meanHess δ T H).det =
      ((Fintype.card n : ℝ) ^ (((Fintype.card n : ℝ) - 2) / (Fintype.card n + δ - 2)) /
        (Fintype.card n + δ - 2)) ^ Fintype.card n ↔
      H = (1 / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ))

/-- The inequality for the Cayley plane with the exponent `8 / 22`, and its case of equality. -/
def SharpCayleyInequality : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    ∀ H : Matrix (Fin 16) (Fin 16) ℝ, H.PosSemidef → trace H = 1 →
      H.det ^ (8 / 22 : ℝ) / det ((1 - H) + (7 : ℝ) • cayleyMap S H) ≤
        ((16 : ℝ) ^ (14 / 22 : ℝ) / 22) ^ 16 ∧
      (H.det ^ (8 / 22 : ℝ) / det ((1 - H) + (7 : ℝ) • cayleyMap S H) =
        ((16 : ℝ) ^ (14 / 22 : ℝ) / 22) ^ 16 ↔
        H = (1 / 16 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ))

/-- The same without the map `T`: `μ` is a probability measure on the unit vectors of `ℝ^16`, `H`
is the mean of `u uᵀ` and `K` the mean of `(1 - u uᵀ) + (P u - u uᵀ)`, the Hessian of a Busemann
function with gradient `u`. -/
def SharpCayleyMeanInequality : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    ∀ μ : Measure (Fin 16 → ℝ), IsProbabilityMeasure μ → (∀ᵐ u ∂μ, u ⬝ᵥ u = 1) →
    ∀ H K : Matrix (Fin 16) (Fin 16) ℝ, (∀ a b, H a b = ∫ u, u a * u b ∂μ) →
      (∀ a b, K a b =
        ∫ u, ((1 - vecMulVec u u) + (lineProj S u - vecMulVec u u)) a b ∂μ) →
      H.det ^ (8 / 22 : ℝ) / det K ≤ ((16 : ℝ) ^ (14 / 22 : ℝ) / 22) ^ 16 ∧
      (H.det ^ (8 / 22 : ℝ) / det K = ((16 : ℝ) ^ (14 / 22 : ℝ) / 22) ^ 16 ↔
        H = (1 / 16 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ))

end GroupApproximation.Taut.Cayley
