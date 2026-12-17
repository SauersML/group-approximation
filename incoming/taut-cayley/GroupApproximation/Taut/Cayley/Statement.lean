import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Module
import GroupApproximation.Taut.Det.Statement

set_option autoImplicit false

/-!
# The matrices of the Cayley plane: definitions and statements

The tangent space of the Cayley plane is `ℝ^16`. The octonionic line through a unit vector `u` is
described by nine symmetric anticommuting involutions `S i` of `ℝ^16`: it is the image of the
projection

  `P u = (1 + ∑ i, ⟨S i u, u⟩ S i) / 2`.

It is quadratic in `u`, and so there is a linear map `T` on matrices with
`T (u uᵀ) = (P u - u uᵀ) / 7` for all unit vectors `u`. It preserves the identity, the trace and
positivity. In the complex and quaternionic hyperbolic spaces the same is done by the mean of
`J A Jᵀ` over the complex structures `J`.

If `H` is the mean of `u uᵀ` for a probability measure on the unit vectors, then
`(1 - H) + 7 T H` is the mean of `(1 - u uᵀ) + (P u - u uᵀ)`. For the gradient `u` of a Busemann
function the last matrix is its Hessian. The inequality at the end is the one of G. Besson,
G. Courtois and S. Gallot, Geom. Funct. Anal. 5 (1995), 731-799, Appendix B. For the Cayley plane it
was proved by Y. Ruan, Math. Z. 306 (2024), Paper No. 4, Corollary 4.9 (arXiv:2203.14418), in
another way than here; whether `det (T H) ≥ det H` holds is left open there ((15) and p. 13).
-/

namespace GroupApproximation.Taut.Cayley

open Matrix MeasureTheory

variable {ι n : Type*} [Fintype n]

section Systems

variable [DecidableEq n]

/-- Symmetric anticommuting involutions. -/
structure IsSymmSystem (S : ι → Matrix n n ℝ) : Prop where
  symm : ∀ i, (S i)ᵀ = S i
  sq : ∀ i, S i * S i = 1
  anti : ∀ i j, i ≠ j → S i * S j + S j * S i = 0

/-- Anticommuting complex structures that are isometries. One of them is the structure of a complex
space; three of them, with `J 0 * J 1 = J 2`, are the structure of a quaternionic space. -/
structure IsSkewSystem (J : ι → Matrix n n ℝ) : Prop where
  skew : ∀ i, (J i)ᵀ = -J i
  sq : ∀ i, J i * J i = -1
  anti : ∀ i j, i ≠ j → J i * J j + J j * J i = 0

end Systems

variable [Fintype ι]

/-- `∑ i, ⟨S i u, u⟩ S i`. -/
def moment (S : ι → Matrix n n ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  ∑ i, (u ⬝ᵥ S i *ᵥ u) • S i

/-- The projection to the complex or quaternionic line through the unit vector `u`. -/
def skewProj (J : ι → Matrix n n ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  vecMulVec u u + ∑ i, vecMulVec (J i *ᵥ u) (J i *ᵥ u)

/-- The map `T` of the complex and quaternionic spaces, the mean of `J A Jᵀ`. -/
noncomputable def skewMap (J : ι → Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun A := (1 / Fintype.card ι : ℝ) • ∑ i, J i * A * (J i)ᵀ
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, _root_.smul_add]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- A projection of rank `d` that fixes `u`. -/
structure IsLineProj (P : Matrix n n ℝ) (u : n → ℝ) (d : ℕ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  fix : P *ᵥ u = u
  rank : P.rank = d

variable [DecidableEq n]

/-- The projection `P u` to the octonionic line through the unit vector `u`. -/
noncomputable def lineProj (S : ι → Matrix n n ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (1 + moment S u)

/-- The map `T` of the Cayley plane, `T A = ((tr A + ∑ i, tr (S i A) S i) / 2 - A) / 7`. -/
noncomputable def cayleyMap (S : ι → Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun A := (1 / 7 : ℝ) •
    ((1 / 2 : ℝ) • (trace A • (1 : Matrix n n ℝ) + ∑ i, trace (S i * A) • S i) - A)
  map_add' A B := by
    simp only [trace_add, Matrix.mul_add, _root_.add_smul, Finset.sum_add_distrib]
    module
  map_smul' c A := by
    simp only [trace_smul, Matrix.mul_smul, smul_eq_mul, _root_.mul_smul, ← Finset.smul_sum,
      RingHom.id_apply]
    module

/-! ## The statements -/

/-- There are nine symmetric anticommuting involutions of `ℝ^16`. -/
def NineExist : Prop :=
  ∃ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S

/-- For any nine symmetric anticommuting involutions of `ℝ^16`: `P u` is a projection of rank 8 that
fixes `u`, `T (u uᵀ) = (P u - u uᵀ) / 7`, and `T` preserves the identity, the trace and
positivity. -/
def CayleyMatrices : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    (∀ u, u ⬝ᵥ u = 1 → IsLineProj (lineProj S u) u 8 ∧
      cayleyMap S (vecMulVec u u) = (1 / 7 : ℝ) • (lineProj S u - vecMulVec u u)) ∧
    Det.Bistochastic (cayleyMap S)

/-- The same for the complex structures: `δ - 1` of them, with `δ = 2` or `4`. -/
def SkewMatrices : Prop :=
  ∀ (k N : ℕ) (J : Fin k → Matrix (Fin N) (Fin N) ℝ), 0 < k → IsSkewSystem J →
    (∀ u, u ⬝ᵥ u = 1 → IsLineProj (skewProj J u) u (k + 1) ∧
      skewMap J (vecMulVec u u) = (1 / k : ℝ) • (skewProj J u - vecMulVec u u)) ∧
    Det.Bistochastic (skewMap J)

/-- `T` does not lower the determinant. -/
def CayleyDeterminant : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    ∀ H : Matrix (Fin 16) (Fin 16) ℝ, H.PosSemidef → det H ≤ det (cayleyMap S H)

/-- The inequality for the Cayley plane, with its case of equality. Here `16` is the dimension and
`22 = 16 + 8 - 2` the volume entropy. A quotient by 0 is 0 in Lean; this excludes nothing. -/
def CayleyInequality : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    ∀ H : Matrix (Fin 16) (Fin 16) ℝ, H.PosSemidef → trace H = 1 →
      √(det H) / det ((1 - H) + (7 : ℝ) • cayleyMap S H) ≤ (√16 / 22) ^ 16 ∧
      (√(det H) / det ((1 - H) + (7 : ℝ) • cayleyMap S H) = (√16 / 22) ^ 16 ↔
        H = (1 / 16 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ))

/-- The same inequality without the map `T`: `μ` is a probability measure on the unit vectors of
`ℝ^16`, `H` is the mean of `u uᵀ` and `K` the mean of `(1 - u uᵀ) + (P u - u uᵀ)`, the Hessian of a
Busemann function with gradient `u`. -/
def CayleyMeanInequality : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    ∀ μ : Measure (Fin 16 → ℝ), IsProbabilityMeasure μ → (∀ᵐ u ∂μ, u ⬝ᵥ u = 1) →
    ∀ H K : Matrix (Fin 16) (Fin 16) ℝ, (∀ a b, H a b = ∫ u, u a * u b ∂μ) →
      (∀ a b, K a b =
        ∫ u, ((1 - vecMulVec u u) + (lineProj S u - vecMulVec u u)) a b ∂μ) →
      √(det H) / det K ≤ (√16 / 22) ^ 16 ∧
      (√(det H) / det K = (√16 / 22) ^ 16 ↔
        H = (1 / 16 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ))

end GroupApproximation.Taut.Cayley
