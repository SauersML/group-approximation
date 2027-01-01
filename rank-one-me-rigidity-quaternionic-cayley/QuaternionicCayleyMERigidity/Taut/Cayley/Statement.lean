/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Module
public import QuaternionicCayleyMERigidity.Taut.Det.Statement

set_option autoImplicit false

/-!
# The matrices of the Cayley plane: definitions and statements

The tangent space of the Cayley plane is `ℝ^16`. The octonionic line through a unit vector `u` is
described by nine symmetric anticommuting involutions `S i` of `ℝ^16`: it is the image of the
projection

  `P u = (1 + ∑ i, ⟨S i u, u⟩ S i) / 2`.

That these are the lines of `𝕆²` is not proved in this file. The projection is quadratic in `u`, and
so there is a linear map `T` on matrices with
`T (u uᵀ) = (P u - u uᵀ) / 7` for all unit vectors `u`. It preserves the identity, the trace and
positivity.

If `H` is the mean of `u uᵀ` for a probability measure on the unit vectors, then
`(1 - H) + 7 T H` is the mean of `(1 - u uᵀ) + (P u - u uᵀ)`. For the gradient `u` of a Busemann
function the last matrix is its Hessian. The inequality at the end is the one of G. Besson,
G. Courtois and S. Gallot, Geom. Funct. Anal. 5 (1995), 731-799, Appendix B. For the Cayley plane it
was proved by Y. Ruan, Math. Z. 306 (2024), Paper No. 4, Corollary 4.9 (arXiv:2203.14418), in
another way than here; whether `det (T H) ≥ det H` holds is left undecided there ((15) and p. 13).

That a positive linear map which preserves the trace and the identity does not lower the determinant
is a theorem of S. Nayak, J. Funct. Anal. 274 (2018), 2978-3002, arXiv:1704.05421, Corollary 4.16.
The nine involutions are the ones that define `Spin(9)`: T. Friedrich, arXiv:math/9912112;
M. Parton and P. Piccinni, *The role of Spin(9) in octonionic geometry*, Axioms 7 (2018), 72,
arXiv:1810.06288.
-/

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley

open Matrix MeasureTheory

variable {ι n : Type*} [Fintype n]

section Systems

variable [DecidableEq n]

/-- Symmetric anticommuting involutions. -/
structure IsSymmSystem (S : ι → Matrix n n ℝ) : Prop where
  symm : ∀ i, (S i)ᵀ = S i
  sq : ∀ i, S i * S i = 1
  anti : ∀ i j, i ≠ j → S i * S j + S j * S i = 0

end Systems

variable [Fintype ι]

/-- `∑ i, ⟨S i u, u⟩ S i`. -/
def moment (S : ι → Matrix n n ℝ) (u : n → ℝ) : Matrix n n ℝ :=
  ∑ i, (u ⬝ᵥ S i *ᵥ u) • S i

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
    simp only [trace_smul, Matrix.mul_smul, smul_eq_mul, SemigroupAction.mul_smul,
      ← Finset.smul_sum, RingHom.id_apply]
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

/-- `T` does not lower the determinant. -/
def CayleyDeterminant : Prop :=
  ∀ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ, IsSymmSystem S →
    ∀ H : Matrix (Fin 16) (Fin 16) ℝ, H.PosSemidef → det H ≤ det (cayleyMap S H)

/-- The inequality for the Cayley plane, with its case of equality. Here `16` is the dimension and
`22 = 16 + 8 - 2` the volume entropy. The determinant below the line is 0 only if `H` is a
projection of rank one, and then `det H = 0` too; both parts are trivial there, since a quotient by
0 is 0 in Lean. -/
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

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley
