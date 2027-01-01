/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Det.Jacobian

/-!
# The map `T` for the real, complex and quaternionic hyperbolic spaces

For orthogonal matrices `J_i`, finitely many and at least one, the mean of `J_i A J_iᵀ` keeps
positivity, the trace and the identity (`bistochastic_meanConj`). With the one complex structure of
`ℂ ^ m` or the three of the quaternions this is the map `T` for `δ = 2` and `δ = 4`; for `δ = 1`
there is no `J`, and any `T` will do. `exists_bistochastic` treats these cases together:
`(1 - H) + ∑ i, J_i H J_iᵀ` is the mean Hessian for some such `T` and `δ = 1 +` the number of
the `J_i`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

universe u v

variable {n : Type u} [Fintype n] [DecidableEq n] {κ : Type v} [Fintype κ]

/-- The mean of `J_i A J_iᵀ` over all `i`. -/
def meanConj (J : κ → Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun A := (1 / (Fintype.card κ : ℝ)) • ∑ i, J i * A * (J i)ᵀ
  map_add' A B := by
    change (1 / (Fintype.card κ : ℝ)) • ∑ i, J i * (A + B) * (J i)ᵀ =
      (1 / (Fintype.card κ : ℝ)) • ∑ i, J i * A * (J i)ᵀ +
        (1 / (Fintype.card κ : ℝ)) • ∑ i, J i * B * (J i)ᵀ
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    change (1 / (Fintype.card κ : ℝ)) • ∑ i, J i * (c • A) * (J i)ᵀ =
      c • ((1 / (Fintype.card κ : ℝ)) • ∑ i, J i * A * (J i)ᵀ)
    rw [smul_comm c (1 / (Fintype.card κ : ℝ)), Finset.smul_sum (r := c)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq n] in
theorem meanConj_apply (J : κ → Matrix n n ℝ) (A : Matrix n n ℝ) :
    meanConj J A = (1 / (Fintype.card κ : ℝ)) • ∑ i, J i * A * (J i)ᵀ :=
  rfl

/-- The mean of the conjugations by orthogonal matrices keeps positivity, the trace and the
identity. -/
theorem bistochastic_meanConj [Nonempty κ] {J : κ → Matrix n n ℝ}
    (hJ : ∀ i, (J i)ᵀ * J i = 1) : Bistochastic (meanConj J) where
  pos A hA := by
    rw [meanConj_apply]
    refine (posSemidef_sum _ fun i _ => ?_).smul (one_div_nonneg.2 (Nat.cast_nonneg _))
    have h := hA.mul_mul_conjTranspose_same (J i)
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h
  trace A _ := by
    have h : ∀ i ∈ (Finset.univ : Finset κ), (J i * A * (J i)ᵀ).trace = A.trace := by
      intro i _
      rw [trace_mul_cycle, hJ i, Matrix.one_mul]
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [meanConj_apply, trace_smul, trace_sum, Finset.sum_congr rfl h, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, one_div_mul_cancel hκ, one_mul]
  one := by
    have h : ∀ i ∈ (Finset.univ : Finset κ), J i * 1 * (J i)ᵀ = 1 := by
      intro i _
      rw [Matrix.mul_one]
      exact mul_eq_one_comm.1 (hJ i)
    have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [meanConj_apply, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hκ, one_smul]

/-- For orthogonal matrices `J_i`, possibly none, `(1 - H) + ∑ i, J_i H J_iᵀ` is the mean Hessian
of a map that keeps positivity, the trace and the identity, with `δ = 1 +` their number. -/
theorem exists_bistochastic {J : κ → Matrix n n ℝ} (hJ : ∀ i, (J i)ᵀ * J i = 1) :
    ∃ T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ, Bistochastic T ∧
      ∀ H, meanHess (1 + Fintype.card κ) T H = (1 - H) + ∑ i, J i * H * (J i)ᵀ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨LinearMap.id, bistochastic_id, fun H => ?_⟩
    rw [meanHess, Fintype.card_eq_zero, Nat.cast_zero, add_zero, sub_self, zero_smul,
      Finset.univ_eq_empty, Finset.sum_empty]
  · refine ⟨meanConj J, bistochastic_meanConj hJ, fun H => ?_⟩
    have h : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [meanHess, meanConj_apply, add_sub_cancel_left, smul_smul, mul_one_div_cancel h, one_smul]

omit [DecidableEq n] in
/-- The conjugate of the projection to `u` is the projection to `J u`. -/
theorem conj_vecMulVec (J : Matrix n n ℝ) (u : n → ℝ) :
    J * vecMulVec u u * Jᵀ = vecMulVec (J *ᵥ u) (J *ᵥ u) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

end QuaternionicCayleyMERigidity.Lib.Taut.Det
