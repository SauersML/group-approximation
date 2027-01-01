/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Field
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Gap

set_option autoImplicit false

/-!
# The Laplacian of a function of the first entry

The function `β c = b (‖c 0‖ ^ 2)` of a column and the derivatives along the part `𝔭` satisfy the
assumptions of the inequality with the gap (`isGapData`). The Laplacian of `β` is calculated in
`lap_base`: on the first column of a matrix of `Sp(n,1)` it depends only on the norm of the first
entry.
-/

@[expose] public section

open scoped Quaternion ContDiff

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

variable {n : ℕ} {b : ℝ → ℝ}

/-- The test function and the operators satisfy the assumptions of the inequality with the gap. -/
theorem isGapData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (hb : IsProfile b)
    {T : Test n →ₗ[ℝ] F}
    (hT : ∀ i y φ ψ, inner ℝ (T (op i y φ)) (T ψ) = -inner ℝ (T φ) (T (op i y ψ))) :
    IsGapData op T (base hb) :=
  ⟨hT, op_symm hb, op_third hb⟩

theorem sum_inner_sq (w c : ℍ[ℝ]) :
    ∑ p, inner ℝ w (star (qu p) * c) ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
  have h : ∀ a : ℍ[ℝ], ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := fun a => by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [h, h, Fin.sum_univ_four]
  simp only [Quaternion.inner_def, qu_zero, qu_one, qu_two, qu_three]
  simp
  ring

theorem norm_qu (p : Fin 4) : ‖qu p‖ = 1 := by
  have h : ‖qu p‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    fin_cases p <;> simp [qu]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem star_qu_mul_qu (p : Fin 4) : star (qu p) * qu p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_qu]
  simp

/-- The Laplacian of `b (‖c 0‖ ^ 2)`. -/
theorem lap_base (hb : IsProfile b) (c : Col n) :
    (lap op (base hb)).1 c =
      4 * deriv (deriv b) (‖c 0‖ ^ 2) * ‖c 0‖ ^ 2 * ∑ i : Fin n, ‖c i.succ‖ ^ 2 +
        8 * deriv b (‖c 0‖ ^ 2) * (∑ i : Fin n, ‖c i.succ‖ ^ 2 + n * ‖c 0‖ ^ 2) := by
  have h1 : ∀ (i : Fin n) (p : Fin 4), (op i (qu p) (op i (qu p) (base hb))).1 c =
      4 * deriv (deriv b) (‖c 0‖ ^ 2) * inner ℝ (c 0) (star (qu p) * c i.succ) ^ 2 +
        2 * deriv b (‖c 0‖ ^ 2) * (‖c i.succ‖ ^ 2 + ‖c 0‖ ^ 2) := fun i p => by
    rw [op_apply, op_apply, der_der_base_apply, mv_zero, mv_zero, mv_succ, if_pos rfl,
      ← mul_assoc (star (qu p)), star_qu_mul_qu, one_mul, norm_mul, norm_star, norm_qu, one_mul,
      real_inner_self_eq_norm_sq]
    ring
  have h2 : ∀ i : Fin n, ∑ p, (op i (qu p) (op i (qu p) (base hb))).1 c =
      4 * deriv (deriv b) (‖c 0‖ ^ 2) * ‖c 0‖ ^ 2 * ‖c i.succ‖ ^ 2 +
        8 * deriv b (‖c 0‖ ^ 2) * (‖c i.succ‖ ^ 2 + ‖c 0‖ ^ 2) := fun i => by
    rw [Finset.sum_congr rfl fun p _ => h1 i p, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_inner_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : (lap op (base hb)).1 c = ∑ i, ∑ p, (op i (qu p) (op i (qu p) (base hb))).1 c := by
    simp only [lap, Submodule.coe_sum, Finset.sum_apply]
  rw [h3, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
