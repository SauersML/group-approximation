/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Averages of finite families

`uavg f` is the average of a finite family `f` in a real vector space.  Linear maps go through it (`map_uavg`), and its norm is at
most the largest norm of a member (`norm_uavg_le`).
-/

@[expose] public section

namespace LocallyIndicableNonsofic

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

/-- Uniform average of a finite family. -/
def uavg {κ A : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] (f : κ → A) : A := (Fintype.card κ : ℝ)⁻¹ • ∑ k, f k

section uavg
variable {κ A A' : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']

theorem map_uavg {F : Type*} [FunLike F A A'] [LinearMapClass F ℝ A A'] (T : F) (f : κ → A) :
    T (uavg f) = uavg fun k => T (f k) := by simp [uavg]
theorem uavg_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (f : κ → Module.End ℝ H) (v : H) :
    (uavg f) v = uavg fun k => f k v := by simp [uavg, LinearMap.sum_apply]
theorem uavg_const [Nonempty κ] (a : A) : uavg (fun _ : κ => a) = a := by
  rw [uavg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
theorem uavg_sub (f g : κ → A) : uavg f - uavg g = uavg fun k => f k - g k := by
  simp [uavg, Finset.sum_sub_distrib, smul_sub]
end uavg

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι]

theorem norm_uavg_le [Nonempty κ] {f : κ → H} {r : ℝ} (h : ∀ k, ‖f k‖ ≤ r) : ‖uavg f‖ ≤ r := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [uavg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
  calc ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : κ, r := Finset.sum_le_sum fun k _ => h k
    _ = Fintype.card κ * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end LocallyIndicableNonsofic
