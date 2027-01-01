/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.Statement
public import QuaternionicCayleyMERigidity.Taut.Model.Space
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The function `|1 - ⟨ξ, η⟩|` on the sphere at infinity

For unit vectors `ξ`, `η` of `K ^ n` the number `|1 - ⟨ξ, η⟩|` is zero only if `ξ = η`, and an
element `g` of the group of the hyperbolic form multiplies it by `1 / (|den g ξ| |den g η|)`.  So it
is a gauge in the sense of `Boundary.HasGauge`.
-/

set_option autoImplicit false

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- `|1 - ⟨ξ, η⟩|` for two points of the sphere. -/
noncomputable def gauge (ξ η : Bdry K n) : ℝ := ‖1 - hdot (ξ : V K n) (η : V K n)‖

theorem gauge_eq_zero_iff (ξ η : Bdry K n) : gauge ξ η = 0 ↔ ξ = η := by
  rw [gauge, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    have h1 : ⟪(ξ : V K n), (η : V K n)⟫ = 1 := by
      rw [← inner_one_hdot, ← h, real_inner_self_eq_norm_sq, norm_one, one_pow]
    exact Bdry.ext ((inner_eq_one_iff_of_norm_eq_one ξ.norm_eq η.norm_eq).1 h1)
  · rintro rfl
    rw [hdot_self, ξ.norm_eq, one_pow, one_smul]

theorem continuous_gauge : Continuous fun x : Bdry K n × Bdry K n => gauge x.1 x.2 := by
  have hd : Continuous fun p : Bdry K n × Bdry K n => hdot (p.1 : V K n) (p.2 : V K n) := by
    unfold hdot
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_star.comp ((PiLp.continuous_apply 2 _ i).comp
      (Bdry.continuous_val.comp continuous_fst))).mul ((PiLp.continuous_apply 2 _ i).comp
      (Bdry.continuous_val.comp continuous_snd))
  exact (continuous_const.sub hd).norm

theorem gauge_smul (g : hypGroup K n) (ξ η : Bdry K n) :
    gauge (g • ξ) (g • η) =
      ‖den g (ξ : V K n)‖⁻¹ * ‖den g (η : V K n)‖⁻¹ * gauge ξ η := by
  have h := norm_one_sub_hdot_frac g ξ.norm_eq.le η.norm_eq.le
  have h1 : ‖den g (ξ : V K n)‖ ≠ 0 := norm_ne_zero_iff.2 (den_ne_zero g ξ.norm_eq.le)
  have h2 : ‖den g (η : V K n)‖ ≠ 0 := norm_ne_zero_iff.2 (den_ne_zero g η.norm_eq.le)
  rw [gauge, gauge, Bdry.val_smul, Bdry.val_smul, ← h]
  field_simp

variable (K n) in
/-- The sphere at infinity has a gauge. -/
theorem hasGauge_bdry : HasGauge (hypGroup K n) (Bdry K n) :=
  ⟨gauge, continuous_gauge, fun _ _ => norm_nonneg _, gauge_eq_zero_iff, fun g =>
    ⟨fun ξ => ‖den g (ξ : V K n)‖⁻¹,
      fun ξ => inv_pos.2 (norm_pos_iff.2 (den_ne_zero g ξ.norm_eq.le)), gauge_smul g⟩⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
