/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Surface.Curve
public import LochNessFiniteQuotients.Topology.PointPush

/-!
# A full turn in a chart whose image is a ring

`e` is a chart of the surface whose image is the ring `r₀ < |v| < r₁`. `exists_turn` gives a
homeomorphism of the surface that turns the circle `|v| = t` by an angle that grows from `0` to
`2π`. It preserves the orientation and is the identity outside a smaller closed ring.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set Metric Topology

/-! ### Turning the circles of the plane -/

/-- The circle of radius `t` around `0` is turned by the angle `ρ t`. -/
noncomputable def turnFun (ρ : ℝ → ℝ) (v : ℂ) : ℂ := v * Complex.exp (ρ ‖v‖ * Complex.I)

theorem norm_turnFun (ρ : ℝ → ℝ) (v : ℂ) : ‖turnFun ρ v‖ = ‖v‖ := by
  unfold turnFun
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem continuous_turnFun {ρ : ℝ → ℝ} (hρ : Continuous ρ) : Continuous (turnFun ρ) :=
  continuous_id.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (hρ.comp continuous_norm)).mul continuous_const))

theorem turnFun_turnFun {ρ σ : ℝ → ℝ} (h : ∀ t, ρ t + σ t = 0) (v : ℂ) :
    turnFun σ (turnFun ρ v) = v := by
  have h1 : turnFun σ (turnFun ρ v) =
      v * Complex.exp (ρ ‖v‖ * Complex.I) * Complex.exp (σ ‖turnFun ρ v‖ * Complex.I) := rfl
  have h2 : (ρ ‖v‖ : ℂ) * Complex.I + σ ‖v‖ * Complex.I = 0 := by
    rw [← add_mul, ← Complex.ofReal_add, h, Complex.ofReal_zero, zero_mul]
  rw [h1, norm_turnFun, mul_assoc, ← Complex.exp_add, h2, Complex.exp_zero, mul_one]

/-- `turnFun ρ` as a homeomorphism. -/
noncomputable def turnHomeo (ρ : ℝ → ℝ) (hρ : Continuous ρ) : ℂ ≃ₜ ℂ where
  toFun := turnFun ρ
  invFun := turnFun fun t => -ρ t
  left_inv := turnFun_turnFun fun t => add_neg_cancel (ρ t)
  right_inv := turnFun_turnFun fun t => neg_add_cancel (ρ t)
  continuous_toFun := continuous_turnFun hρ
  continuous_invFun := continuous_turnFun hρ.neg

/-- An angle that grows from `0` at `s₀` to `2π` at `s₁`. -/
noncomputable def ramp (s₀ s₁ t : ℝ) : ℝ := 2 * Real.pi * max 0 (min 1 ((t - s₀) / (s₁ - s₀)))

theorem continuous_ramp (s₀ s₁ : ℝ) : Continuous (ramp s₀ s₁) :=
  continuous_const.mul (continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const _)))

theorem ramp_of_le {s₀ s₁ t : ℝ} (h : s₀ < s₁) (ht : t ≤ s₀) : ramp s₀ s₁ t = 0 := by
  have h1 : (t - s₀) / (s₁ - s₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold ramp
  rw [max_eq_left ((min_le_right _ _).trans h1), mul_zero]

theorem ramp_of_ge {s₀ s₁ t : ℝ} (h : s₀ < s₁) (ht : s₁ ≤ t) : ramp s₀ s₁ t = 2 * Real.pi := by
  have h1 : 1 ≤ (t - s₀) / (s₁ - s₀) := (one_le_div (by linarith)).2 (by linarith)
  unfold ramp
  rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]

theorem turnFun_ramp {s₀ s₁ : ℝ} (h : s₀ < s₁) {v : ℂ} (hv : ¬ (s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁)) :
    turnFun (ramp s₀ s₁) v = v := by
  unfold turnFun
  rcases le_total ‖v‖ s₀ with h1 | h1
  · rw [ramp_of_le h h1, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  · have h2 : s₁ ≤ ‖v‖ := le_of_not_ge fun h3 => hv ⟨h1, h3⟩
    rw [ramp_of_ge h h2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
      mul_one]

/-! ### Twists of the surface -/

section Chart

variable (e : OpenPartialHomeomorph Surface ℂ) {r₀ s₀ s₁ r₁ : ℝ}

theorem isClosed_ring_in_chart (h1 : r₀ < s₀) (h3 : s₁ < r₁)
    (ht : e.target = {v | r₀ < ‖v‖ ∧ ‖v‖ < r₁}) :
    IsClosed {x | x ∈ e.source ∧ s₀ ≤ ‖e x‖ ∧ ‖e x‖ ≤ s₁} := by
  have hKc : IsCompact {v : ℂ | s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁} := by
    refine (isCompact_closedBall (0 : ℂ) s₁).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    exact hv.2
  have hK : {v : ℂ | s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁} ⊆ e.target := by
    rw [ht]
    exact fun v hv => ⟨h1.trans_le hv.1, hv.2.trans_lt h3⟩
  have h : {x | x ∈ e.source ∧ s₀ ≤ ‖e x‖ ∧ ‖e x‖ ≤ s₁} =
      e.symm '' {v : ℂ | s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁} := by
    refine Subset.antisymm (fun x hx => ⟨e x, hx.2, e.left_inv hx.1⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨e.map_target (hK hv), ?_⟩
    rw [e.right_inv (hK hv)]
    exact hv
  rw [h]
  exact (hKc.image_of_continuousOn (e.continuousOn_symm.mono hK)).isClosed

/-- The image of the chart is unchanged by all rotations. -/
theorem rotation_mem_target (ht : e.target = {v | r₀ < ‖v‖ ∧ ‖v‖ < r₁}) (v : ℂ) (hv : v ∈ e.target)
    (θ : ℝ) : v * Complex.exp (θ * Complex.I) ∈ e.target := by
  rw [ht] at hv ⊢
  change r₀ < ‖v * Complex.exp (θ * Complex.I)‖ ∧ ‖v * Complex.exp (θ * Complex.I)‖ < r₁
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hv

/-- **A full turn in a chart whose image is a ring**, with its formula. -/
theorem exists_turn (h1 : r₀ < s₀) (h2 : s₀ < s₁) (h3 : s₁ < r₁)
    (ht : e.target = {v | r₀ < ‖v‖ ∧ ‖v‖ < r₁}) :
    ∃ T : Surface ≃ₜ Surface, T ∈ orientationPreserving ∧
      T ∈ supportedIn {x | x ∈ e.source ∧ s₀ ≤ ‖e x‖ ∧ ‖e x‖ ≤ s₁} ∧
      (∀ x ∈ e.source, T x = e.symm (e x * Complex.exp (ramp s₀ s₁ ‖e x‖ * Complex.I))) ∧
      ∀ x, x ∉ e.source → T x = x := by
  have hKc : IsCompact {v : ℂ | s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁} := by
    refine (isCompact_closedBall (0 : ℂ) s₁).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    exact hv.2
  have hK : {v : ℂ | s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁} ⊆ e.target := by
    rw [ht]
    exact fun v hv => ⟨h1.trans_le hv.1, hv.2.trans_lt h3⟩
  have hρ := continuous_ramp s₀ s₁
  let f : ℂ ≃ₜ ℂ := turnHomeo (ramp s₀ s₁) hρ
  have hf : ∀ v, v ∉ {v : ℂ | s₀ ≤ ‖v‖ ∧ ‖v‖ ≤ s₁} → f v = v := fun v hv => turnFun_ramp h2 hv
  let T : Surface ≃ₜ Surface := extHomeo e hKc hK f hf
  have hTe : ∀ x ∈ e.source,
      T x = e.symm (e x * Complex.exp (ramp s₀ s₁ ‖e x‖ * Complex.I)) := fun x hx => ite_eq_left hx
  have hTo : ∀ x, x ∉ e.source → T x = x := fun x hx => ite_eq_right hx
  have hTs : T ∈ supportedIn {x | x ∈ e.source ∧ s₀ ≤ ‖e x‖ ∧ ‖e x‖ ≤ s₁} := by
    intro x hx
    by_cases hxe : x ∈ e.source
    · have h6 : e x * Complex.exp (ramp s₀ s₁ ‖e x‖ * Complex.I) = e x :=
        turnFun_ramp h2 fun h7 => hx ⟨hxe, h7⟩
      rw [hTe x hxe, h6, e.left_inv hxe]
    · exact hTo x hxe
  exact ⟨T, mem_orientationPreserving_of_rotation e hρ (isClosed_ring_in_chart e h1 h3 ht)
    (fun x hx => hx.1) hTs (rotation_mem_target e ht) hTe, hTs, hTe, hTo⟩

end Chart

end LochNessFiniteQuotients
