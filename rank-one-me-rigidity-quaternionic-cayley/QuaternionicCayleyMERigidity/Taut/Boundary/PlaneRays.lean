/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneAxis

/-!
# Isometries take rays to asymptotic rays

`ray b t` is the point at distance `t` from the centre of a hyperbolic plane in the direction `b`.
For every isometry `g` and every `b` there is a number `s` with

  `d(g (ray b t), ray (g b) (t + s)) → 0` for `t → ∞`

(`rays`). This property of the pair `(g, b)` passes to products and inverses. It is clear for
isometries that fix the centre, and for `M.tra x` and the pole it is read off in the Siegel domain,
where `e^{2s}` is the height of `x`. Every isometry is made of these.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

/-- `tra x` moves the ray to the pole to an asymptotic ray. -/
theorem tendsto_tra_ray (x : E) : Tendsto (fun t => M.dst (act (M.tra x) (ray M.pole t))
    (ray M.pole (t + Real.log (M.height (M.siegel x)) / 2))) atTop (𝓝 0) := by
  have h0 := height_siegel_pos (M := M) x
  obtain ⟨b, hb⟩ : ∃ b, b = ‖(M.siegel x).1 - (M.height (M.siegel x) + 1) • M.one‖ := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact norm_nonneg _
  refine tendsto_zero_of_sq_le (g := fun t => 2 * (b / M.height (M.siegel x) *
    Real.exp (-t) ^ 2)) (fun t => dst_nonneg _ _) (fun t => ?_) ?_
  · have hT := Real.exp_pos (2 * t)
    have h1 : Real.exp (2 * (t + Real.log (M.height (M.siegel x)) / 2)) =
        M.height (M.siegel x) * Real.exp (2 * t) := by
      have h : 2 * (t + Real.log (M.height (M.siegel x)) / 2) =
          Real.log (M.height (M.siegel x)) + 2 * t := by ring
      rw [h, Real.exp_add, Real.exp_log h0]
    have h2 : M.height (M.siegel (act (M.tra x) (ray M.pole t))) =
        M.height (M.siegel x) * Real.exp (2 * t) := by
      rw [height_siegel_tra, siegel_ray_pole, height_axis]
    have h3 : M.height (M.siegel (ray M.pole (t + Real.log (M.height (M.siegel x)) / 2))) =
        M.height (M.siegel x) * Real.exp (2 * t) := by
      rw [siegel_ray_pole, height_axis, h1]
    have h4 : M.ker (M.siegel (act (M.tra x) (ray M.pole t)))
        (M.siegel (ray M.pole (t + Real.log (M.height (M.siegel x)) / 2))) ≤
          (2 * (M.height (M.siegel x) * Real.exp (2 * t)) + b) ^ 2 := by
      rw [siegel_tra, siegel_ray_pole, siegel_ray_pole, h1, hb]
      generalize M.siegel x = w at h0 ⊢
      generalize Real.exp (2 * t) = T at hT ⊢
      have e1 : (M.tr w ((T + 1) • M.one, 0)).1 +
          M.conj ((M.height w * T + 1) • M.one) - (2 : ℝ) • M.one -
            (2 : ℝ) • M.star (0 : V) (M.tr w ((T + 1) • M.one, 0)).2 =
          (2 * (M.height w * T)) • M.one + (w.1 - (M.height w + 1) • M.one) := by
        rw [M.conj_smul, M.conj_one, map_zero, zero_apply]
        change M.height w • ((T + 1) • M.one - M.one) + w.1 - M.height w • M.one +
          (2 * √(M.height w)) • M.star w.2 (0 : V) + (M.height w * T + 1) • M.one -
            (2 : ℝ) • M.one - (2 : ℝ) • (0 : W) = _
        rw [map_zero]
        module
      change ‖(M.tr w ((T + 1) • M.one, 0)).1 +
          M.conj ((M.height w * T + 1) • M.one) - (2 : ℝ) • M.one -
            (2 : ℝ) • M.star (0 : V) (M.tr w ((T + 1) • M.one, 0)).2‖ ^ 2 ≤ _
      rw [e1]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_of_eq ?_)) 2
      rw [norm_smul, M.norm_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_pos h0 hT).le)]
    refine (dst_sq_le (mul_pos h0 hT) hb0 h2 h3 h4).trans (le_of_eq ?_)
    have h5 : Real.exp (-t) ^ 2 * Real.exp (2 * t) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have h6 : b / (M.height (M.siegel x) * Real.exp (2 * t)) =
        b / M.height (M.siegel x) * Real.exp (-t) ^ 2 := by
      rw [div_eq_iff (mul_pos h0 hT).ne']
      have h7 : b / M.height (M.siegel x) * M.height (M.siegel x) = b := div_mul_cancel₀ _ h0.ne'
      linear_combination (-(b / M.height (M.siegel x) * M.height (M.siegel x))) * h5 - h7
    rw [h6]
  · have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.pow 2).const_mul
      (b / M.height (M.siegel x))).const_mul 2
    have h3 : 2 * (b / M.height (M.siegel x) * 0 ^ 2) = 0 := by ring
    rw [h3] at h1
    exact h1

section Boundary

variable [FiniteDimensional ℝ E]

/-- `g` takes the ray to `b` to a ray that is asymptotic to the ray to `g b`. -/
def TakesRay (g : M.Isom) (b : Bary.Boundary E) : Prop :=
  ∃ s : ℝ, Tendsto (fun t => M.dst (act g (ray b t)) (ray (g • b) (t + s))) atTop (𝓝 0)

theorem TakesRay.mul {g h : M.Isom} {b : Bary.Boundary E} (h1 : TakesRay g (h • b))
    (h2 : TakesRay h b) : TakesRay (g * h) b := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine ⟨r + s, ?_⟩
  have h3 := hr.add (hs.comp (tendsto_atTop_add_const_right atTop r tendsto_id))
  rw [add_zero] at h3
  refine squeeze_zero (fun t => dst_nonneg _ _) (fun t => ?_) h3
  have h4 := dst_triangle (M := M) (act g (act h (ray b t))) (act g (ray (h • b) (t + r)))
    (ray (g • h • b) (t + r + s))
  rw [dst_act] at h4
  rw [act_mul, mul_smul, ← add_assoc]
  exact h4

theorem TakesRay.inv {g : M.Isom} {b : Bary.Boundary E} (h : TakesRay g b) :
    TakesRay g⁻¹ (g • b) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨-s, (hs.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr fun t => ?_⟩
  change M.dst (act g (ray b (t + -s))) (ray (g • b) (t + -s + s)) = _
  rw [neg_add_cancel_right, inv_smul_smul, dst_comm, ← dst_act g (act g⁻¹ _), act_act_inv]

theorem takesRay_of_fix {k : M.Isom} (hk : act k 0 = 0) (b : Bary.Boundary E) :
    TakesRay k b := by
  obtain ⟨A, h1, h2, -⟩ := exists_linear_of_fix k hk
  refine ⟨0, tendsto_const_nhds.congr fun t => ?_⟩
  have h : act k (ray b t) = ray (k • b) t := by
    rw [← ofPt_pt (act k (ray b t)), h1, pt_ray, map_smul, ← h2, ray]
  rw [add_zero, h, dst_self]

omit [FiniteDimensional ℝ E] in
/-- Every isometry is a product of one that fixes the centre and the inverse of a map `tra y`. -/
theorem act_mul_tra (g : M.Isom) : act (g * M.tra (act g⁻¹ 0)) 0 = 0 := by
  rw [act_mul, act_tra_zero, act_act_inv]

theorem takesRay_pole (g : M.Isom) : TakesRay g M.pole := by
  have h1 : TakesRay (M.tra (act g⁻¹ 0)) M.pole := by
    refine ⟨Real.log (M.height (M.siegel (act g⁻¹ 0))) / 2, ?_⟩
    rw [tra_smul_pole]
    exact tendsto_tra_ray _
  have h2 := h1.inv
  rw [tra_smul_pole] at h2
  have h3 := (takesRay_of_fix (act_mul_tra g) _).mul h2
  rwa [mul_inv_cancel_right] at h3

theorem takesRay (g : M.Isom) (b : Bary.Boundary E) : TakesRay g b := by
  haveI := isPretransitive_boundary (M := M)
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq M.Isom M.pole b
  have h1 : TakesRay (g * h) (h⁻¹ • h • M.pole) := by
    rw [inv_smul_smul]
    exact takesRay_pole _
  have h2 := h1.mul (takesRay_pole h).inv
  rwa [mul_inv_cancel_right] at h2

variable (M) in
/-- **The rays from the centre**, for a group that acts through isometries. -/
noncomputable def rays (Γ : Type*) [Group Γ] [MulAction Γ M.Point] [MulAction Γ (Bary.Boundary E)]
    (f : Γ → M.Isom) (h1 : ∀ (g : Γ) (y : M.Point), g • y = f g • y)
    (h2 : ∀ (g : Γ) (b : Bary.Boundary E), g • b = f g • b) :
    Ergodic.Rays Γ M.Point (Bary.Boundary E) where
  ray b t := M.chart.symm (ray b t)
  continuous_ray := M.chart.symm.continuous.comp continuous_ray
  asymptotic g b := by
    obtain ⟨s, hs⟩ := takesRay (f g) b
    refine ⟨s, hs.congr fun t => ?_⟩
    rw [h1, h2]
    rfl

end Boundary

end QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model
