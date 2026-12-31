/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Every

/-!
# Chapter 2: the setting at a larger scale, and the bounds on balls

The setting of Lemmas 2.1 and 2.2 at the scale `L` gives the setting at the scale `M L`, with a
larger constant; this is how distances above `L` are reached. The first bound on two balls.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {μ α L A : ℝ}

/-- An exponential integral gives a norm. -/
lemma expBound_of_lintegral [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {Q C K : ℝ}
    (hQ : 0 < Q) (hC : 0 ≤ C) (hK : 1 ≤ K) (hCK : C ≤ K)
    (h : ∫⁻ a, ENNReal.ofReal (exp (|X a| / Q)) ∂P ≤ ENNReal.ofReal C) :
    ExpBound P X (K * Q) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hm : Measurable fun a => exp (|X a| / Q) :=
    measurable_exp.comp ((measurable_norm.comp hX).div_const Q)
  have hi : Integrable (fun a => exp (|X a| / Q)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ => (exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hI : ∫ a, exp (|X a| / Q) ∂P ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hC).1 h
  have key : ∀ a, exp (|X a| / (K * Q)) ≤ K⁻¹ * exp (|X a| / Q) + (1 - K⁻¹) := by
    intro a
    have h1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
    have h2 := convexOn_exp.2 (mem_univ (|X a| / Q)) (mem_univ (0 : ℝ))
      (inv_nonneg.2 hK0.le) (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h2
    have e : K⁻¹ * (|X a| / Q) = |X a| / (K * Q) := by field_simp
    rwa [e] at h2
  have hi2 : Integrable (fun a => K⁻¹ * exp (|X a| / Q) + (1 - K⁻¹)) P :=
    (hi.const_mul _).add (integrable_const _)
  have hi' : Integrable (fun a => exp (|X a| / (K * Q))) P := by
    refine hi2.mono' (measurable_exp.comp ((measurable_norm.comp hX).div_const _)
      ).aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [norm_of_nonneg (exp_pos _).le]
    exact key a
  refine ⟨mul_pos hK0 hQ, hX.aestronglyMeasurable, hi', ?_⟩
  refine (integral_mono hi' hi2 key).trans ?_
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  have h3 : K⁻¹ * ∫ a, exp (|X a| / Q) ∂P ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hI.trans hCK) (inv_nonneg.2 hK0.le)
    rwa [inv_mul_cancel₀ hK0.ne'] at this
  have h4 : 0 ≤ K⁻¹ := inv_nonneg.2 hK0.le
  linarith

/-- **The setting at the scale `M L`.** -/
theorem exists_setting_extend (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K η L0 : ℝ, 1 ≤ K ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → Setting E μ P ω α (M * L) (K * M ^ α * A) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  obtain ⟨C, η, L0, hC, hη, hL0, h⟩ :=
    exists_every.{u} E hE α hα hα3 μ hμ 1 1 M zero_le_one one_pos hM0.le
  refine ⟨max 1 C, η, L0, le_max_left _ _, hη, hL0, fun Ω _ P _ ω hω L A hS hL hA => ?_⟩
  set K : ℝ := max 1 C with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hL1 : 1 ≤ L := hS.one_le
  have hL0' : 0 < L := one_pos.trans_le hL1
  have hA0 : 0 < A := (rpow_pos_of_pos hL0' _).trans_le hS.rpow_le
  have hMa : 0 < M ^ α := rpow_pos_of_pos hM0 _
  have e : ∀ s : ℝ, 0 ≤ s → Qs α (M * L) (K * M ^ α * A) s = K * Qs α L A s := by
    intro s hs
    unfold Qs
    rw [div_rpow hs (mul_nonneg hM0.le hL0'.le), mul_rpow hM0.le hL0'.le,
      div_rpow hs hL0'.le]
    have := (rpow_pos_of_pos hL0' α).ne'
    field_simp
  refine ⟨one_le_mul_of_one_le_of_one_le hM hL1, ?_, fun s hs hsL => ?_⟩
  · rw [mul_rpow hM0.le hL0'.le]
    have h1 := mul_le_mul_of_nonneg_left hS.rpow_le hMa.le
    have h2 := le_mul_of_one_le_left (mul_nonneg hMa.le hA0.le) hK1
    linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hQ0 : 0 < Qs α L A s := Qs_pos hL0' hA0 hs0
  rw [e _ hs0.le]
  rcases le_or_gt (s : ℝ) L with h1 | h1
  · exact (hS.q_le s hs h1).trans (le_mul_of_one_le_left hQ0.le hK1)
  have h2 := h Ω P ω hω L A hS hL hA 0 1 norm_one (s : ℝ) (by rw [one_mul]; exact h1.le) hsL
  have h3 : ExpBound P (fun a => tau E μ ω s a - s) (K * Qs α L A s) := by
    refine expBound_of_lintegral ((measurable_tau hω hE μ s).sub_const _) hQ0 hC.le hK1
      (le_max_right _ _) (le_of_eq_of_le (lintegral_congr fun a => ?_) h2)
    have e2 : cst E μ (ω a) 0 (0 + 1 * ((s : ℝ) : ℂ)) = tau E μ ω s a := by
      rw [zero_add, one_mul]
      rfl
    rw [e2, one_mul]
  exact h3.expNorm_le

/-- **The first bound on two balls** of radius `2 W_s`. -/
theorem exists_ball_bound (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ μ : ℝ, 1 ≤ μ → ∀ L A : ℝ,
        Setting E μ P ω α L A → ∀ x y : ℂ, 1000 ≤ dist x y → 9 / 8 * dist x y ≤ L →
          Qs α L A (dist x y) ≤ dist x y / 1000000 →
          ∃ Z : Ω → ℝ, ExpBound P Z (C * Qs α L A (dist x y)) ∧
            ∀ᵐ a ∂P, ∀ u v : ℂ,
              dist u x ≤ 2 * √(dist x y * Qs α L A (dist x y)) →
              dist v y ≤ 2 * √(dist x y * Qs α L A (dist x y)) →
              (nearest (ω a) u).Subsingleton → (nearest (ω a) v).Subsingleton →
              |cst E μ (ω a) u v - dist u v| ≤ Z a := by
  obtain ⟨C, hC, h⟩ := exists_first_bound.{u} E hE α hα hα3 2 one_le_two
  refine ⟨C, hC, fun Ω _ P _ ω hω μ hμ L A hS x y hs hsL hQs => ?_⟩
  set s : ℝ := dist x y with hsd
  have hs0 : 0 < s := by linarith
  set f : ℂ := (y - x) / (s : ℂ) with hf
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hf1 : ‖f‖ = 1 := by
    rw [hf, norm_div, Complex.norm_real, norm_of_nonneg hs0.le, ← dist_eq_norm, dist_comm, ← hsd,
      div_self hs0.ne']
  have hy : y = x + f * (s : ℂ) := by
    rw [hf, div_mul_cancel₀ _ hsC, add_sub_cancel]
  obtain ⟨Z, hZ, hZb⟩ := h Ω P ω hω μ hμ L A hS x f hf1 s (by linarith) hsL
  refine ⟨Z, hZ, hZb.mono fun a ha u v hu hv nu nv => ?_⟩
  have hff : f * (starRingEnd ℂ) f = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf1]
    simp
  set p : ℂ := (starRingEnd ℂ) f * (u - x) with hp
  set q : ℂ := (starRingEnd ℂ) f * (v - y) with hq
  have eu : x + f * ⟨p.re, p.im⟩ = u := by
    rw [Complex.eta, hp, ← mul_assoc, hff, one_mul, add_sub_cancel]
  have ev : x + f * ⟨s + q.re, q.im⟩ = v := by
    have e1 : (⟨s + q.re, q.im⟩ : ℂ) = (s : ℂ) + q := by
      apply Complex.ext <;> simp
    rw [e1, mul_add, ← add_assoc, ← hy, hq, ← mul_assoc, hff, one_mul, add_sub_cancel]
  have np : ‖p‖ ≤ 2 * √(s * Qs α L A s) := by
    rw [hp, norm_mul, Complex.norm_conj, hf1, one_mul, ← dist_eq_norm]
    exact hu
  have nq : ‖q‖ ≤ 2 * √(s * Qs α L A s) := by
    rw [hq, norm_mul, Complex.norm_conj, hf1, one_mul, ← dist_eq_norm]
    exact hv
  have small : 2 * √(s * Qs α L A s) ≤ s / 256 := by
    have h1 : √(s * Qs α L A s) ≤ s / 1000 := by
      refine (sqrt_le_left (by positivity)).2 ?_
      have := mul_le_mul_of_nonneg_left hQs hs0.le
      exact this.trans_eq (by ring)
    linarith
  have := ha p.re p.im q.re q.im ((Complex.abs_re_le_norm p).trans (np.trans small))
    ((Complex.abs_im_le_norm p).trans np) ((Complex.abs_re_le_norm q).trans (nq.trans small))
    ((Complex.abs_im_le_norm q).trans nq)
  rw [eu, ev] at this
  exact this nu nv

end Ch2
end ProximityRoutesKPZ
