/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Every

/-!
# Chapter 2: every exponent for two balls

The second half of Lemma 2.1: for all points in two balls of radius `D W` at distance `s ~ L`, the
amount by which the cost falls below the distance has every exponential moment. The segment of the
centres is prolonged by `τ s` on both sides, the single segment has every moment, and the two
connections have a small norm.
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

set_option maxHeartbeats 1600000 in
/-- **Every exponent for two balls.** -/
theorem exists_box_lower (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (D lam : ℝ) (hD : 1 ≤ D) (hlam : 0 ≤ lam) :
    ∃ C η L0 : ℝ, 0 < C ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → ∀ x y : ℂ, L ≤ dist x y → dist x y ≤ 2 * L →
            ∃ Z : Ω → ℝ, AEMeasurable Z P ∧ (∀ a, 0 ≤ Z a) ∧
              (∫⁻ a, ENNReal.ofReal (exp (lam * Z a / A)) ∂P ≤ ENNReal.ofReal C) ∧
              ∀ᵐ a ∂P, ∀ u v : ℂ, dist u x ≤ D * √(L * A) → dist v y ≤ D * √(L * A) →
                (nearest (ω a) u).Subsingleton → (nearest (ω a) v).Subsingleton →
                  dist u v - cst E μ (ω a) u v ≤ Z a := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hD0 : 0 < D := one_pos.trans_le hD
  obtain ⟨C1, hC1, hsh⟩ := exists_short.{u} E hE α hα hα3
  obtain ⟨Ce, ηe, Le, hCe, hηe, hLe, hev⟩ :=
    exists_every.{u} E hE α hα hα3 μ hμ (9 * lam) 1 3 (by positivity) one_pos (by norm_num)
  set τ : ℝ := min (1 / 16) ((1 / (6 * lam * C1 + 1)) ^ α⁻¹) with hτ
  have hbase : 0 < 1 / (6 * lam * C1 + 1) := by positivity
  have hτ0 : 0 < τ := lt_min (by norm_num) (rpow_pos_of_pos hbase _)
  have hτ16 : τ ≤ 1 / 16 := min_le_left _ _
  have hτα : τ ^ α ≤ 1 / (6 * lam * C1 + 1) := by
    have h := rpow_le_rpow hτ0.le (min_le_right _ _ : τ ≤ _) hα.le
    rwa [rpow_inv_rpow hbase.le hα.ne'] at h
  have hτa0 : 0 < τ ^ α := rpow_pos_of_pos hτ0 _
  set Ds : ℝ := D / τ with hDs
  have hDs1 : 1 ≤ Ds := by
    rw [hDs, le_div_iff₀ hτ0]; linarith
  set c0 : ℝ := 4 * D ^ 2 + 4 * C1 * Ds ^ 2 with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set η : ℝ := min ηe ((τ / (16 * D)) ^ 2) with hη
  have hη0 : 0 < η := lt_min hηe (by positivity)
  refine ⟨exp (lam * c0) * ((Ce + 2 + 2) / 3), η, max Le (16 / τ), by positivity, hη0,
    hLe.trans (le_max_left _ _), fun Ω _ P _ ω hω L A hS hL hA x y hs1 hs2 => ?_⟩
  have hLe' : Le ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := hLe.trans hLe'
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hτL : 16 ≤ τ * L := by
    have h := (le_max_right _ _).trans hL
    rw [div_le_iff₀ hτ0] at h
    linarith
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  set s : ℝ := dist x y with hsd
  have hs0 : 0 < s := hL0.trans_le hs1
  set e : ℂ := (y - x) / (s : ℂ) with he
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, norm_of_nonneg hs0.le, ← dist_eq_norm, dist_comm, ← hsd,
      div_self hs0.ne']
  have hy : y = x + e * (s : ℂ) := by rw [he, div_mul_cancel₀ _ hsC, add_sub_cancel]
  have hee : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he1]
    simp
  set t : ℝ := τ * s with ht
  have ht16 : 16 ≤ t := hτL.trans (mul_le_mul_of_nonneg_left hs1 hτ0.le)
  have ht0 : 0 < t := by linarith
  have htL : t ≤ L := by
    have h1 := mul_le_mul hτ16 hs2 hs0.le (by norm_num)
    linarith
  set W : ℝ := √(L * A) with hW
  have hW2 : W ^ 2 = L * A := sq_sqrt (by positivity)
  have hW0 : 0 ≤ W := sqrt_nonneg _
  have hDW : D * W ≤ t / 16 := by
    have h1 : W ≤ τ / (16 * D) * L := by
      refine (sq_le_sq₀ hW0 (by positivity)).1 ?_
      rw [hW2, mul_pow, pow_two L, ← mul_assoc]
      have h2 := mul_le_mul_of_nonneg_left
        (hA.trans (mul_le_mul_of_nonneg_right (min_le_right ηe _) hL0.le)) hL0.le
      exact h2.trans (le_of_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left h1 hD0.le
    have e1 : D * (τ / (16 * D) * L) = τ * L / 16 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hs1 hτ0.le
    linarith
  set Qt : ℝ := Qs α L A t with hQt
  have hQt0 : 0 < Qt := Qs_pos hL0 hA0 ht0
  have hQthi : Qt ≤ τ ^ α * (2 * A) := by
    rw [hQt, ht, Qs_mul hL0 hτ0.le hs0.le]
    refine mul_le_mul_of_nonneg_left ?_ hτa0.le
    unfold Qs
    refine mul_le_mul_of_nonneg_right ?_ hA0.le
    have h1 : s / L ≤ 2 := (div_le_iff₀ hL0).2 hs2
    refine (rpow_le_rpow (div_nonneg hs0.le hL0.le) h1 hα.le).trans ?_
    have := rpow_le_rpow_of_exponent_le one_le_two (show α ≤ 1 by linarith)
    rwa [rpow_one] at this
  have hQtlo : τ * A ≤ Qt := by
    rw [hQt, ht, Qs_mul hL0 hτ0.le hs0.le]
    have h1 : τ ≤ τ ^ α := by
      have := rpow_le_rpow_of_exponent_ge hτ0 (show τ ≤ 1 by linarith) (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    have h2 : A ≤ Qs α L A s := by
      unfold Qs
      exact le_mul_of_one_le_left hA0.le (one_le_rpow ((one_le_div hL0).2 hs1) hα.le)
    exact mul_le_mul h1 h2 hA0.le hτa0.le
  have hwidth : |(0 : ℝ)| + D * W ≤ Ds * √(t * Qt) := by
    rw [abs_zero, zero_add]
    have h1 : τ * W ≤ √(t * Qt) := by
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, hW2]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hs1 hτ0.le) hQtlo (by positivity)
        (by positivity)
      exact le_trans (le_of_eq (by ring)) h2
    have h3 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hDs1)
    have e1 : Ds * (τ * W) = D * W := by rw [hDs]; field_simp
    linarith
  -- the two connections
  have conn : ∀ (z f : ℂ), ‖f‖ = 1 → ∃ U : Ω → ℝ, ExpBound P U (C1 * Qt) ∧
      ∀ᵐ a ∂P, ∀ a' b' : ℝ, |a'| ≤ D * W → |b'| ≤ D * W →
        cst E μ (ω a) z (z + f * ⟨t + a', b'⟩) - (t + a') ≤ C1 * Ds ^ 2 * Qt + U a := by
    intro z f hf
    obtain ⟨U, hU, h⟩ := hsh Ω P ω hω μ hμ L A hS z f hf t (D * W) (D * W) 0 Ds ht16 htL
      (by positivity) hDW (by positivity) hDs1 hwidth
    refine ⟨U, hU, h.mono fun a ha a' b' h1 h2 => ?_⟩
    have := ha a' b' h1 h2
    rwa [zero_add] at this
  set v0 : ℂ := x - e * (t : ℂ) with hv0
  set w0 : ℂ := y + e * (t : ℂ) with hw0
  have hme : ‖-e‖ = 1 := by rw [norm_neg, he1]
  obtain ⟨U1, hU1, h1⟩ := conn v0 e he1
  obtain ⟨U2, hU2, h2⟩ := conn w0 (-e) hme
  -- the long segment
  set l : ℝ := s + 2 * t with hl
  have htL16 : t ≤ L / 8 := by
    have h1 := mul_le_mul hτ16 hs2 hs0.le (by norm_num)
    linarith
  have hlL : 1 * L ≤ l := by rw [one_mul]; linarith [hl]
  have hl3 : l ≤ 3 * L := by linarith [hl]
  have ew : w0 = v0 + e * (l : ℂ) := by
    rw [hw0, hv0, hl, hy]
    push_cast
    ring
  have hlong := hev Ω P ω hω L A hS hLe' (hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    hL0.le)) v0 e he1 l hlL hl3
  rw [← ew] at hlong
  set X : Ω → ℝ := fun a => cst E μ (ω a) v0 w0 - l with hX
  have hXm : Measurable X := (measurable_cst hω hE μ v0 w0).sub_const _
  set Z : Ω → ℝ := fun a => c0 * A + |X a| + |U1 a| + |U2 a| with hZ
  refine ⟨Z, ?_, fun a => ?_, ?_, ?_⟩
  · exact (((aemeasurable_const.add (measurable_norm.comp hXm).aemeasurable).add
      (continuous_abs.comp_aestronglyMeasurable hU1.meas).aemeasurable).add
      (continuous_abs.comp_aestronglyMeasurable hU2.meas).aemeasurable)
  · simp only [hZ]; positivity
  · have hQl : Qs α L A l ≤ 3 * A := by
      unfold Qs
      refine mul_le_mul_of_nonneg_right ?_ hA0.le
      have h3 : l / L ≤ 3 := (div_le_iff₀ hL0).2 hl3
      refine (rpow_le_rpow (div_nonneg (by linarith) hL0.le) h3 hα.le).trans ?_
      have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
        (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    have hQl0 : 0 < Qs α L A l := Qs_pos hL0 hA0 (by linarith)
    have small : ∀ U : Ω → ℝ, ExpBound P U (C1 * Qt) →
        ∫⁻ a, ENNReal.ofReal (exp (3 * lam * |U a| / A)) ∂P ≤ ENNReal.ofReal 2 := by
      intro U hU
      have key : ∀ a, 3 * lam * |U a| / A ≤ |U a| / (C1 * Qt) := by
        intro a
        rw [div_le_div_iff₀ hA0 (mul_pos hC1 hQt0)]
        have h3 : 3 * lam * (C1 * Qt) ≤ A := by
          have h4 := mul_le_mul_of_nonneg_left hQthi (show 0 ≤ 3 * lam * C1 by positivity)
          have h5 := mul_le_mul_of_nonneg_left hτα (show 0 ≤ 6 * lam * C1 * A by positivity)
          have h6 : 6 * lam * C1 * A * (1 / (6 * lam * C1 + 1)) ≤ A := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith
          linarith
        have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (U a))
        linarith
      refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (key a))).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hU.integrable (ae_of_all _ fun _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hU.le_two
    have big : ∫⁻ a, ENNReal.ofReal (exp (3 * lam * |X a| / A)) ∂P ≤ ENNReal.ofReal Ce := by
      refine le_trans (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) hlong
      change 3 * lam * |X a| / A ≤ 9 * lam * |X a| / Qs α L A l
      rw [div_le_div_iff₀ hA0 hQl0]
      have := mul_le_mul_of_nonneg_left hQl (show 0 ≤ 3 * lam * |X a| by positivity)
      linarith
    have amgm : ∀ p q r : ℝ, exp (p + q + r) ≤ (exp (3 * p) + exp (3 * q) + exp (3 * r)) / 3 := by
      intro p q r
      have h3 := convexOn_exp.2 (mem_univ (3 * p))
        (mem_univ ((3 * q + 3 * r) / 2)) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        (show (0 : ℝ) ≤ 2 / 3 by norm_num) (by norm_num)
      have h4 := convexOn_exp.2 (mem_univ (3 * q)) (mem_univ (3 * r))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at h3 h4
      have e1 : 1 / 3 * (3 * p) + 2 / 3 * ((3 * q + 3 * r) / 2) = p + q + r := by ring
      have e2 : 1 / 2 * (3 * q) + 1 / 2 * (3 * r) = (3 * q + 3 * r) / 2 := by ring
      rw [e1] at h3
      rw [e2] at h4
      linarith
    set F : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (3 * lam * |X a| / A)) with hF
    set G : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (3 * lam * |U1 a| / A)) with hG
    set H : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (3 * lam * |U2 a| / A)) with hH
    have hFm : Measurable F := ENNReal.measurable_ofReal.comp (measurable_exp.comp
      (((measurable_norm.comp hXm).const_mul (3 * lam)).div_const A))
    have hGm : AEMeasurable G P := ENNReal.measurable_ofReal.comp_aemeasurable
      (measurable_exp.comp_aemeasurable
        (((continuous_abs.comp_aestronglyMeasurable hU1.meas).aemeasurable.const_mul
          (3 * lam)).div_const A))
    set k : ℝ≥0∞ := ENNReal.ofReal (exp (lam * c0) / 3) with hk
    have pt : ∀ a, ENNReal.ofReal (exp (lam * Z a / A)) ≤ k * (F a + G a + H a) := by
      intro a
      simp only [hk, hF, hG, hH]
      rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : lam * Z a / A = lam * c0
          + (lam * |X a| / A + lam * |U1 a| / A + lam * |U2 a| / A) := by
        simp only [hZ]
        field_simp
        ring
      have e2 : ∀ w : ℝ, 3 * lam * w / A = 3 * (lam * w / A) := fun w => by ring
      rw [e1, exp_add, e2, e2, e2, div_mul_eq_mul_div, mul_div_assoc (exp (lam * c0))]
      exact mul_le_mul_of_nonneg_left (amgm _ _ _) (exp_pos _).le
    refine (lintegral_mono pt).trans ?_
    have e3 : ∫⁻ a, F a + G a + H a ∂P = (∫⁻ a, F a ∂P) + (∫⁻ a, G a ∂P) + ∫⁻ a, H a ∂P := by
      have hFG : AEMeasurable (fun a => F a + G a) P := hFm.aemeasurable.add hGm
      rw [lintegral_add_left' hFG, lintegral_add_left hFm]
    rw [lintegral_const_mul' _ _ (by rw [hk]; exact ENNReal.ofReal_ne_top), e3]
    refine (mul_le_mul_right (add_le_add (add_le_add big (small U1 hU1)) (small U2 hU2)) _).trans ?_
    rw [hk, ← ENNReal.ofReal_add hCe.le zero_le_two,
      ← ENNReal.ofReal_add (by positivity) zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · filter_upwards [h1, h2, Rate.ae_triangle_sub hω hE] with a c1 c2 tri u v hu hv nu nv
    set p : ℂ := (starRingEnd ℂ) e * (u - x) with hp
    set q : ℂ := (starRingEnd ℂ) e * (y - v) with hq
    have eu : u = x + e * p := by rw [hp, ← mul_assoc, hee, one_mul, add_sub_cancel]
    have ev : v = y - e * q := by rw [hq, ← mul_assoc, hee, one_mul, sub_sub_cancel]
    have np : ‖p‖ ≤ D * W := by
      rw [hp, norm_mul, Complex.norm_conj, he1, one_mul, ← dist_eq_norm]; exact hu
    have nq : ‖q‖ ≤ D * W := by
      rw [hq, norm_mul, Complex.norm_conj, he1, one_mul, ← dist_eq_norm, dist_comm]; exact hv
    have pre := (Complex.abs_re_le_norm p).trans np
    have pim := (Complex.abs_im_le_norm p).trans np
    have qre := (Complex.abs_re_le_norm q).trans nq
    have qim := (Complex.abs_im_le_norm q).trans nq
    have k1 := c1 p.re p.im pre pim
    have k2 := c2 q.re q.im qre qim
    have e1 : v0 + e * ⟨t + p.re, p.im⟩ = u := by
      have e2 : (⟨t + p.re, p.im⟩ : ℂ) = (t : ℂ) + p := by apply Complex.ext <;> simp
      rw [e2, hv0]
      conv_rhs => rw [eu]
      ring
    have e3 : w0 + -e * ⟨t + q.re, q.im⟩ = v := by
      have e2 : (⟨t + q.re, q.im⟩ : ℂ) = (t : ℂ) + q := by apply Complex.ext <;> simp
      rw [e2, hw0]
      conv_rhs => rw [ev]
      ring
    rw [e1] at k1
    rw [e3, cst_comm hE] at k2
    have t1 := tri v0 u w0 nu
    have t2 := tri u v w0 nv
    have t3 : cst E μ (ω a) v0 w0
        ≤ cst E μ (ω a) v0 u + cst E μ (ω a) u v + cst E μ (ω a) v w0 := by
      have h3 : Rate.T E (ω a) v0 w0
          ≤ Rate.T E (ω a) v0 u + Rate.T E (ω a) u v + Rate.T E (ω a) v w0 := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hμ0.le
      simp only [add_div] at h4
      exact h4
    have hdist : dist u v ≤ s - p.re - q.re + 4 * D ^ 2 * A := by
      have e4 : v - u = e * ⟨s - p.re - q.re, -p.im - q.im⟩ := by
        have e5 : (⟨s - p.re - q.re, -p.im - q.im⟩ : ℂ) = (s : ℂ) - p - q := by
          apply Complex.ext <;> simp
        rw [e5]
        conv_lhs => rw [ev, eu, hy]
        ring
      rw [dist_comm, dist_eq_norm, e4, norm_mul, he1, one_mul]
      have pre' := abs_le.1 pre
      have qre' := abs_le.1 qre
      have htau : t ≤ s / 16 := by
        have := mul_le_mul_of_nonneg_right hτ16 hs0.le
        linarith
      have h3 := norm_le_re_add (w := (⟨s - p.re - q.re, -p.im - q.im⟩ : ℂ))
        (show 0 < s / 2 by positivity) (show s / 2 ≤ s - p.re - q.re by linarith)
      change _ ≤ s - p.re - q.re + (-p.im - q.im) ^ 2 / (2 * (s / 2)) at h3
      refine h3.trans (add_le_add le_rfl ?_)
      rw [div_le_iff₀ (by positivity)]
      have h4 : |-p.im - q.im| ≤ 2 * (D * W) := (abs_sub _ _).trans (by rw [abs_neg]; linarith)
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [sq_abs, mul_pow, mul_pow, hW2] at h5
      have h6 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 4 * D ^ 2 * A by positivity)
      linarith
    have hQtA : Qt ≤ 2 * A := hQthi.trans (mul_le_of_le_one_left (by positivity)
      (rpow_le_one hτ0.le (by linarith) hα.le))
    have hdet := mul_le_mul_of_nonneg_left hQtA (show 0 ≤ 2 * C1 * Ds ^ 2 by positivity)
    have hXa : -|X a| ≤ X a := neg_abs_le _
    have eX : X a = cst E μ (ω a) v0 w0 - l := rfl
    have u1 := le_abs_self (U1 a)
    have u2 := le_abs_self (U2 a)
    have ec : c0 * A = 4 * D ^ 2 * A + 2 * C1 * Ds ^ 2 * (2 * A) := by rw [hc0]; ring
    change dist u v - cst E μ (ω a) u v ≤ c0 * A + |X a| + |U1 a| + |U2 a|
    linarith

end Ch2
end ProximityRoutesKPZ
