/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Variance

/-!
# Chapter 2, §3: the variance at records

At every large record `L` with `R(L)` small against `L`, the variance of the cost over the distance
`L` is at least a constant times `R(L) ^ 2`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- A function with an exponential norm is square integrable. -/
lemma ExpBound.integrable_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a : ℝ} (h : ExpBound P X a) (k : ℝ) :
    Integrable (fun w => (X w - k) ^ 2) P := by
  have ha := h.pos
  have hsq : Integrable (fun w => (X w) ^ 2) P := by
    refine (h.integrable.const_mul (2 * a ^ 2)).mono' (h.meas.pow 2) (ae_of_all _ fun w => ?_)
    have h1 := quadratic_le_exp_of_nonneg (div_nonneg (abs_nonneg (X w)) ha.le)
    have h2 : (|X w| / a) ^ 2 ≤ 2 * exp (|X w| / a) := by
      have : 0 ≤ |X w| / a := div_nonneg (abs_nonneg _) ha.le
      linarith
    rw [div_pow, sq_abs, div_le_iff₀ (by positivity)] at h2
    rw [norm_of_nonneg (sq_nonneg _)]
    linarith
  have e : (fun w => (X w - k) ^ 2) = fun w => X w ^ 2 - 2 * k * X w + k ^ 2 := by
    funext w; ring
  rw [e]
  exact (hsq.sub (h.integrable_self.const_mul _)).add (integrable_const _)

/-- **The variance at records** is of order `R ^ 2`. -/
theorem exists_variance (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) :
    ∃ μ : ℝ, 1 < μ ∧ (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun s => (∫ a, tau E μ ω s a ∂P) / s) atTop (𝓝 1)) ∧
    ∃ c η L0 : ℝ, 0 < c ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L : ℕ,
          IsRecord (fun n : ℕ => qdev E μ P ω n) α L → L0 ≤ (L : ℝ) →
            Rq (fun n : ℕ => qdev E μ P ω n) α L ≤ η * L →
              c * Rq (fun n : ℕ => qdev E μ P ω n) α L ^ 2
                ≤ ∫ a, (tau E μ ω L a - ∫ b, tau E μ ω L b ∂P) ^ 2 ∂P := by
  obtain ⟨μ, hμ1, hmean, p1, η1, L1, hp1, hη1, hL1, hbelow⟩ := exists_often_below.{u} E hE α hα hα3
  have hμ : 1 ≤ μ := hμ1.le
  obtain ⟨p0, η0, L2, hp0, hη0, hL2, hnd⟩ := exists_nondegenerate.{u} E hE α hα hα3 μ hμ
  obtain ⟨Cd, hCd, hdev⟩ := exists_expBound_dev.{u}
  refine ⟨μ, hμ1, fun Ω _ P _ ω hω => (hmean Ω P ω hω).1, min (p0 / 144) (p1 / 576), min η0 η1, max L1 L2,
    lt_min (by positivity) (by positivity), lt_min hη0 hη1, hL1.trans (le_max_left _ _),
    fun Ω _ P _ ω hω L hrec hL hRL => ?_⟩
  have hLL1 : L1 ≤ (L : ℝ) := (le_max_left _ _).trans hL
  have hLL2 : L2 ≤ (L : ℝ) := (le_max_right _ _).trans hL
  have hL1' : (1 : ℝ) ≤ L := hL1.trans hLL1
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1'
  set R : ℝ := Rq (fun n : ℕ => qdev E μ P ω n) α L with hR
  have hS : Setting E μ P ω α L R := setting_Rq hL1'
  have hR0 : 0 < R := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hR0' : R ≤ η0 * L := hRL.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le)
  have hR1' : R ≤ η1 * L := hRL.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
  have h0 := hnd Ω P ω hω L hrec hLL2 hR0'
  rw [← hR] at h0
  have h1 := hbelow Ω P ω hω L R hS hLL1 hR1'
  set T : Ω → ℝ := tau E μ ω L with hT
  have hTm : Measurable T := measurable_tau hω hE μ L
  have hb := hdev Ω P ω hω E hE μ hμ L hL1'
  have hTi : Integrable T P := by
    have := hb.integrable_self.add (integrable_const (L : ℝ))
    refine this.congr (ae_of_all _ fun a => ?_)
    simp [hT]
  set m : ℝ := ∫ b, T b ∂P with hm
  have hsqi : Integrable (fun a => (T a - m) ^ 2) P := by
    have := hb.integrable_sq_sub (m - L)
    refine this.congr (ae_of_all _ fun a => ?_)
    simp only [hT]
    ring
  set V : ℝ := ∫ a, (T a - m) ^ 2 ∂P with hV
  -- Chebyshev
  have cheb : ∀ t : ℝ, 0 ≤ t → ∀ q : ℝ, 0 ≤ q → ∀ B : Set Ω,
      ENNReal.ofReal q ≤ P B → (∀ a ∈ B, t ≤ |T a - m|) → q * t ^ 2 ≤ V := by
    intro t ht q hq B hB hsub
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun a => sq_nonneg (T a - m))
      hsqi (t ^ 2)
    have h3 : q ≤ P.real {a | t ^ 2 ≤ (T a - m) ^ 2} := by
      have h4 : ENNReal.ofReal q ≤ P {a | t ^ 2 ≤ (T a - m) ^ 2} := by
        refine hB.trans (measure_mono fun a ha => ?_)
        have := pow_le_pow_left₀ ht (hsub a ha) 2
        rwa [sq_abs] at this
      have h5 := ENNReal.toReal_mono (measure_ne_top P _) h4
      rwa [ENNReal.toReal_ofReal hq] at h5
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    rw [mul_comm] at h6
    exact h6.trans h2
  -- the mean is at least `L`
  have hmL : (L : ℝ) ≤ m := (hmean Ω P ω hω).2 L hL1'
  have hc1 : min (p0 / 144) (p1 / 576) * R ^ 2 ≤ p0 / 144 * R ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hc2 : min (p0 / 144) (p1 / 576) * R ^ 2 ≤ p1 / 576 * R ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rcases le_or_gt (m - L) (R / 6) with h | h
  · have h2 := cheb (R / 12) (by positivity) p0 hp0.le _ h0 fun a ha => by
      change R / 4 < |T a - L| at ha
      have h3 := abs_sub_le (T a) m L
      rw [abs_of_nonneg (show 0 ≤ m - L by linarith)] at h3
      linarith
    have e : p0 * (R / 12) ^ 2 = p0 / 144 * R ^ 2 := by ring
    linarith
  · have h2 := cheb (R / 24) (by positivity) p1 hp1.le _ h1.le fun a ha => by
      change cst E μ (ω a) 0 ((L : ℝ) : ℂ) ≤ L + R / 8 at ha
      have e : T a = cst E μ (ω a) 0 ((L : ℝ) : ℂ) := rfl
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      rw [e]; linarith
    have e : p1 * (R / 24) ^ 2 = p1 / 576 * R ^ 2 := by ring
    linarith

end Ch2
end ProximityRoutesKPZ
