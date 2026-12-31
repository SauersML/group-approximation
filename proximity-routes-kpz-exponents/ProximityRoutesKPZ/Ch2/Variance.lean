/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Coarse

/-!
# Chapter 2, §3: Lemma 3.2

At every large scale the cost over the distance `L` is below `L + A / 8` with a probability bounded
below. Together with the absence of concentration at records, this bounds the variance below.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- A function with a small exponential moment has a small mean. -/
lemma exp_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {C : ℝ} (hC : 0 ≤ C)
    (hXm : Measurable X) (h : ∫⁻ a, ENNReal.ofReal (exp (X a)) ∂P ≤ ENNReal.ofReal C) :
    exp (∫ a, X a ∂P) ≤ C := by
  have hi : Integrable (fun a => exp (X a)) P :=
    (lintegral_ofReal_ne_top_iff_integrable (measurable_exp.comp hXm).aestronglyMeasurable
      (ae_of_all _ fun _ => (exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  have hI : ∫ a, exp (X a) ∂P ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hC).1 h
  refine le_trans ?_ hI
  set m : ℝ := ∫ a, X a ∂P with hm
  have key : ∀ a, exp m * (1 + (X a - m)) ≤ exp (X a) := by
    intro a
    have h1 := add_one_le_exp (X a - m)
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos m).le
    rw [← exp_add, add_sub_cancel] at h2
    rwa [add_comm]
  have i1 : Integrable (fun a => X a - m) P := hX.sub (integrable_const _)
  have i2 : Integrable (fun a => 1 + (X a - m)) P := (integrable_const _).add i1
  have h3 := integral_mono (i2.const_mul (exp m)) hi key
  rw [integral_const_mul, integral_add (integrable_const _) i1,
    integral_sub hX (integrable_const _)] at h3
  simpa [← hm] using h3

/-- The distance between the two ends of a piece. -/
lemma piece_dist {μ s A W d α1 β1 α2 β2 : ℝ} (hμ : 1 ≤ μ) (hs : 0 < s) (hA : 0 < A)
    (hW : 0 < W) (hW2 : W ^ 2 = s * A) (hd : |d| * W ≤ 4 * μ * s) (hdi : |d| ≤ 2 ∨ 3 ≤ |d|)
    (hα1 : |α1| ≤ A / 2) (hα2 : |α2| ≤ A / 2) (hβ1 : |β1| ≤ W / 2 + A) (hβ2 : |β2| ≤ W / 2 + A)
    (hAW : 2 * A ≤ W) (hWs : W ≤ s / 2) :
    s + 1 / (180 * μ) * d ^ 2 * A - 2 * A ≤ ‖(⟨s + α2 - α1, d * W + β2 - β1⟩ : ℂ)‖ := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  set c3 : ℝ := 1 / (180 * μ) with hc3
  have hc30 : 0 < c3 := by positivity
  have hc34 : c3 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set Δ : ℝ := d * W + β2 - β1 with hΔ
  set w0 : ℂ := ⟨s, Δ⟩ with hw0
  have h6 : ‖w0‖ - A ≤ ‖(⟨s + α2 - α1, Δ⟩ : ℂ)‖ := by
    have e : (⟨s + α2 - α1, Δ⟩ : ℂ) = w0 - (((α1 - α2 : ℝ)) : ℂ) := by
      apply Complex.ext
      · simp [hw0]; ring
      · simp [hw0]
    have h1 := norm_sub_norm_le w0 (((α1 - α2 : ℝ)) : ℂ)
    rw [← e, Complex.norm_real, norm_eq_abs] at h1
    have h2 : |α1 - α2| ≤ A := (abs_sub _ _).trans (by linarith)
    linarith
  have h7 : s ≤ ‖w0‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w0)
  refine le_trans ?_ h6
  rcases hdi with hd3 | hd3
  · have h8 : d ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hd3 2
      rw [sq_abs] at this
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ c3 * A by positivity)
    have h10 := mul_le_mul_of_nonneg_right hc34 hA.le
    linarith
  have hΔd : |Δ - d * W| ≤ 2 * W := by
    have e2 : Δ - d * W = β2 - β1 := by rw [hΔ]; ring
    rw [e2]
    exact (abs_sub _ _).trans (by linarith)
  have hΔlo : |d| * W / 3 ≤ |Δ| := by
    have h10 : |d * W| - |Δ| ≤ |Δ - d * W| := by
      rw [abs_sub_comm Δ]
      exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos hW] at h10
    have h11 := mul_le_mul_of_nonneg_right hd3 hW.le
    linarith
  have hΔhi : |Δ| ≤ |d| * W + 2 * W := by
    have h10 := abs_sub_abs_le_abs_sub Δ (d * W)
    rw [abs_mul, abs_of_pos hW] at h10
    linarith
  have hR2 : ‖w0‖ ^ 2 = s ^ 2 + Δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hw0]; ring
  have hRhi : ‖w0‖ ≤ 6 * μ * s := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |s| + |Δ| ≤ 6 * μ * s
    rw [abs_of_pos hs]
    have h12 := mul_le_mul_of_nonneg_right hμ hs.le
    linarith
  have hgain : d ^ 2 * A / (90 * μ) ≤ ‖w0‖ - s := by
    rw [div_le_iff₀ (by positivity)]
    have h13 := pow_le_pow_left₀ (by positivity) hΔlo 2
    rw [sq_abs, div_pow, mul_pow, sq_abs, hW2] at h13
    have h14 : Δ ^ 2 = (‖w0‖ - s) * (‖w0‖ + s) := by
      have : (‖w0‖ - s) * (‖w0‖ + s) = ‖w0‖ ^ 2 - s ^ 2 := by ring
      rw [this, hR2]; ring
    have h15 : ‖w0‖ + s ≤ 10 * μ * s := by
      have h12 := mul_le_mul_of_nonneg_right hμ hs.le
      linarith
    have h16 := mul_le_mul_of_nonneg_left h15 (show 0 ≤ ‖w0‖ - s by linarith)
    have h17 : d ^ 2 * A * s ≤ (‖w0‖ - s) * (90 * μ) * s := by
      have e3 : d ^ 2 * (s * A) / 3 ^ 2 = d ^ 2 * A * s / 9 := by ring
      have e4 : (‖w0‖ - s) * (10 * μ * s) = (‖w0‖ - s) * (90 * μ) * s / 9 := by ring
      linarith
    exact le_of_mul_le_mul_right h17 hs
  have h18 : c3 * d ^ 2 * A ≤ d ^ 2 * A / (90 * μ) := by
    have e5 : c3 * d ^ 2 * A = d ^ 2 * A / (180 * μ) := by rw [hc3]; ring
    rw [e5]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

set_option maxHeartbeats 6400000 in
/-- **Lemma 3.2**: the cost is often at most `L + A / 8`. -/
theorem exists_often_below (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) :
    ∃ μ : ℝ, 1 < μ ∧ (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun s => (∫ a, tau E μ ω s a ∂P) / s) atTop (𝓝 1) ∧
        ∀ s : ℝ, 1 ≤ s → s ≤ ∫ a, tau E μ ω s a ∂P) ∧
    ∃ p η L0 : ℝ, 0 < p ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → ENNReal.ofReal p < P {a | cst E μ (ω a) 0 (L : ℂ) ≤ L + A / 8} := by
  obtain ⟨μ, hμ1, hmu⟩ := exists_mu_dev.{u} E hE
  refine ⟨μ, hμ1, fun Ω _ P _ ω hω => ⟨(hmu Ω P ω hω).1,
    fun s hs => ((hmu Ω P ω hω).2 s hs).1⟩, ?_⟩
  have hμ : 1 ≤ μ := hμ1.le
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  obtain ⟨Cdev, hCdev, hdev⟩ := exists_expBound_dev.{u}
  obtain ⟨Ch, hCh, hhole⟩ := exists_hole.{u}
  obtain ⟨Ke, Be, ce, hKe, hBe, hce, hroad⟩ := exists_roadErr.{u}
  obtain ⟨Ce, hCe, hnorm⟩ := exists_expBound_of_tail.{u} (K := Ke) (B := Be * exp ce) (c := ce)
    hKe (by positivity) hce
  set F : ℝ := 6 * (1 + 1 / α) / log 2 + 6 with hF
  have hl2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hF0 : 0 < F := by positivity
  set Cs : ℝ := F * (Ce * (1 + 1)) with hCs
  have hCs0 : 0 < Cs := by positivity
  set B0 : ℝ := 16 * μ ^ 2 + 1 with hB0
  have hμ2 : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
  have hB01 : 1 ≤ B0 := by rw [hB0]; linarith [sq_nonneg μ]
  set c3 : ℝ := 1 / (180 * μ) with hc3
  have hc30 : 0 < c3 := by positivity
  have hc34 : c3 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set R : ℝ := 2 * (μ * B0) + 100 * μ with hR
  have hR0 : 0 < R := by positivity
  set b : ℕ := ⌈2 * (2 * R + 40)⌉₊ + 1 with hb
  have hb0 : 0 < b := Nat.succ_pos _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
  have hb2R : 2 * (2 * R + 40) < b := by
    have := Nat.le_ceil (2 * (2 * R + 40))
    rw [hb]; push_cast; linarith
  set θ : ℝ := min (1 / (2 * b * (6 * Cs + 1))) (1 / (4 * (9 * B0 + 1) * (Ch + 1))) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  set lam : ℝ := 2 * b * θ with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamCs : lam * (6 * Cs + 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show θ ≤ 1 / (2 * b * (6 * Cs + 1)) by rw [hθ]; exact min_le_left _ _)
      (show (0 : ℝ) ≤ 2 * b * (6 * Cs + 1) by positivity)
    rw [mul_one_div_cancel (by positivity)] at h1
    rw [hlam]
    linarith
  have hlam1 : lam ≤ 1 :=
    (le_mul_of_one_le_right hlam0.le (show 1 ≤ 6 * Cs + 1 by linarith)).trans hlamCs
  set κ : ℝ := lam * min c3 (1 / (4 * μ)) with hκ
  have hκ0 : 0 < κ := mul_pos hlam0 (lt_min hc30 (by positivity))
  have hκc3 : κ ≤ lam * c3 := by
    rw [hκ]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hlam0.le
  set N0 : ℝ := 2 * R + 5 with hN0
  -- the weights of the cells
  set g0 : ℤ → ℝ := fun d => exp (-(κ / (2 * b)) * |(d : ℝ)|) with hg0
  have hg0s : Summable g0 := summable_exp_abs (by positivity)
  set S0 : ℝ := ∑' d, g0 d with hS0
  have hS00 : 0 ≤ S0 := tsum_nonneg fun _ => (exp_pos _).le
  set τ2 : ℝ := 1 / (8 * (S0 + 1)) with hτ2
  have hτ20 : 0 < τ2 := by positivity
  set T2 : ℝ := τ2 ^ (2 * b) with hT2
  have hT20 : 0 < T2 := pow_pos hτ20 _
  -- the length of the pieces
  have hexp0 : ∀ c : ℝ, 0 < c → ∀ T : ℝ, 0 < T → ∀ᶠ x : ℝ in atTop, exp (-c * x) ≤ T := by
    intro c hc T hT
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simp only [rpow_zero, one_mul] at h1
    exact h1.eventually_le_const hT
  obtain ⟨k, hk2, hkT⟩ : ∃ k : ℕ, 2 ≤ k ∧ exp (lam * (2 - k / 32)) ≤ T2 / 4 := by
    have h1 := hexp0 (lam / 32) (by positivity) (T2 / 4 * exp (-(2 * lam))) (by positivity)
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
    obtain ⟨k, hk, hk2⟩ := (h2.and (eventually_ge_atTop 2)).exists
    refine ⟨k, hk2, ?_⟩
    have e : exp (lam * (2 - k / 32)) = exp (2 * lam) * exp (-(lam / 32) * k) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (2 * lam) * exp (-(2 * lam)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [e]
    refine (mul_le_mul_of_nonneg_left hk (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, e2, mul_one]
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  -- the moments
  obtain ⟨m0, hm0⟩ := pow_unbounded_of_one_lt (5 * μ) (one_lt_two (α := ℝ))
  obtain ⟨C, ηm, Lm, hC, hηm, hLm, hmom⟩ :=
    exists_moment.{u} E hE α hα hα3 μ hμ k hk1 m0 1 (6 * lam) le_rfl (by positivity)
  set C2 : ℝ := max 1 (exp (6 * lam) * ((C + 4) / 3)) with hC2
  have hC21 : 1 ≤ C2 := le_max_left _ _
  have hC20 : 0 < C2 := one_pos.trans_le hC21
  obtain ⟨D1, hD13, hD1T⟩ : ∃ D1 : ℕ, 3 ≤ D1 ∧ C2 * exp (-κ * D1) ≤ T2 / 4 := by
    have h1 := hexp0 κ hκ0 (T2 / 4 / C2) (by positivity)
    have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
    obtain ⟨D1, hD, hD3⟩ := (h2.and (eventually_ge_atTop 3)).exists
    refine ⟨D1, hD3, ?_⟩
    rw [le_div_iff₀ hC20] at hD
    rwa [mul_comm]
  -- the exceptional event of the near cells
  set τ1 : ℝ := 1 / (8 * (2 * D1 + 1)) with hτ1
  have hτ10 : 0 < τ1 := by positivity
  set T1 : ℝ := τ1 ^ (2 * b) with hT1
  have hT10 : 0 < T1 := pow_pos hτ10 _
  set ε0 : ℝ := (T1 / C2) ^ 2 with hε0
  have hε00 : 0 < ε0 := by positivity
  obtain ⟨p, ηc, Lc, hp, hηc, hLc, hco⟩ :=
    exists_coarse.{u} E hE α hα hα3 μ hμ k D1 hk2 ε0 hε00
  -- the far cells and the empty squares
  obtain ⟨Mf, hMf1, hMfT⟩ : ∃ Mf : ℝ, 1 ≤ Mf ∧ exp (-(lam / (4 * μ) * Mf - κ)) ≤ T2 / 4 := by
    have h1 := hexp0 (lam / (4 * μ)) (by positivity) (T2 / 4 * exp (-κ)) (by positivity)
    obtain ⟨Mf, hM, hM1⟩ := (h1.and (eventually_ge_atTop 1)).exists
    refine ⟨Mf, hM1, ?_⟩
    have e : exp (-(lam / (4 * μ) * Mf - κ)) = exp κ * exp (-(lam / (4 * μ)) * Mf) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp κ * exp (-κ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [e]
    refine (mul_le_mul_of_nonneg_left hM (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, e2, mul_one]
  obtain ⟨sb, hsb⟩ : ∃ sb : ℝ, ∀ s ≥ sb, N0 ^ 2 * 41 ^ 2 * 2 * exp (-s) ≤ T2 / 4 := by
    have h1 := hexp0 1 one_pos (T2 / 4 / (N0 ^ 2 * 41 ^ 2 * 2)) (by positivity)
    obtain ⟨sb, hs⟩ := eventually_atTop.1 h1
    refine ⟨sb, fun s hs' => ?_⟩
    have h2 := hs s hs'
    rw [neg_one_mul, le_div_iff₀ (by positivity)] at h2
    rwa [mul_comm]
  have hbig : ∀ᶠ L : ℝ in atTop, (160 : ℝ) + k ≤ L ^ α :=
    (tendsto_rpow_atTop hα).eventually_ge_atTop _
  obtain ⟨Lb, hLb⟩ := eventually_atTop.1 hbig
  set den : ℝ := 10 ^ 7 * k + Mf ^ 2 + 1 with hden
  have hden0 : 0 < den := by positivity
  set η : ℝ := min (min ηm ηc) (1 / den) with hη
  have hη0 : 0 < η := lt_min (lt_min hηm hηc) (one_div_pos.2 hden0)
  refine ⟨p, η, max (max (max Lm Lc) (max Lb sb)) (max (μ + 6) 1000000), hp, hη0,
    le_trans hLm (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun Ω _ P _ ω hω L A hS hL hA => ?_⟩
  have hLLm : Lm ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hL))
  have hLLc : Lc ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hL))
  have hLLb : Lb ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have hLsb : sb ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have hLμ : μ + 6 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL6 : 1000000 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : (0 : ℝ) < L := by linarith
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hA160k : 160 + (k : ℝ) ≤ A := (hLb L hLLb).trans hS.rpow_le
  have hA160 : 160 ≤ A := by linarith
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hAm : A ≤ ηm * L :=
    hA.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hL0.le)
  have hAc : A ≤ ηc * L :=
    hA.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hL0.le)
  have hAd : den * A ≤ L := by
    have h := hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
    rw [one_div_mul_eq_div, le_div_iff₀ hden0] at h
    linarith
  have t1 : 0 ≤ 10 ^ 7 * (k : ℝ) * A := by positivity
  have t2 : 0 ≤ Mf ^ 2 * A := by positivity
  rw [hden, add_mul, add_mul, one_mul] at hAd
  have c1 : 10 ^ 7 * (k : ℝ) * A ≤ L := by linarith
  have c2 : Mf ^ 2 * A ≤ L := by linarith
  have hkA : 2 * A ≤ (k : ℝ) * A := mul_le_mul_of_nonneg_right hkR hA0.le
  have hAL : A ≤ L := by linarith
  by_contra hlow
  rw [not_lt] at hlow
  set s : ℝ := k * L with hs
  have hsL : L ≤ s := le_mul_of_one_le_left hL0.le (by linarith)
  have hs0 : 0 < s := mul_pos hk0 hL0
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs6 : (1000000 : ℝ) ≤ s := hL6.trans hsL
  set W : ℝ := √(k * L * A) with hW
  have hW2 : W ^ 2 = s * A := by rw [hW, sq_sqrt (by positivity)]
  have hW0 : 0 < W := sqrt_pos.2 (by positivity)
  have hWs : W ≤ s / 1000 := by
    refine (sqrt_le_left (by positivity)).2 ?_
    have h1 : 10 ^ 6 * A ≤ s := by
      have : 0 ≤ (k : ℝ) * A := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hs0.le
    change s * A ≤ (s / 1000) ^ 2
    have e : (s / 1000) ^ 2 = s * s / 10 ^ 6 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    linarith
  have hAW : 4 * A ≤ W := by
    refine (pow_le_pow_iff_left₀ (by positivity) hW0.le two_ne_zero).1 ?_
    rw [hW2]
    have h1 : 16 * A ≤ s := by linarith
    have := mul_le_mul_of_nonneg_right h1 hA0.le
    nlinarith
  have hMW : Mf * A ≤ W := by
    refine (pow_le_pow_iff_left₀ (by positivity) hW0.le two_ne_zero).1 ?_
    rw [hW2, mul_pow]
    have h1 : Mf ^ 2 * A ≤ s := c2.trans hsL
    have := mul_le_mul_of_nonneg_right h1 hA0.le
    nlinarith
  have hsW2 : s ≤ W ^ 2 := by
    rw [hW2]
    exact le_mul_of_one_le_right hs0.le hA1
  have hW2' : 2 ≤ W := by linarith
  clear_value W
  set n : ℕ := ⌈R * s⌉₊ with hn
  have hnlo : R * s ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) ≤ R * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set ρ : ℝ := 2 * n + 4 + 22 * s with hρ
  have hρR : ρ ≤ (2 * R + 40) * s := by
    have e1 : (2 * R + 40) * s = 2 * (R * s) + 40 * s := by ring
    linarith
  have h2n : (2 * n + 1 : ℝ) ≤ N0 * s := by
    have e1 : N0 * s = 2 * (R * s) + 5 * s := by rw [hN0]; ring
    linarith
  clear_value n ρ
  set x : ℂ := 0 with hx
  set e : ℂ := 1 with hee
  have he : ‖e‖ = 1 := norm_one
  clear_value x e
  -- the number of pieces
  set f : ℤ → ℝ := fun d => (if |d| ≤ (D1 : ℤ) then τ1 else 0) + τ2 * g0 d with hf
  have hg00 : ∀ d, 0 ≤ g0 d := fun d => (exp_pos _).le
  have hf0 : ∀ d, 0 ≤ f d := fun d => by
    have := hg00 d
    simp only [hf]
    split <;> positivity
  have hfin : ∀ d : ℤ, d ∉ Finset.Icc (-(D1 : ℤ)) D1 → (if |d| ≤ (D1 : ℤ) then τ1 else 0) = 0 := by
    intro d hd
    rw [if_neg]
    rwa [Finset.mem_Icc, ← abs_le] at hd
  have hs1' : Summable fun d : ℤ => if |d| ≤ (D1 : ℤ) then τ1 else 0 :=
    summable_of_ne_finset_zero hfin
  have hfs : Summable f := hs1'.add (hg0s.mul_left _)
  set Sf : ℝ := ∑' d, f d with hSf
  have hSf0 : 0 ≤ Sf := tsum_nonneg hf0
  have hSf4 : Sf ≤ 1 / 4 := by
    have e1 : Sf = (∑' d : ℤ, if |d| ≤ (D1 : ℤ) then τ1 else 0) + τ2 * S0 := by
      rw [hSf]
      simp only [hf]
      rw [hs1'.tsum_add (hg0s.mul_left _), tsum_mul_left]
    have e2 : (∑' d : ℤ, if |d| ≤ (D1 : ℤ) then τ1 else 0) = (2 * D1 + 1) * τ1 := by
      rw [tsum_eq_sum hfin, Finset.sum_congr rfl fun d hd => if_pos
        (abs_le.2 (Finset.mem_Icc.1 hd)), Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have : ((D1 : ℤ) + 1 - -(D1 : ℤ)).toNat = 2 * D1 + 1 := by omega
      rw [this]
      push_cast
      ring
    have e3 : (2 * (D1 : ℝ) + 1) * τ1 = 1 / 8 := by
      rw [hτ1]; field_simp
    have e4 : τ2 * S0 ≤ 1 / 8 := by
      have e5 : τ2 * S0 = 1 / 8 * (S0 / (S0 + 1)) := by rw [hτ2]; field_simp
      rw [e5]
      refine mul_le_of_le_one_right (by norm_num) ?_
      rw [div_le_one (by positivity)]
      linarith
    rw [e1, e2, e3]
    linarith
  have hfpow : ∀ d : ℤ, (if |d| ≤ (D1 : ℤ) then T1 else 0) + T2 * exp (-κ * |(d : ℝ)|)
      ≤ f d ^ (2 * b) := by
    intro d
    have e1 : g0 d ^ (2 * b) = exp (-κ * |(d : ℝ)|) := by
      simp only [hg0]
      rw [← exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have h1 : (if |d| ≤ (D1 : ℤ) then T1 else 0)
        = (if |d| ≤ (D1 : ℤ) then τ1 else 0) ^ (2 * b) := by
      split
      · exact hT1
      · rw [zero_pow (by omega)]
    rw [h1, ← e1, hT2, ← mul_pow]
    refine pow_add_pow_le ?_ (mul_nonneg hτ20.le (hg00 d)) (by omega)
    split
    · exact hτ10.le
    · exact le_rfl
  have main : ∀ q : ℕ, 1 ≤ q → ∫⁻ a, ENNReal.ofReal (exp (θ * (q * s
      - cst E μ (ω a) x (x + e * ((q * s : ℝ) : ℂ))) / A)) ∂P ≤ ENNReal.ofReal (Sf ^ q * 2) := by
    intro q hq
    set X : ℕ → ℤ → ℤ → Set ℂ → ℝ := fun i j j' V => Xp E V x e s W μ B0 q n i j j' with hX
    set Fn : ℕ → ℤ → ℤ → Set ℂ → ℝ≥0∞ := fun i j j' V =>
      ENNReal.ofReal (exp (θ * X i j j' V / A)) with hFn
    clear_value X Fn
    have hM0 : 0 ≤ μ * (B0 * s) := by positivity
    have hXm : ∀ i j j', Measurable fun Ξ : Law.Config => X i j j' Ξ.1 := by
      intro i j j'
      have h1 := measurable_Dc (E := E) Law.randomPoints hE
        (fun Ξ : Law.Config => Ends E Ξ.1 x e s W q i j)
        (fun Ξ : Law.Config => Ends E Ξ.1 x e s W q (i + 1) j')
        (fun g hg u hu => by
          simp only [Ends]
          exact measurableSet_srcSet Law.randomPoints hE _ _ _ hg hu)
        (fun g hg u hu => by
          simp only [Ends]
          exact measurableSet_srcSet Law.randomPoints hE _ _ _ hg hu) hM0
      simp only [hX, Xp]
      exact Measurable.ite (measurableSet_allOcc Law.randomPoints _ n hs0)
        (((h1.max measurable_const).div_const μ).const_sub _) measurable_const
    have hFm : ∀ i j j', Measurable fun Ξ : Law.Config => Fn i j j' Ξ.1 := fun i j j' =>
      by
        simp only [hFn]
        exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
          (((hXm i j j').const_mul _).div_const _))
    -- locality
    have hloc : ∀ i j j', ∀ V : Set ℂ, X i j j' (V ∩ closedBall (cen x e s W i j) ρ)
        = X i j j' V := by
      intro i j j' V
      set c : ℂ := cen x e s W i j with hc
      set V' : Set ℂ := V ∩ closedBall c ρ with hV'
      have ag : V ∩ closedBall c ρ = V' ∩ closedBall c ρ := by rw [hV', inter_assoc, inter_self]
      have occ : AllOcc V c n s ↔ AllOcc V' c n s :=
        ⟨allOcc_of_agree hs0 hρ.ge ag, allOcc_of_agree hs0 hρ.ge ag.symm⟩
      simp only [hX, Xp, ← hc]
      by_cases ho : AllOcc V c n s
      swap
      · rw [if_neg ho, if_neg fun h => ho (occ.2 h)]
      rw [if_pos ho, if_pos (occ.1 ho)]
      rcases le_or_gt (μ * (B0 * s)) (far W s j j') with hfar | hfar
      · rw [max_eq_right ((Dc_le hM0).trans hfar), max_eq_right ((Dc_le hM0).trans hfar)]
      set D : ℝ := (μ * B0 + 5) * s with hD
      have hD0 : 0 ≤ D := by positivity
      have hDd : dist (cen x e s W (i + 1) j') c ≤ D := by
        rw [hc]
        unfold cen
        rw [norm_unit_mul he]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have e1 : ((⟨((i + 1 : ℕ) : ℝ) * s, (j' : ℝ) * W⟩ : ℂ) - ⟨(i : ℝ) * s, (j : ℝ) * W⟩).re = s := by
          simp only [Complex.sub_re]
          push_cast
          ring
        have e2 : ((⟨((i + 1 : ℕ) : ℝ) * s, (j' : ℝ) * W⟩ : ℂ) - ⟨(i : ℝ) * s, (j : ℝ) * W⟩).im
            = ((j' - j : ℤ) : ℝ) * W := by
          simp only [Complex.sub_im]
          push_cast
          ring
        rw [e1, e2, abs_of_pos hs0, abs_mul, abs_of_pos hW0]
        unfold far at hfar
        rw [sub_mul, one_mul] at hfar
        have e3 : D = μ * (B0 * s) + 5 * s := by rw [hD]; ring
        linarith
      have hnD : D + W + 10 * s + μ * (B0 * s) + 10 ≤ n := by
        refine le_trans ?_ hnlo
        have e3 : D = μ * (B0 * s) + 5 * s := by rw [hD]; ring
        have e4 : R * s = 2 * (μ * (B0 * s)) + 100 * (μ * s) := by rw [hR]; ring
        have h1 := mul_le_mul_of_nonneg_right hμ hs0.le
        linarith
      have h1 := Dc_le_of_agree (k := q) hE he (D := D) (M := μ * (B0 * s))
        (by linarith : (10 : ℝ) ≤ s) hW0.le hD0 hM0 hρ.ge hnD ag ho hDd
      have h2 := Dc_le_of_agree (k := q) hE he (D := D) (M := μ * (B0 * s))
        (by linarith : (10 : ℝ) ≤ s) hW0.le hD0 hM0 hρ.ge hnD ag.symm (occ.1 ho) hDd
      rw [le_antisymm h1 h2]
    -- the errors of the roads
    choose er herm her0 herc hert using fun q : ℤ × ℤ => hroad Ω P ω hω E hE q
    have her : ∀ q, ExpBound P (er q) (Ce * (1 + 1)) := by
      intro q
      refine hnorm Ω P (er q) 1 (herm q) (her0 q) zero_le_one fun t ht => ?_
      refine (measure_mono (show {a | Ke * (1 + t) < er q a} ⊆ {a | Ke * ((⌊t⌋₊ : ℝ) + 1) < er q a}
        from fun a ha => ?_)).trans ((hert q _).trans (ENNReal.ofReal_le_ofReal ?_))
      · change Ke * (1 + t) < er q a at ha
        change Ke * ((⌊t⌋₊ : ℝ) + 1) < er q a
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hKe.le) ha
        have := Nat.floor_le (show (0 : ℝ) ≤ t by linarith)
        linarith
      · have h1 := (Nat.lt_floor_add_one t).le
        have h2 := mul_le_mul_of_nonneg_left h1 hce.le
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hBe.le
        linarith
    set N : ℕ := ⌈W⌉₊ + 3 with hN
    have hsqr : (sqr N).Nonempty := by
      have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      refine ⟨0, mem_sqr ?_ ?_ ?_ ?_⟩ <;> simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
        <;> linarith
    set Em : ℕ → ℤ → Ω → ℝ := fun i j a =>
      (sqr N).sup' hsqr fun t => |er (cellAt (cen x e s W i j) t) a| with hEm
    have hEm0 : ∀ i j a, 0 ≤ Em i j a := fun i j a => by
      obtain ⟨t, ht⟩ := hsqr
      exact (abs_nonneg _).trans (Finset.le_sup' (fun t => |er (cellAt (cen x e s W i j) t) a|) ht)
    have hEmb : ∀ i j, ExpBound P (Em i j) (Cs * A) := by
      intro i j
      have h1 := ExpBound.sup hsqr (Z := fun t => er (cellAt (cen x e s W i j) t))
        (a := Ce * (1 + 1)) fun t _ => her _
      refine h1.mono ?_
      have hNW : (N : ℝ) ≤ W + 4 := by
        have := (Nat.ceil_lt_add_one hW0.le).le
        rw [hN]; push_cast; linarith
      have hcard : ((sqr N).card : ℝ) ≤ s ^ 2 := by
        rw [card_sqr]
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hlog : ((Nat.log 2 (sqr N).card : ℕ) : ℝ) * log 2 ≤ 2 * log s := by
        have h0 : (sqr N).card ≠ 0 := (Finset.card_pos.2 hsqr).ne'
        have h2 : ((2 : ℝ) ^ Nat.log 2 (sqr N).card) ≤ s ^ 2 :=
          le_trans (by exact_mod_cast Nat.pow_log_le_self 2 h0) hcard
        have h3 := log_le_log (by positivity) h2
        rw [log_pow, log_pow] at h3
        exact_mod_cast h3
      have h4 : log s ≤ (1 + 1 / α) * A := by
        have h5 : log L ≤ A / α :=
          (log_le_rpow_div hL0.le hα).trans (div_le_div_of_nonneg_right hS.rpow_le hα.le)
        have h6 : log k ≤ A := (log_le_self hk0.le).trans (by linarith)
        rw [hs, log_mul hk0.ne' hL0.ne']
        have e1 : (1 + 1 / α) * A = A + A / α := by ring
        linarith
      have h5 : ((Nat.log 2 (sqr N).card + 2 : ℕ) : ℝ) ≤ F * A := by
        have h6 : ((Nat.log 2 (sqr N).card : ℕ) : ℝ) ≤ 2 * ((1 + 1 / α) * A) / log 2 := by
          rw [le_div_iff₀ hl2]
          linarith
        have e1 : F * A = 3 * (2 * ((1 + 1 / α) * A) / log 2) + 6 * A := by
          rw [hF]; ring
        have h7 : 0 ≤ 2 * ((1 + 1 / α) * A) / log 2 := by positivity
        push_cast
        linarith
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by rw [hCs]; ring)
    have huniq : ∀ᵐ a ∂P, (∀ q : ℤ × ℤ, (nearest (ω a) (xc q)).Subsingleton) ∧
        ∀ p : ℕ × ℤ, (nearest (ω a) (cen x e s W p.1 p.2)).Subsingleton :=
      (ae_all_iff.2 fun q => Rate.ae_nearest_unique hω _).and
        (ae_all_iff.2 fun p => Rate.ae_nearest_unique hω _)
    -- one factor
    have factor : ∀ (i : ℕ) (j j' : ℤ), ∫⁻ a, Fn i j j' (ω a) ^ (2 * b : ℝ) ∂P
        ≤ ENNReal.ofReal (f (j' - j) ^ (2 * b)) := by
      intro i j j'
      set d : ℤ := j' - j with hd
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hfpow d))
      have hpow : ∀ a, Fn i j j' (ω a) ^ (2 * b : ℝ)
          = ENNReal.ofReal (exp (lam * X i j j' (ω a) / A)) := by
        intro a
        simp only [hFn]
        rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
        congr 2
        rw [hlam]; ring
      simp only [hpow]
      have hdabs : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
        rcases eq_or_ne d 0 with h | h
        · simp [h]
        have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs h
        rw [← sq_abs, pow_two]
        exact le_mul_of_one_le_left (abs_nonneg _) h1
      have hκ3 : κ * |(d : ℝ)| ≤ lam * c3 * (d : ℝ) ^ 2 :=
        mul_le_mul hκc3 hdabs (abs_nonneg _) (by positivity)
      have hfarX : ∀ a, X i j j' (ω a) ≤ s - far W s j j' / μ := fun a => by
        simp only [hX]
        exact Xp_le_far hμ0
      have efar : far W s j j' = |(d : ℝ)| * W - W - s := by
        unfold far
        rw [← hd]; ring
      have hif : 0 ≤ (if |d| ≤ (D1 : ℤ) then T1 else 0) := by
        split
        · exact hT10.le
        · exact le_rfl
      have hexp : 0 < exp (-κ * |(d : ℝ)|) := exp_pos _
      rcases le_or_gt (4 * μ * s) (|(d : ℝ)| * W) with hbig | hsmall
      · -- far cells
        have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
          have h1 : d ≠ 0 := by
            intro h
            rw [h, Int.cast_zero, abs_zero, zero_mul] at hbig
            have : 0 < 4 * μ * s := by positivity
            linarith
          exact_mod_cast Int.one_le_abs h1
        have key : ∀ a, exp (lam * X i j j' (ω a) / A) ≤ T2 * exp (-κ * |(d : ℝ)|) := by
          intro a
          have h1 : X i j j' (ω a) ≤ -(|(d : ℝ)| * W / (4 * μ)) := by
            refine (hfarX a).trans ?_
            have h2 : |(d : ℝ)| * W / 4 + μ * s ≤ far W s j j' := by
              have h3 := mul_le_mul_of_nonneg_right hμ hs0.le
              rw [efar]
              linarith
            have h4 := div_le_div_of_nonneg_right h2 hμ0.le
            rw [add_div, mul_div_cancel_left₀ _ hμ0.ne', div_div] at h4
            linarith
          have h2 : lam * X i j j' (ω a) / A ≤ -(lam / (4 * μ) * Mf) * |(d : ℝ)| := by
            rw [div_le_iff₀ hA0]
            refine (mul_le_mul_of_nonneg_left h1 hlam0.le).trans ?_
            have h3 := mul_le_mul_of_nonneg_left hMW
              (show 0 ≤ lam / (4 * μ) * |(d : ℝ)| by positivity)
            have e1 : lam * -(|(d : ℝ)| * W / (4 * μ)) = -(lam / (4 * μ) * |(d : ℝ)| * W) := by
              ring
            have e2 : -(lam / (4 * μ) * Mf) * |(d : ℝ)| * A
                = -(lam / (4 * μ) * |(d : ℝ)| * (Mf * A)) := by ring
            rw [e1, e2]
            exact neg_le_neg h3
          refine (exp_le_exp.2 h2).trans ?_
          have h4 : exp (-(lam / (4 * μ) * Mf) * |(d : ℝ)|)
              ≤ exp (-(lam / (4 * μ) * Mf - κ)) * exp (-κ * |(d : ℝ)|) := by
            rw [← exp_add]
            refine exp_le_exp.2 ?_
            have h5 : κ ≤ lam / (4 * μ) * Mf := by
              have h6 : κ ≤ lam / (4 * μ) := by
                rw [hκ, div_eq_mul_one_div lam]
                exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam0.le
              exact h6.trans (le_mul_of_one_le_right (by positivity) hMf1)
            have := mul_le_mul_of_nonneg_left hd1 (sub_nonneg.2 h5)
            nlinarith
          refine h4.trans (mul_le_mul_of_nonneg_right ?_ hexp.le)
          linarith
        refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (key a)).trans ?_
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hif)
      -- near cells
      have hdW : |(d : ℝ)| * W ≤ 4 * μ * s := hsmall.le
      have hd2 : (d : ℝ) ^ 2 ≤ 16 * μ ^ 2 * s := by
        have h1 := pow_le_pow_left₀ (by positivity) hdW 2
        rw [mul_pow, sq_abs] at h1
        have h2 := mul_le_mul_of_nonneg_left hsW2 (sq_nonneg (d : ℝ))
        have h3 : (d : ℝ) ^ 2 * s ≤ 16 * μ ^ 2 * s * s := by
          have e1 : (4 * μ * s) ^ 2 = 16 * μ ^ 2 * s * s := by ring
          linarith
        exact le_of_mul_le_mul_right h3 hs0
      have hd2A : (d : ℝ) ^ 2 * A ≤ 16 * μ ^ 2 * s := by
        have h1 := pow_le_pow_left₀ (by positivity) hdW 2
        rw [mul_pow, sq_abs, hW2] at h1
        have h3 : (d : ℝ) ^ 2 * A * s ≤ 16 * μ ^ 2 * s * s := by
          have e1 : (4 * μ * s) ^ 2 = 16 * μ ^ 2 * s * s := by ring
          have e2 : (d : ℝ) ^ 2 * (s * A) = (d : ℝ) ^ 2 * A * s := by ring
          linarith
        exact le_of_mul_le_mul_right h3 hs0
      set c : ℂ := cen x e s W i j with hc
      set c' : ℂ := cen x e s W (i + 1) j' with hc'
      have ec' : c' = c + e * ⟨s, d * W⟩ := by
        have e1 : (⟨((i + 1 : ℕ) : ℝ) * s, (j' : ℝ) * W⟩ : ℂ)
            = ⟨(i : ℝ) * s, (j : ℝ) * W⟩ + ⟨s, (d : ℝ) * W⟩ := by
          apply Complex.ext
          · simp; ring
          · simp [hd]; ring
        rw [hc', hc]
        unfold cen
        rw [e1, mul_add, ← add_assoc]
      have hcc : dist c c' = ‖(⟨s, d * W⟩ : ℂ)‖ := by
        rw [ec', dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, he, one_mul]
      have hcc1 : (k : ℝ) * L ≤ dist c c' := by
        rw [hcc, ← hs]
        exact (le_abs_self _).trans (Complex.abs_re_le_norm (⟨s, d * W⟩ : ℂ))
      have hcc2 : dist c c' ≤ 2 ^ m0 * (k * L) := by
        rw [hcc, ← hs]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        change |s| + |(d : ℝ) * W| ≤ 2 ^ m0 * s
        rw [abs_of_pos hs0, abs_mul, abs_of_pos hW0]
        have h1 := mul_le_mul_of_nonneg_right hm0.le hs0.le
        have h2 := mul_le_mul_of_nonneg_right hμ hs0.le
        linarith
      obtain ⟨Z, hZm, hZ0, hZI, hZ⟩ := hmom Ω P ω hω L A hS hLLm hAm c c' hcc1 hcc2
      -- the distance of the ends and the cost of a route
      have dlow : ∀ α1 β1 α2 β2 : ℝ, |α1| ≤ A / 2 → |α2| ≤ A / 2 → |β1| ≤ W / 2 + A →
          |β2| ≤ W / 2 + A → s + c3 * (d : ℝ) ^ 2 * A - 2 * A
            ≤ dist (c + e * ⟨α1, β1⟩) (c + e * ⟨s + α2, d * W + β2⟩) := by
        intro α1 β1 α2 β2 h1 h2 h3 h4
        have e1 : (c + e * ⟨s + α2, d * W + β2⟩) - (c + e * ⟨α1, β1⟩)
            = e * ⟨s + α2 - α1, d * W + β2 - β1⟩ := by
          have e2 : (⟨s + α2 - α1, d * W + β2 - β1⟩ : ℂ)
              = ⟨s + α2, d * W + β2⟩ - ⟨α1, β1⟩ := by
            apply Complex.ext <;> simp
          rw [e2]; ring
        rw [dist_comm, dist_eq_norm, e1, norm_mul, he, one_mul]
        refine piece_dist hμ hs0 hA0 hW0 hW2 hdW ?_ h1 h2 h3 h4 (by linarith) (by linarith)
        rcases le_or_gt |(d : ℝ)| 2 with h | h
        · exact Or.inl h
        · have : (2 : ℤ) < |d| := by exact_mod_cast h
          exact Or.inr (by exact_mod_cast (show (3 : ℤ) ≤ |d| by omega))
      have hXle : ∀ (a : Ω) (LB : ℝ), AllOcc (ω a) c n s →
          (∀ l, Connects E (ω a) (Ends E (ω a) x e s W q i j) (Ends E (ω a) x e s W q (i + 1) j') l →
            LB ≤ pathLength l / μ) → X i j j' (ω a) ≤ s - min (B0 * s) LB := by
        intro a LB hocc hlow'
        have hDc : μ * min (B0 * s) LB
            ≤ Dc E (ω a) (Ends E (ω a) x e s W q i j) (Ends E (ω a) x e s W q (i + 1) j')
              (μ * (B0 * s)) := by
          refine le_csInf ⟨_, mem_insert _ _⟩ ?_
          rintro y (rfl | ⟨l, hl, rfl⟩)
          · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hμ0.le
          have h1 := hlow' l hl
          rw [le_div_iff₀ hμ0, mul_comm] at h1
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ0.le).trans h1
        simp only [hX, Xp, ← hc]
        rw [if_pos hocc]
        refine sub_le_sub_left ?_ _
        rw [le_div_iff₀ hμ0, mul_comm]
        exact hDc.trans (le_max_left _ _)
      have route : ∀ (a : Ω) (m : ℕ), W + 10 ≤ m →
          AllOcc (ω a) c m (A / 16) → AllOcc (ω a) c' m (A / 16) → ∀ l,
          Connects E (ω a) (Ends E (ω a) x e s W q i j) (Ends E (ω a) x e s W q (i + 1) j') l →
            ∃ α1 β1 α2 β2 : ℝ, |α1| ≤ A / 2 ∧ |α2| ≤ A / 2 ∧ |β1| ≤ W / 2 + A ∧
              |β2| ≤ W / 2 + A ∧ c + e * ⟨α1, β1⟩ ∈ ω a ∧
              c + e * ⟨s + α2, d * W + β2⟩ ∈ ω a ∧
              cst E μ (ω a) (c + e * ⟨α1, β1⟩) (c + e * ⟨s + α2, d * W + β2⟩)
                ≤ pathLength l / μ := by
        intro a m hm o1 o2 l hl
        have hσ : 10 ≤ A / 16 := by linarith
        obtain ⟨u, hu, hhead⟩ := hl.head
        obtain ⟨v, hv, hlast⟩ := hl.last
        obtain ⟨huV, α1, β1, a1, b1, eu⟩ := ends_box hE he hσ hW0.le o1 hm hu
        obtain ⟨hvV, α2, β2, a2, b2, ev⟩ := ends_box hE he hσ hW0.le o2 hm hv
        have ev' : v = c + e * ⟨s + α2, d * W + β2⟩ := by
          have e2 : (⟨s + α2, d * W + β2⟩ : ℂ) = ⟨s, d * W⟩ + ⟨α2, β2⟩ := by
            apply Complex.ext <;> simp
          rw [ev, ← hc', ec', e2, mul_add, add_assoc]
        rw [← hc] at eu
        have h7 : 7 * (A / 16) + 1 ≤ A / 2 := by linarith
        refine ⟨α1, β1, α2, β2, a1.trans h7, a2.trans h7, by linarith, by linarith, eu ▸ huV,
          ev' ▸ hvV, ?_⟩
        rw [← eu, ← ev']
        have hr : Connects E (ω a) {u} {v} l := ⟨hl.mem, hl.chain, ⟨u, rfl, hhead⟩, ⟨v, rfl, hlast⟩⟩
        unfold cst Rate.T
        rw [nearest_self huV, nearest_self hvV]
        exact div_le_div_of_nonneg_right (routeDist_le hr) hμ0.le
      -- the points to which the ends of a piece are tied
      have anchor : ∀ᵐ a ∂P, ∀ (i : ℕ) (j : ℤ), ∀ u ∈ Ends E (ω a) x e s W q i j,
          ∃ (z : ℂ) (h : ℝ) (p : List ℂ), Connects E (ω a) {u} (nearest (ω a) z) p ∧
            pathLength p ≤ Em i j a ∧ |h - j * W| ≤ W / 2 ∧
            dist z (x + e * ⟨i * s, h⟩) ≤ 1 ∧ dist z (cen x e s W i j) ≤ W ∧
            (nearest (ω a) z).Subsingleton := by
        filter_upwards [huniq, ae_all_iff.2 herc] with a hu hr i j u hmem
        obtain ⟨huV, ⟨q, hq, v, hv, huv, hN'⟩ | ⟨hfl, hnear⟩⟩ := hmem
        · obtain ⟨z, hz, hzq⟩ := near_point hN'
          obtain ⟨p, hp, hpl⟩ := hr q u huV v z huv hz hzq
          have hqc := dist_Gset he hq
          obtain ⟨h, hh, hdh⟩ := hq
          have hqN : dist (xc q) (cen x e s W i j) + 2 ≤ N := by
            have h1 := Nat.le_ceil W
            rw [hN]; push_cast
            linarith
          obtain ⟨t, ht, htq⟩ := cell_mem hqN
          refine ⟨xc q, h, p, hp, hpl.trans ?_, hh, hdh, by linarith, hu.1 q⟩
          refine (le_abs_self _).trans ?_
          have := Finset.le_sup' (fun t => |er (cellAt (cen x e s W i j) t) a|) ht
          rwa [htq] at this
        · have hj : j = 0 := hfl.2
          subst hj
          refine ⟨cen x e s W i 0, 0, [u], ?_, ?_, ?_, ?_, ?_, hu.2 (i, 0)⟩
          · exact ⟨fun w hw => by rw [List.mem_singleton.1 hw]; exact huV, List.isChain_singleton u,
              ⟨u, rfl, rfl⟩, ⟨u, hnear, rfl⟩⟩
          · simp only [pathLength]
            exact hEm0 _ _ _
          · simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
            positivity
          · have e1 : cen x e s W i 0 = x + e * ⟨i * s, 0⟩ := by
              unfold cen
              congr 2
              apply Complex.ext <;> simp
            rw [e1, dist_self]
            exact zero_le_one
          · rw [dist_self]; exact hW0.le
      set Z' : Ω → ℝ := fun a => Z a + Em i j a + Em (i + 1) j' a with hZ'
      have hZ'0 : ∀ a, 0 ≤ Z' a := fun a => add_nonneg (add_nonneg (hZ0 a) (hEm0 _ _ _)) (hEm0 _ _ _)
      -- below the cost of a piece
      have low : ∀ᵐ a ∂P, ∀ l : List ℂ, Connects E (ω a) (Ends E (ω a) x e s W q i j)
          (Ends E (ω a) x e s W q (i + 1) j') l →
            s + c3 * (d : ℝ) ^ 2 * A - 3 * A - Z' a ≤ pathLength l / μ := by
        filter_upwards [anchor, hZ] with a han hz l hl
        obtain ⟨u, hu, hhead⟩ := hl.head
        obtain ⟨u', hu', hlast⟩ := hl.last
        obtain ⟨z, h, p, hp, hpl, hh, hzl, hzc, hzu⟩ := han i j u hu
        obtain ⟨z', h', p', hp', hpl', hh', hzl', hzc', hzu'⟩ := han (i + 1) j' u' hu'
        have hl' : Connects E (ω a) {u} {u'} l :=
          ⟨hl.mem, hl.chain, ⟨u, rfl, hhead⟩, ⟨u', rfl, hlast⟩⟩
        obtain ⟨m1, hm1, len1⟩ := connects_trans (connects_symm hE hp) hl'
        obtain ⟨m2, hm2, len2⟩ := connects_trans hm1 hp'
        have hT : Rate.T E (ω a) z z' ≤ pathLength p + pathLength l + pathLength p' := by
          have := routeDist_le hm2
          rw [len2, len1, Rate.pathLength_reverse] at this
          exact this
        have hT' : cst E μ (ω a) z z' ≤ pathLength l / μ + Em i j a + Em (i + 1) j' a := by
          have h1 : Rate.T E (ω a) z z' ≤ pathLength l + (Em i j a + Em (i + 1) j' a) := by
            linarith
          have h2 := div_le_div_of_nonneg_right h1 hμ0.le
          rw [add_div] at h2
          have h3 := div_le_self (add_nonneg (hEm0 i j a) (hEm0 (i + 1) j' a)) hμ
          unfold cst
          linarith
        have hWW : W ≤ 1 * √(k * L * A) := by rw [one_mul, ← hW]
        have h1 := hz z z' (hzc.trans hWW) (hzc'.trans hWW) hzu hzu'
        have h2 : s + c3 * (d : ℝ) ^ 2 * A - 2 * A - 2 ≤ dist z z' := by
          have h3 := dlow 0 (h - j * W) 0 (h' - j' * W) (by rw [abs_zero]; positivity)
            (by rw [abs_zero]; positivity) (by linarith) (by linarith)
          have e1 : c + e * ⟨0, h - j * W⟩ = x + e * ⟨i * s, h⟩ := by
            have e2 : (⟨i * s, h⟩ : ℂ) = ⟨i * s, j * W⟩ + ⟨0, h - j * W⟩ := by
              apply Complex.ext <;> simp
            rw [hc, e2, mul_add, ← add_assoc]
            rfl
          have e3 : c + e * ⟨s + 0, d * W + (h' - j' * W)⟩ = x + e * ⟨((i + 1 : ℕ) : ℝ) * s, h'⟩ := by
            have e4 : (⟨s + 0, d * W + (h' - j' * W)⟩ : ℂ)
                = ⟨s, d * W⟩ + ⟨0, h' - j' * W⟩ := by
              apply Complex.ext <;> simp
            have e5 : (⟨((i + 1 : ℕ) : ℝ) * s, h'⟩ : ℂ)
                = ⟨((i + 1 : ℕ) : ℝ) * s, j' * W⟩ + ⟨0, h' - j' * W⟩ := by
              apply Complex.ext <;> simp
            have e6 : x + e * ⟨((i + 1 : ℕ) : ℝ) * s, j' * W⟩ = c' := rfl
            rw [e4, e5, mul_add, ← add_assoc, ← ec', mul_add, ← add_assoc, e6]
          rw [e1, e3] at h3
          have t4 := dist_triangle4 (x + e * ⟨i * s, h⟩) z z' (x + e * ⟨((i + 1 : ℕ) : ℝ) * s, h'⟩)
          rw [dist_comm _ z] at t4
          linarith
        simp only [hZ']
        linarith
      set bad : Set Ω := {a | ¬ AllOcc (ω a) c n s} with hbad
      have hbm : MeasurableSet bad :=
        (measurableSet_allOcc (ω := ω) ⟨hω.locallyFinite, hω.measurable_count⟩ _ n hs0).compl
      set v2 : ℝ := exp (3 * s) with hv2
      have hocc_bad : ∀ a, ¬ AllOcc (ω a) c n s → exp (lam * X i j j' (ω a) / A) ≤ v2 := by
        intro a _
        rw [hv2]
        refine exp_le_exp.2 ?_
        have h1 : X i j j' (ω a) ≤ 3 * s := by
          refine (hfarX a).trans ?_
          have h2 : -(2 * s) ≤ far W s j j' := by
            rw [efar]
            have : 0 ≤ |(d : ℝ)| * W := by positivity
            linarith
          have h3 := div_le_div_of_nonneg_right h2 hμ0.le
          rw [neg_div] at h3
          have h4 := div_le_self (show 0 ≤ 2 * s by positivity) hμ
          linarith
        rw [div_le_iff₀ hA0]
        refine (mul_le_mul_of_nonneg_left h1 hlam0.le).trans ?_
        have h5 := mul_le_mul_of_nonneg_right hlam1 (show 0 ≤ 3 * s by positivity)
        have h6 := le_mul_of_one_le_right (show 0 ≤ 3 * s by positivity) hA1
        linarith
      have hI2 : ENNReal.ofReal v2 * P bad ≤ ENNReal.ofReal (T2 / 4 * exp (-κ * |(d : ℝ)|)) := by
        refine (mul_le_mul_right (measure_not_allOcc hω c n hs1) _).trans ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (2 * n + 1 : ℝ) ^ 2 ≤ (N0 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
        have h2 : s ^ 2 ≤ 2 * exp s := by
          have := quadratic_le_exp_of_nonneg hs0.le
          linarith
        have hκs : κ * |(d : ℝ)| ≤ μ * s := by
          refine hκ3.trans ?_
          have h3 : lam * c3 ≤ c3 := mul_le_of_le_one_left hc30.le hlam1
          have h4 := mul_le_mul h3 hd2 (sq_nonneg _) hc30.le
          refine h4.trans ?_
          have e1 : c3 * (16 * μ ^ 2 * s) = 16 / 180 * (μ * s) := by
            rw [hc3]; field_simp
          have : 0 ≤ μ * s := by positivity
          linarith
        have h5 : exp s * (v2 * exp (-s ^ 2)) ≤ exp (-s) * exp (-κ * |(d : ℝ)|) := by
          rw [hv2, ← exp_add, ← exp_add, ← exp_add]
          refine exp_le_exp.2 ?_
          have h7 : μ + 6 ≤ s := hLμ.trans hsL
          have := mul_le_mul_of_nonneg_right h7 hs0.le
          nlinarith
        have h6 : s ^ 2 * (v2 * exp (-s ^ 2)) ≤ 2 * (exp (-s) * exp (-κ * |(d : ℝ)|)) := by
          refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h5 two_pos.le
        have h7 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v2 * (41 ^ 2 * exp (-s ^ 2)) by positivity)
        have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ N0 ^ 2 * 41 ^ 2 by positivity)
        have h9 := mul_le_mul_of_nonneg_right (hsb s (hLsb.trans hsL)) hexp.le
        calc v2 * ((2 * n + 1) ^ 2 * (41 ^ 2 * exp (-s ^ 2)))
            = (2 * n + 1) ^ 2 * (v2 * (41 ^ 2 * exp (-s ^ 2))) := by ring
          _ ≤ (N0 * s) ^ 2 * (v2 * (41 ^ 2 * exp (-s ^ 2))) := h7
          _ = N0 ^ 2 * 41 ^ 2 * (s ^ 2 * (v2 * exp (-s ^ 2))) := by ring
          _ ≤ N0 ^ 2 * 41 ^ 2 * (2 * (exp (-s) * exp (-κ * |(d : ℝ)|))) := h8
          _ = N0 ^ 2 * 41 ^ 2 * 2 * exp (-s) * exp (-κ * |(d : ℝ)|) := by ring
          _ ≤ _ := h9
      have hB0s : s - B0 * s = -(16 * μ ^ 2 * s) := by rw [hB0]; ring
      have hc3d : c3 * (d : ℝ) ^ 2 * A ≤ 4 * μ ^ 2 * s := by
        rw [mul_assoc]
        refine (mul_le_mul hc34 hd2A (by positivity) (by norm_num)).trans_eq (by ring)
      have hμs : 0 ≤ μ ^ 2 * s := by positivity
      set Y : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (lam * (3 + Z' a / A))) with hY
      have hZ'm : AEMeasurable Z' P :=
        (hZm.add (hEmb i j).meas.aemeasurable).add (hEmb (i + 1) j').meas.aemeasurable
      have hYm : AEMeasurable Y P :=
        (measurable_exp.comp_aemeasurable (((hZ'm.div_const A).const_add 3).const_mul
          lam)).ennreal_ofReal
      -- the moments
      have hEmI : ∀ i j, ∫⁻ a, ENNReal.ofReal (exp (6 * lam * Em i j a / A)) ∂P
          ≤ ENNReal.ofReal 2 := by
        intro i j
        have h1 := hEmb i j
        have key : ∀ a, exp (6 * lam * Em i j a / A) ≤ exp (|Em i j a| / (Cs * A)) := by
          intro a
          refine exp_le_exp.2 ?_
          rw [abs_of_nonneg (hEm0 i j a), div_le_div_iff₀ hA0 (mul_pos hCs0 hA0)]
          have h2 : 6 * lam * Cs ≤ 1 := by
            have e1 : lam * (6 * Cs + 1) = 6 * lam * Cs + lam := by ring
            linarith
          have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hEm0 i j a) hA0.le)
          linarith
        refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (key a)).trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal h1.integrable (ae_of_all _ fun _ => (exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal h1.le_two
      have hY2 : ∫⁻ a, Y a ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal C2 := by
        set g1 : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (6 * lam * Z a / A)) with hg1
        set g2 : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (6 * lam * Em i j a / A)) with hg2
        set g3 : Ω → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (6 * lam * Em (i + 1) j' a / A)) with hg3
        have m1 : AEMeasurable g1 P :=
          (measurable_exp.comp_aemeasurable ((hZm.const_mul _).div_const A)).ennreal_ofReal
        have m2 : AEMeasurable g2 P := (measurable_exp.comp_aemeasurable
          (((hEmb i j).meas.aemeasurable.const_mul _).div_const A)).ennreal_ofReal
        have key : ∀ a, Y a ^ (2 : ℝ)
            ≤ ENNReal.ofReal (exp (6 * lam) / 3) * (g1 a + g2 a + g3 a) := by
          intro a
          simp only [hY, hg1, hg2, hg3]
          rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul,
            ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
            ← ENNReal.ofReal_add (by positivity) (exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set p1 : ℝ := 6 * lam * Z a / A with hp1
          set p2 : ℝ := 6 * lam * Em i j a / A with hp2
          set p3 : ℝ := 6 * lam * Em (i + 1) j' a / A with hp3
          have e1 : lam * (3 + Z' a / A) * 2 = 6 * lam + (p1 + p2 + p3) / 3 := by
            rw [hp1, hp2, hp3]
            simp only [hZ']
            ring
          have am : exp ((p1 + p2 + p3) / 3) ≤ (exp p1 + exp p2 + exp p3) / 3 := by
            have h1 := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 => (1 / 3 : ℝ))
              (p := ![p1, p2, p3]) (fun _ _ => by norm_num) (by simp) (fun _ _ => mem_univ _)
            simp only [Fin.sum_univ_three, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at h1
            have e2 : (p1 + p2 + p3) / 3 = 1 / 3 * p1 + 1 / 3 * p2 + 1 / 3 * p3 := by ring
            rw [e2]
            linarith
          rw [e1, exp_add]
          refine (mul_le_mul_of_nonneg_left am (exp_pos _).le).trans_eq (by ring)
        refine (lintegral_mono key).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (f := fun a => g1 a + g2 a) (m1.add m2),
          lintegral_add_left' m1]
        refine (mul_le_mul_right (add_le_add (add_le_add hZI (hEmI i j)) (hEmI (i + 1) j')) _).trans ?_
        rw [← ENNReal.ofReal_add hC.le zero_le_two, ← ENNReal.ofReal_add (by positivity) zero_le_two,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) (le_max_right _ _))
      have hY1 : ∫⁻ a, Y a ∂P ≤ ENNReal.ofReal C2 := by
        refine (lintegral_mono fun a => ?_).trans hY2
        refine le_trans (le_of_eq (ENNReal.rpow_one _).symm)
          (ENNReal.rpow_le_rpow_of_exponent_le ?_ one_le_two)
        refine ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg hlam0.le ?_))
        have := div_nonneg (hZ'0 a) hA0.le
        linarith
      -- the bound by the errors
      set w : ℝ := exp (-(lam * c3 * (d : ℝ) ^ 2)) with hw
      have hw0 : 0 < w := exp_pos _
      have byZ : ∀ᵐ a ∂P, AllOcc (ω a) c n s → ENNReal.ofReal (exp (lam * X i j j' (ω a) / A))
          ≤ ENNReal.ofReal w * Y a := by
        filter_upwards [low] with a hlow' hocc
        have hLB := hXle a (s + c3 * (d : ℝ) ^ 2 * A - 3 * A - Z' a) hocc hlow'
        have hX' : X i j j' (ω a) ≤ -(c3 * (d : ℝ) ^ 2 * A) + 3 * A + Z' a := by
          have hz0 := hZ'0 a
          refine hLB.trans ?_
          rcases min_cases (B0 * s) (s + c3 * (d : ℝ) ^ 2 * A - 3 * A - Z' a) with
            ⟨h4, _⟩ | ⟨h4, _⟩
          · rw [h4, hB0s]; linarith
          · rw [h4]; linarith
        simp only [hY]
        rw [← ENNReal.ofReal_mul hw0.le, hw, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        rw [div_le_iff₀ hA0]
        refine (mul_le_mul_of_nonneg_left hX' hlam0.le).trans_eq ?_
        field_simp
        ring
      rcases le_or_gt |d| (D1 : ℤ) with hdD | hdD
      · -- cells at bounded distance
        have hdD' : |(d : ℝ)| ≤ D1 := by exact_mod_cast hdD
        obtain ⟨Bd, hBd, hgood⟩ := hco Ω P ω hω L A hS hLLc hAc hlow c e he d hdD'
        set M : Set Ω := toMeasurable P Bd with hM
        have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
        have hMP : P M ≤ ENNReal.ofReal ε0 := by rw [hM, measure_toMeasurable]; exact hBd
        set v1 : ℝ := exp (lam * (2 - c3 * (d : ℝ) ^ 2 - k / 32)) with hv1
        have keyA : ∀ᵐ a ∂P, ENNReal.ofReal (exp (lam * X i j j' (ω a) / A))
            ≤ ENNReal.ofReal v1 + M.indicator Y a
              + bad.indicator (fun _ => ENNReal.ofReal v2) a := by
          filter_upwards [hgood, byZ] with a hg hz
          by_cases hocc : AllOcc (ω a) c n s
          swap
          · refine le_trans ?_ le_add_self
            rw [indicator_of_mem (show a ∈ bad from hocc)]
            exact ENNReal.ofReal_le_ofReal (hocc_bad a hocc)
          refine le_trans ?_ le_self_add
          by_cases hMa : a ∈ M
          · rw [indicator_of_mem hMa]
            refine le_trans ?_ le_add_self
            refine (hz hocc).trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_))
            rw [hw, exp_le_one_iff, neg_nonpos]
            positivity
          · rw [indicator_of_notMem hMa, add_zero, hv1]
            refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
            have hnot : a ∉ Bd := fun h => hMa (subset_toMeasurable _ _ h)
            obtain ⟨⟨m, hm, o1, o2⟩, hcost⟩ := hg hnot
            rw [← hW] at hm o2 hcost
            rw [← hs, ← ec'] at o2
            have hLB := hXle a (s + c3 * (d : ℝ) ^ 2 * A - 2 * A + k * A / 32) hocc
              fun l hl => by
                obtain ⟨α1, β1, α2, β2, a1, a2, b1, b2, mu, mv, hl'⟩ := route a m hm o1 o2 l hl
                refine le_trans ?_ hl'
                have h1 := hcost α1 β1 α2 β2 a1 a2 b1 b2 mu (by rwa [← hs])
                rw [← hs] at h1
                have h2 := dlow α1 β1 α2 β2 a1 a2 b1 b2
                linarith
            have hX' : X i j j' (ω a) ≤ -(c3 * (d : ℝ) ^ 2 * A) + 2 * A - k * A / 32 := by
              refine hLB.trans ?_
              rcases min_cases (B0 * s) (s + c3 * (d : ℝ) ^ 2 * A - 2 * A + k * A / 32) with
                ⟨h4, _⟩ | ⟨h4, _⟩
              · rw [h4, hB0s]
                have h5 : k * A / 32 ≤ s := by
                  have h6 := mul_le_mul_of_nonneg_left hAL hk0.le
                  rw [← hs] at h6
                  linarith
                have := mul_le_mul_of_nonneg_right hμ2 hs0.le
                linarith
              · rw [h4]; linarith
            rw [div_le_iff₀ hA0]
            refine (mul_le_mul_of_nonneg_left hX' hlam0.le).trans_eq ?_
            ring
        have hIM : ∫⁻ a, M.indicator Y a ∂P ≤ ENNReal.ofReal T1 := by
          have e1 : ∀ a, M.indicator Y a = M.indicator 1 a * Y a := by
            intro a
            by_cases ha : a ∈ M
            · simp [indicator_of_mem ha]
            · simp [indicator_of_notMem ha]
          simp only [e1]
          have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
            (f := M.indicator 1) (g := Y) (measurable_one.indicator hMm).aemeasurable hYm
          have h1 : ∫⁻ a, M.indicator (1 : Ω → ℝ≥0∞) a ^ (2 : ℝ) ∂P = P M := by
            have e2 : ∀ a, M.indicator (1 : Ω → ℝ≥0∞) a ^ (2 : ℝ) = M.indicator 1 a := by
              intro a
              by_cases ha : a ∈ M
              · simp [indicator_of_mem ha]
              · simp [indicator_of_notMem ha]
            simp only [e2]
            exact lintegral_indicator_one hMm
          simp only [Pi.mul_apply] at hH
          rw [h1] at hH
          refine (hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow hMP (by norm_num))
            (ENNReal.rpow_le_rpow hY2 (by norm_num)))).trans ?_
          rw [ENNReal.ofReal_rpow_of_pos hε00, ENNReal.ofReal_rpow_of_pos hC20,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, hε0, sqrt_sq (by positivity)]
          have h4 : √C2 ≤ C2 := by
            refine (sqrt_le_left hC20.le).2 ?_
            exact le_self_pow₀ hC21 two_ne_zero
          refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
          rw [div_mul_cancel₀ _ hC20.ne']
        have hI : ∫⁻ a, ENNReal.ofReal (exp (lam * X i j j' (ω a) / A)) ∂P
            ≤ ENNReal.ofReal v1 + ENNReal.ofReal T1
              + ENNReal.ofReal (T2 / 4 * exp (-κ * |(d : ℝ)|)) := by
          refine (lintegral_mono_ae keyA).trans ?_
          rw [lintegral_add_right _ (measurable_const.indicator hbm), lintegral_indicator_const hbm,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          exact add_le_add (add_le_add le_rfl hIM) hI2
        have hv1le : v1 ≤ T2 / 4 * exp (-κ * |(d : ℝ)|) := by
          have h1 : v1 ≤ exp (lam * (2 - k / 32)) * exp (-κ * |(d : ℝ)|) := by
            rw [hv1, ← exp_add]
            refine exp_le_exp.2 ?_
            have e1 : lam * (2 - c3 * (d : ℝ) ^ 2 - k / 32)
                = lam * (2 - k / 32) - lam * c3 * (d : ℝ) ^ 2 := by ring
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_right hkT hexp.le)
        refine hI.trans ?_
        rw [if_pos hdD]
        have hv10 : 0 ≤ v1 := (exp_pos _).le
        have g0' : 0 ≤ T2 / 4 * exp (-κ * |(d : ℝ)|) := by positivity
        rw [← ENNReal.ofReal_add hv10 hT10.le, ← ENNReal.ofReal_add (add_nonneg hv10 hT10.le) g0']
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ T2 * exp (-κ * |(d : ℝ)|) := by positivity
        linarith
      · -- cells far apart, but within reach
        have hdD' : (D1 : ℝ) + 1 ≤ |(d : ℝ)| := by
          exact_mod_cast (show (D1 : ℤ) + 1 ≤ |d| by omega)
        have keyB : ∀ᵐ a ∂P, ENNReal.ofReal (exp (lam * X i j j' (ω a) / A))
            ≤ ENNReal.ofReal w * Y a + bad.indicator (fun _ => ENNReal.ofReal v2) a := by
          filter_upwards [byZ] with a hz
          by_cases hocc : AllOcc (ω a) c n s
          · exact (hz hocc).trans le_self_add
          refine le_trans ?_ le_add_self
          rw [indicator_of_mem (show a ∈ bad from hocc)]
          exact ENNReal.ofReal_le_ofReal (hocc_bad a hocc)
        refine (lintegral_mono_ae keyB).trans ?_
        rw [lintegral_add_right _ (measurable_const.indicator hbm), lintegral_indicator_const hbm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, if_neg (not_le.2 hdD), zero_add]
        refine (add_le_add (mul_le_mul_right hY1 _) hI2).trans ?_
        rw [← ENNReal.ofReal_mul hw0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : w * C2 ≤ T2 / 4 * exp (-κ * |(d : ℝ)|) := by
          have h2 : w ≤ exp (-κ * D1) * exp (-κ * |(d : ℝ)|) := by
            rw [hw, ← exp_add]
            refine exp_le_exp.2 ?_
            have h3 : (D1 : ℝ) * |(d : ℝ)| + |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
              have := mul_le_mul_of_nonneg_right hdD' (abs_nonneg (d : ℝ))
              rw [← sq_abs (d : ℝ), pow_two]
              linarith
            have h4 : (D1 : ℝ) ≤ D1 * |(d : ℝ)| := by
              refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
              have : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
              linarith
            have h5 := mul_le_mul hκc3 (show (D1 : ℝ) + |(d : ℝ)| ≤ (d : ℝ) ^ 2 by linarith)
              (by positivity) (by positivity)
            linarith
          refine (mul_le_mul_of_nonneg_right h2 hC20.le).trans ?_
          have h6 := mul_le_mul_of_nonneg_right hD1T hexp.le
          refine le_trans (le_of_eq (by ring)) h6
        have : 0 ≤ T2 * exp (-κ * |(d : ℝ)|) := by positivity
        linarith
    -- the errors of the holes, at the two ends
    obtain ⟨H0, hH0b, hH00, hH0n⟩ := hhole Ω P ω hω x
    obtain ⟨H1, hH1b, hH10, hH1n⟩ := hhole Ω P ω hω (cen x e s W q 0)
    set G : Ω → ℝ := fun a => exp (θ * (9 * B0 + 1) * (H0 a + H1 a) / A) with hG
    have hGm : AEMeasurable (fun a => ENNReal.ofReal (G a)) P :=
      (continuous_exp.comp_aestronglyMeasurable
        (((hH0b.meas.add hH1b.meas).const_mul (θ * (9 * B0 + 1))).mul_const A⁻¹)).aemeasurable.ennreal_ofReal
    have hG2 : ∫⁻ a, ENNReal.ofReal (G a) ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal 2 := by
      have h1 := hH0b.add hH1b
      have hθH : 2 * θ * (9 * B0 + 1) * (Ch + Ch) ≤ 1 := by
        have h2 := mul_le_mul_of_nonneg_left
          (show θ ≤ 1 / (4 * (9 * B0 + 1) * (Ch + 1)) by rw [hθ]; exact min_le_right _ _)
          (show (0 : ℝ) ≤ 4 * (9 * B0 + 1) * (Ch + 1) by positivity)
        rw [mul_one_div_cancel (by positivity)] at h2
        have h3 : 0 ≤ θ * (9 * B0 + 1) := by positivity
        linarith
      have key : ∀ a, ENNReal.ofReal (G a) ^ (2 : ℝ)
          ≤ ENNReal.ofReal (exp (|H0 a + H1 a| / (Ch + Ch))) := by
        intro a
        rw [ENNReal.ofReal_rpow_of_pos (exp_pos _)]
        rw [← exp_mul]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        have h0 : 0 ≤ H0 a + H1 a := add_nonneg (hH00 a) (hH10 a)
        rw [abs_of_nonneg h0, le_div_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hθH h0
        have h3 : θ * (9 * B0 + 1) * (H0 a + H1 a) / A ≤ θ * (9 * B0 + 1) * (H0 a + H1 a) :=
          div_le_self (by positivity) hA1
        have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * (Ch + Ch) by positivity)
        linarith
      refine (lintegral_mono key).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal h1.integrable (ae_of_all _ fun _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal h1.le_two
    set dz : (Fin q → ℤ) → ℕ → ℤ := fun d m => if h : m < q then d ⟨m, h⟩ else 0 with hdz
    set Jd : (Fin q → ℤ) → ℕ → ℤ := fun d i => ∑ m ∈ Finset.range i, dz d m with hJd
    set Pd : (Fin q → ℤ) → Ω → ℝ≥0∞ := fun d a =>
      ∏ i ∈ Finset.range q, Fn i (Jd d i) (Jd d (i + 1)) (ω a) with hPd
    have hPm : ∀ d, Measurable (Pd d) := fun d =>
      Finset.measurable_prod _ fun i _ => (hFm _ _ _).comp (Law.measurable_conf hω)
    have term : ∀ d : Fin q → ℤ, ∫⁻ a, Pd d a * ENNReal.ofReal (G a) ∂P
        ≤ (∏ i, ENNReal.ofReal (f (d i))) * ENNReal.ofReal 2 := by
      intro d
      have hJ : ∀ i, Jd d (i + 1) - Jd d i = dz d i := fun i => by
        simp only [hJd, Finset.sum_range_succ, add_sub_cancel_left]
      have hsq : ∫⁻ a, Pd d a ^ (2 : ℝ) ∂P ≤ ∏ i ∈ Finset.range q,
          ENNReal.ofReal (f (dz d i) ^ (2 * b)) ^ (1 / b : ℝ) := by
        have e1 : ∀ a, Pd d a ^ (2 : ℝ)
            = ∏ i ∈ Finset.range q, Fn i (Jd d i) (Jd d (i + 1)) (ω a) ^ (2 : ℝ) := fun a => by
          simp only [hPd]
          rw [ENNReal.prod_rpow_of_nonneg two_pos.le]
        simp only [e1]
        refine (lintegral_prod_classes hω hb0
          (fun i => closedBall (cen x e s W i (Jd d i)) ρ) (fun _ => measurableSet_closedBall)
          (fun i _ i' _ hne hmod => ?_)
          (fun i V => Fn i (Jd d i) (Jd d (i + 1)) V ^ (2 : ℝ))
          (fun i _ => (hFm _ _ _).pow_const _) (fun i _ V => by
            simp only [hFn, hloc])).trans (Finset.prod_le_prod' fun i _ => ?_)
        · refine closedBall_disjoint_closedBall ?_
          have h1 : (b : ℝ) ≤ |(i : ℝ) - i'| := by
            have h2 : (b : ℤ) ∣ (i : ℤ) - i' := by
              have : (i : ℤ) % b = (i' : ℤ) % b := by exact_mod_cast hmod
              exact Int.ModEq.dvd (Int.ModEq.symm this)
            have h3 : (i : ℤ) - i' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
            have h4 := Int.le_of_dvd (abs_pos.2 h3) ((dvd_abs _ _).2 h2)
            exact_mod_cast h4
          have h5 : |(i : ℝ) - i'| * s ≤ dist (cen x e s W i (Jd d i)) (cen x e s W i' (Jd d i')) := by
            unfold cen
            rw [norm_unit_mul he]
            refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
            rw [Complex.sub_re]
            change _ = |(i : ℝ) * s - (i' : ℝ) * s|
            rw [← sub_mul, abs_mul, abs_of_pos hs0]
          have h6 := mul_le_mul_of_nonneg_right h1 hs0.le
          have h7 := mul_lt_mul_of_pos_right hb2R hs0
          linarith
        · refine ENNReal.rpow_le_rpow ?_ (by positivity)
          have h1 := factor i (Jd d i) (Jd d (i + 1))
          rw [hJ] at h1
          refine le_trans (le_of_eq (lintegral_congr fun a => ?_)) h1
          rw [← ENNReal.rpow_mul]
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
        (f := Pd d) (g := fun a => ENNReal.ofReal (G a)) (hPm d).aemeasurable hGm
      refine le_trans h1 (mul_le_mul' ?_ ?_)
      · refine (ENNReal.rpow_le_rpow hsq (by positivity)).trans (le_of_eq ?_)
        rw [← ENNReal.prod_rpow_of_nonneg (by positivity), ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ => ?_
        have e1 : dz d i = d i := by simp only [hdz, dif_pos i.2, Fin.eta]
        rw [← ENNReal.rpow_mul, e1, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (hf0 _) _)
          (by positivity)]
        congr 1
        rw [← rpow_natCast (f (d i)), ← rpow_mul (hf0 _)]
        have e2 : ((2 * b : ℕ) : ℝ) * (1 / b * (1 / 2)) = 1 := by
          push_cast
          field_simp
        rw [e2, rpow_one]
      · refine (ENNReal.rpow_le_rpow hG2 (by positivity)).trans ?_
        have := ENNReal.rpow_le_rpow_of_exponent_le (x := ENNReal.ofReal 2) (y := 1 / 2) (z := 1)
          (ENNReal.one_le_ofReal.2 one_le_two) (by norm_num)
        rwa [ENNReal.rpow_one] at this
    have key : ∀ᵐ a ∂P, ENNReal.ofReal (exp (θ * (q * s
          - cst E μ (ω a) x (x + e * ((q * s : ℝ) : ℂ))) / A))
        ≤ ∑' d : Fin q → ℤ, Pd d a * ENNReal.ofReal (G a) := by
      have ey : cen x e s W q 0 = x + e * ((q * s : ℝ) : ℂ) := by
        unfold cen
        congr 2
        apply Complex.ext <;> simp
      filter_upwards [hω.ae_exists_shortest hE, hω.ae_nearest, hH0n, hH1n] with a ha hn' h0 h1
      rw [← ey]
      set y : ℂ := cen x e s W q 0 with hy
      have := ha ∅ finite_empty (nearest (ω a) x) (nearest (ω a) y) (hn' x).2
        (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hn' x).1 (hn' y).1
      rw [union_empty] at this
      obtain ⟨l, hl, hlen⟩ := this
      obtain ⟨j, j0, _, hj⟩ := decompose (W := W) (μ := μ) (B := B0) (k := q) (n := n) hE he hs0 hW0
        hμ hB01 hq hl h0 h1
      set d : Fin q → ℤ := fun m => j (m.1 + 1) - j m.1 with hd
      have hJj : ∀ i ≤ q, Jd d i = j i := by
        intro i hi
        have e1 : Jd d i = ∑ m ∈ Finset.range i, (j (m + 1) - j m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmk : m < q := (Finset.mem_range.1 hm).trans_le hi
          simp only [hdz, dif_pos hmk, hd]
        rw [e1, Finset.sum_range_sub j, j0, sub_zero]
      refine le_trans ?_ (ENNReal.le_tsum d)
      have eP : Pd d a = ENNReal.ofReal (exp (∑ i ∈ Finset.range q,
          θ * X i (j i) (j (i + 1)) (ω a) / A)) := by
        rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik := Finset.mem_range.1 hi
        rw [hJj i hik.le, hJj (i + 1) hik]
        simp only [hFn]
      rw [eP, ← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hG]
      rw [← exp_add, ← Finset.sum_div, ← Finset.mul_sum, ← add_div]
      refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hA0.le)
      rw [mul_assoc θ, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hθ0.le
      have : cst E μ (ω a) x y = pathLength l / μ := by rw [hlen]; rfl
      rw [this]
      simp only [hX]
      exact hj
    refine (lintegral_mono_ae key).trans ?_
    have hm : ∀ d, AEMeasurable (fun a => Pd d a * ENNReal.ofReal (G a)) P := fun d =>
      (hPm d).aemeasurable.mul hGm
    rw [lintegral_tsum hm]
    refine (ENNReal.tsum_le_tsum term).trans_eq ?_
    rw [ENNReal.tsum_mul_right, tsum_pi_prod (fun m => ENNReal.ofReal (f m)),
      ← ENNReal.ofReal_tsum_of_nonneg hf0 hfs, ← hSf, ← ENNReal.ofReal_pow hSf0,
      ← ENNReal.ofReal_mul (pow_nonneg hSf0 _)]
  -- Jensen
  have low : ∀ q : ℕ, 2 ≤ q → q * s + q * (A * log 2 / θ) ≤ ∫ a, tau E μ ω (q * s) a ∂P := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hqs : 1 ≤ (q : ℝ) * s := one_le_mul_of_one_le_of_one_le hq1 hs1
    have h1 := hdev Ω P ω hω E hE μ hμ (q * s) hqs
    have hi : Integrable (fun a => tau E μ ω (q * s) a) P := by
      have := h1.integrable_self.add (integrable_const (q * s : ℝ))
      refine this.congr (ae_of_all _ fun a => ?_)
      simp
    set Z : Ω → ℝ := fun a => θ * (q * s - tau E μ ω (q * s) a) / A with hZ
    have hZi : Integrable Z P := (((integrable_const (q * s : ℝ)).sub hi).const_mul θ).div_const A
    have hZm : Measurable Z :=
      (((measurable_tau hω hE μ (q * s)).const_sub _).const_mul θ).div_const A
    have hbound : ∫⁻ a, ENNReal.ofReal (exp (Z a)) ∂P ≤ ENNReal.ofReal (Sf ^ q * 2) := by
      refine le_of_eq_of_le (lintegral_congr fun a => ?_) (main q (by omega))
      have e2 : cst E μ (ω a) x (x + e * ((q * s : ℝ) : ℂ)) = tau E μ ω (q * s) a := by
        rw [hx, hee, zero_add, one_mul]
        rfl
      rw [e2]
    have h2 := exp_integral_le hZi (by positivity) hZm hbound
    have h3 : Sf ^ q * 2 ≤ exp (-(q * log 2)) := by
      have h4 : Sf ^ q ≤ (1 / 4) ^ q := pow_le_pow_left₀ hSf0 hSf4 q
      have h5 : exp (-(q * log 2)) = (1 / 2 : ℝ) ^ q := by
        rw [← mul_neg, exp_nat_mul, exp_neg, exp_log two_pos, one_div]
      have h6 : (1 / 4 : ℝ) ^ q = (1 / 2) ^ q * (1 / 2) ^ q := by
        rw [← mul_pow]; norm_num
      have h7 : (1 / 2 : ℝ) ^ q ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [h5]
      have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ (1 / 2) ^ q by positivity)
      linarith
    have h9 := exp_le_exp.1 (h2.trans h3)
    have e3 : ∫ a, Z a ∂P = θ * (q * s - ∫ a, tau E μ ω (q * s) a ∂P) / A := by
      simp only [hZ]
      rw [integral_div, integral_const_mul, integral_sub (integrable_const _) hi, integral_const]
      simp
    rw [e3, div_le_iff₀ hA0] at h9
    have h10 : q * s - ∫ a, tau E μ ω (q * s) a ∂P ≤ -(q * (A * log 2 / θ)) := by
      have e4 : -(q * (A * log 2 / θ)) = -(q * log 2) * A / θ := by ring
      rw [e4, le_div_iff₀ hθ0, mul_comm]
      exact h9
    linarith
  -- contradiction with the limit
  have hlim := (hmu Ω P ω hω).1
  have hat : Tendsto (fun q : ℕ => (q : ℝ) * s) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hs0
  have h1 := hlim.comp hat
  have h2 : 1 + A * log 2 / θ / s ≤ 1 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop 2] with q hq
    have hq0 : (0 : ℝ) < q := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    simp only [Function.comp_apply]
    rw [le_div_iff₀ (mul_pos hq0 hs0)]
    refine le_trans (le_of_eq ?_) (low q hq)
    field_simp
  have : 0 < A * log 2 / θ / s := by positivity
  linarith

end Ch2
end ProximityRoutesKPZ
