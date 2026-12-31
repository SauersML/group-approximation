/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.AtRecords
public import ProximityRoutesKPZ.Ch2.QLittle
public import ProximityRoutesKPZ.Ch2.Records

/-!
# Chapter 2, §3: Proposition 3.3, reduced to the upper bound of the variance

`VarUpper` is the upper bound `Var T_L ≤ C (L / s) log ^ 2 (2 L / s) R(s) ^ 2` at records, which is
still open. With Lemma 3.2 (`exists_variance`) and the iteration (`exists_ratio_bound`) it gives
Proposition 3.3.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real Asymptotics
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- **Open step**: the upper bound of the variance at records, by Efron-Stein on strips. -/
def VarUpper (E : Set ℂ → ℂ → ℂ → Prop) (α μ : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∃ C L0 s0 : ℝ, 0 < C ∧ ∀ L : ℕ,
      IsRecord (fun n : ℕ => qdev E μ P ω n) α L → L0 ≤ (L : ℝ) → ∀ s : ℝ, s0 ≤ s → s ≤ L →
        ∫ a, (tau E μ ω L a - ∫ b, tau E μ ω L b ∂P) ^ 2 ∂P
          ≤ C * (L / s) * log (2 * L / s) ^ 2 * Rq (fun n : ℕ => qdev E μ P ω n) α s ^ 2

/-- A large number `B` with `K log (2 B) ≤ B ^ (1 / 5)`. -/
lemma exists_large_base {K : ℝ} (hK : 0 < K) :
    ∃ B : ℝ, 1 < B ∧ K * log (2 * B) ≤ B ^ (1 / 5 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun B : ℝ => 2 * B) atTop atTop := tendsto_id.const_mul_atTop two_pos
  set c : ℝ := 1 / (K * 2 ^ (1 / 5 : ℝ)) with hc
  have h2p : (0 : ℝ) < 2 ^ (1 / 5 : ℝ) := rpow_pos_of_pos two_pos _
  have hc0 : 0 < c := by positivity
  obtain ⟨B, hB1, hB2⟩ := (((h.comp h2).eventually_le_const hc0).and
    (eventually_gt_atTop (1 : ℝ))).exists
  refine ⟨B, hB2, ?_⟩
  have hB0 : 0 < B := one_pos.trans hB2
  change log (2 * B) / (2 * B) ^ (1 / 5 : ℝ) ≤ c at hB1
  rw [div_le_iff₀ (rpow_pos_of_pos (by linarith) _), mul_rpow zero_le_two hB0.le] at hB1
  have h3 := mul_le_mul_of_nonneg_left hB1 hK.le
  refine h3.trans_eq ?_
  rw [hc]
  field_simp

/-- **Proposition 3.3**, given the upper bound of the variance. -/
theorem exists_ratio_of_varUpper (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) :
    ∃ μ : ℝ, 1 < μ ∧ (VarUpper.{u} E α μ →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
          Rq (fun n : ℕ => qdev E μ P ω n) α t
            ≤ C * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s) := by
  obtain ⟨μ, hμ1, hlim, c, η, L0, hc, hη, hL0, hlow⟩ := exists_variance.{u} E hE α hα hα3
  obtain ⟨μ', hμ', hq⟩ := exists_mu_qdev.{u} E hE
  refine ⟨μ, hμ1, fun hV Ω _ P _ ω hω => ?_⟩
  -- the two constants `μ` are the same
  have hμμ : μ = μ' := by
    have key : ∀ ν : ℝ, 0 < ν →
        Tendsto (fun s => (∫ a, tau E ν ω s a ∂P) / s) atTop (𝓝 1) →
          Tendsto (fun s : ℝ => (∫ a, Rate.T E (ω a) 0 (s : ℂ) ∂P) / s) atTop (𝓝 ν) := by
      intro ν hν h
      have h1 := h.const_mul ν
      rw [mul_one] at h1
      refine h1.congr fun s => ?_
      have e : ∫ a, tau E ν ω s a ∂P = (∫ a, Rate.T E (ω a) 0 (s : ℂ) ∂P) / ν :=
        integral_div _ _
      have := hν.ne'
      rw [e]
      field_simp
    exact tendsto_nhds_unique (key μ (one_pos.trans hμ1) (hlim Ω P ω hω))
      (key μ' (one_pos.trans hμ') (hq Ω P ω hω).1)
  have hqo : Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0) := by
    rw [hμμ]; exact (hq Ω P ω hω).2.2.2
  set q : ℕ → ℝ := fun n : ℕ => qdev E μ P ω n with hqdef
  have hRo := tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hRo.eventually_le_const hη)
  obtain ⟨C, L1, s0, hC, hup⟩ := hV Ω P ω hω
  set K : ℝ := √(C / c) with hK
  have hK0 : 0 < K := sqrt_pos.2 (div_pos hC hc)
  obtain ⟨B, hB1, hBK⟩ := exists_large_base hK0
  have hB0 : 0 < B := one_pos.trans hB1
  set t0 : ℝ := max (max 1 T) (max s0 (max L0 L1)) with ht0
  have ht01 : 1 ≤ t0 := (le_max_left _ _).trans (le_max_left _ _)
  refine exists_ratio_bound (B := B) (β := 7 / 10) (t₀ := t0) hα.le (by norm_num) hB1 ht01
    fun t ht => ?_
  by_contra hcon
  rw [not_le] at hcon
  have ht1 : 1 ≤ t := ht01.trans ht
  have htp : 0 < t := one_pos.trans_le ht1
  have htT : T ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have hts : s0 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htL0 : L0 ≤ t :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht
  have htL1 : L1 ≤ t :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht
  obtain ⟨L, hrec, htL, hLB, he⟩ := exists_record_of_ratio (q := q) (α := α) (β := 7 / 10)
    hB1.le (by linarith) htp hcon
  have hLp : (0 : ℝ) < L := htp.trans htL
  have hRL : Rq q α L ≤ η * L := by
    have := hT L (htT.trans htL.le)
    rwa [div_le_iff₀ hLp] at this
  have h1 := hlow Ω P ω hω L hrec (htL0.trans htL.le) hRL
  have h2 := hup L hrec (htL1.trans htL.le) t hts htL.le
  set r : ℝ := L / t with hr
  have hr1 : 1 ≤ r := (one_le_div htp).2 htL.le
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrB : r ≤ B := (div_le_iff₀ htp).2 hLB
  have e2r : 2 * (L : ℝ) / t = 2 * r := by rw [hr]; ring
  rw [e2r] at h2
  have hlog : 0 ≤ log (2 * r) := log_nonneg (by linarith)
  have hRt : 0 < Rq q α t := Rq_pos htp
  have hRLp : 0 < Rq q α L := Rq_pos hLp
  -- the two bounds of the variance
  have h3 : Rq q α L ≤ K * (√r * log (2 * r) * Rq q α t) := by
    have h4 : Rq q α L ^ 2 ≤ (K * (√r * log (2 * r) * Rq q α t)) ^ 2 := by
      have e : (K * (√r * log (2 * r) * Rq q α t)) ^ 2
          = (C * r * log (2 * r) ^ 2 * Rq q α t ^ 2) / c := by
        rw [mul_pow, mul_pow, mul_pow, hK, sq_sqrt (div_pos hC hc).le, sq_sqrt hr0.le]
        ring
      rw [e, le_div_iff₀ hc, mul_comm]
      exact h1.trans h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h4
  -- against the ratio
  have h5 : Rq q α (B * t) ≤ B ^ (7 / 10 : ℝ) * Rq q α t := by
    have e1 : B * t / L = B / r := by
      rw [hr]
      have := htp.ne'
      have := hLp.ne'
      field_simp
    rw [he, e1]
    have h6 : (B / r) ^ α * √r ≤ √B := by
      have h7 : (B / r) ^ α ≤ √(B / r) := by
        rw [sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le ((one_le_div hr0).2 hrB) (by linarith)
      refine (mul_le_mul_of_nonneg_right h7 (sqrt_nonneg _)).trans_eq ?_
      rw [← sqrt_mul (div_pos hB0 hr0).le, div_mul_cancel₀ _ hr0.ne']
    have h8 : log (2 * r) ≤ log (2 * B) := log_le_log (by linarith) (by linarith)
    have h9 : √B * B ^ (1 / 5 : ℝ) = B ^ (7 / 10 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add hB0]
      norm_num
    calc (B / r) ^ α * Rq q α L
        ≤ (B / r) ^ α * (K * (√r * log (2 * r) * Rq q α t)) :=
          mul_le_mul_of_nonneg_left h3 (rpow_nonneg (div_pos hB0 hr0).le _)
      _ = ((B / r) ^ α * √r) * (K * log (2 * r)) * Rq q α t := by ring
      _ ≤ √B * B ^ (1 / 5 : ℝ) * Rq q α t := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h6 ?_ (mul_nonneg hK0.le hlog)
            (sqrt_nonneg _)) hRt.le
          exact (mul_le_mul_of_nonneg_left h8 hK0.le).trans hBK
      _ = B ^ (7 / 10 : ℝ) * Rq q α t := by rw [h9]
  exact absurd hcon (not_lt.2 h5)

end Ch2
end ProximityRoutesKPZ
