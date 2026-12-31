/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.LinearBound
public import ProximityRoutesKPZ.Measurability

/-!
# The route length has a second moment, and its mean is at most linear
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Linear

/-- A nonnegative random variable with a linear bound and exponential tails has two moments. -/
lemma moments_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hD : Measurable D) (hD0 : ∀ a, 0 ≤ D a) {K B c : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hc : 0 < c) {r : ℝ} (hr : 1 ≤ r)
    (tail : ∀ t : ℝ, 1 ≤ t → P {a | K * (r + t) < D a} ≤ ENNReal.ofReal (B * Real.exp (-c * t))) :
    MemLp D 2 P ∧ ∫ a, D a ∂P ≤
      (2 * K + K * B * ∑' n : ℕ, Real.exp (-c) ^ (n + 1)) * r := by
  set q := Real.exp (-c) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc)
  have hr0 : 0 < r := by linarith
  set T : ℕ → Set Ω := fun n => {a | K * (r + (n + 1)) < D a} with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => measurableSet_lt measurable_const hD
  have hTP : ∀ n, P (T n) ≤ ENNReal.ofReal (B * q ^ (n + 1)) := by
    intro n
    have h := tail (n + 1) (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have e : Real.exp (-c * (n + 1)) = q ^ (n + 1) := by
      rw [hq, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rwa [e] at h
  -- a weighted count of the thresholds passed bounds any function of `D`
  have bound : ∀ (φ : ℝ → ℝ≥0∞), Monotone φ → ∀ a,
      φ (D a) ≤ φ (K * (r + 1)) + ∑' n : ℕ, (T n).indicator (fun _ => φ (K * (r + (n + 2)))) a := by
    intro φ hφ a
    by_cases h1 : D a ≤ K * (r + 1)
    · exact (hφ h1).trans le_self_add
    rw [not_le] at h1
    have hex : ∃ n : ℕ, D a ≤ K * (r + (n + 2)) := by
      obtain ⟨n, hn⟩ := exists_nat_ge (D a / K)
      refine ⟨n, ?_⟩
      rw [div_le_iff₀ hK] at hn
      have := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ r + (n + 2) by linarith) hK.le
      linarith
    set n := Nat.find hex with hn
    have h2 : D a ≤ K * (r + (n + 2)) := Nat.find_spec hex
    have h3 : a ∈ T n := by
      change K * (r + (n + 1)) < D a
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]
        simpa using h1
      · have := Nat.find_min hex (show n - 1 < n by omega)
        rw [not_le] at this
        have e : ((n - 1 : ℕ) : ℝ) + 2 = n + 1 := by
          rw [Nat.cast_sub h0]
          push_cast
          ring
        rwa [e] at this
    refine (hφ h2).trans (le_trans ?_ le_add_self)
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [indicator_of_mem h3]
  have lint : ∀ (φ : ℝ → ℝ≥0∞), Monotone φ →
      ∫⁻ a, φ (D a) ∂P ≤ φ (K * (r + 1)) +
        ∑' n : ℕ, φ (K * (r + (n + 2))) * ENNReal.ofReal (B * q ^ (n + 1)) := by
    intro φ hφ
    refine (lintegral_mono (bound φ hφ)).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun n => (measurable_const.indicator (hTm n)).aemeasurable]
    refine add_le_add_right (ENNReal.tsum_le_tsum fun n => ?_) _
    rw [lintegral_indicator_const (hTm n)]
    exact mul_le_mul_right (hTP n) _
  have geo : Summable fun n : ℕ => q ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0.le hq1)
  -- the second moment
  have sq_sum : Summable fun n : ℕ => (K * (r + (n + 2))) ^ 2 * (B * q ^ (n + 1)) := by
    have hn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
    have s0 := summable_geometric_of_lt_one hq0.le hq1
    have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
    have := ((s2.mul_left (K ^ 2 * B * q)).add
      (s1.mul_left (K ^ 2 * B * q * (2 * (r + 2))))).add
      (s0.mul_left (K ^ 2 * B * q * (r + 2) ^ 2))
    refine this.congr fun n => ?_
    rw [pow_succ]
    ring
  have m2 : MemLp D 2 P := by
    refine (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).2
      ⟨(hD.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (D a))]
    have mono : Monotone fun x : ℝ => ENNReal.ofReal (max x 0 ^ 2) := fun x y h =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 h) 2)
    have e : ∀ a, ENNReal.ofReal (D a ^ 2) = ENNReal.ofReal (max (D a) 0 ^ 2) := fun a => by
      rw [max_eq_left (hD0 a)]
    simp only [e]
    refine (lint _ mono).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩)
    have h : ∀ n : ℕ, ENNReal.ofReal (max (K * (r + (n + 2))) 0 ^ 2)
        * ENNReal.ofReal (B * q ^ (n + 1))
        = ENNReal.ofReal ((K * (r + (n + 2))) ^ 2 * (B * q ^ (n + 1))) := by
      intro n
      rw [max_eq_left (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [tsum_congr h, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) sq_sum]
    exact ENNReal.ofReal_lt_top
  -- the mean: every threshold passed adds `K`
  refine ⟨m2, ?_⟩
  have point : ∀ a, ENNReal.ofReal (D a) ≤ ENNReal.ofReal (K * (r + 1)) +
      ∑' n : ℕ, (T n).indicator (fun _ => ENNReal.ofReal K) a := by
    intro a
    have hex : ∃ n : ℕ, D a ≤ K * (r + (n + 1)) := by
      obtain ⟨n, hn⟩ := exists_nat_ge (D a / K)
      refine ⟨n, ?_⟩
      rw [div_le_iff₀ hK] at hn
      have := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ r + (n + 1) by linarith) hK.le
      linarith
    set n := Nat.find hex with hn
    have h2 : D a ≤ K * (r + (n + 1)) := Nat.find_spec hex
    have h3 : ∀ j < n, a ∈ T j := fun j hj => by
      have := Nat.find_min hex hj
      rwa [not_le] at this
    have h4 : (n : ℝ≥0∞) * ENNReal.ofReal K
        ≤ ∑' j : ℕ, (T j).indicator (fun _ => ENNReal.ofReal K) a := by
      refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.range n))
      rw [Finset.sum_congr rfl fun j hj => indicator_of_mem (h3 j (Finset.mem_range.1 hj)) _,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ (add_le_add_right h4 _)
    have e : K * (r + (n + 1)) = K * (r + 1) + n * K := by ring
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← e]
    exact ENNReal.ofReal_le_ofReal h2
  set S := ∑' n : ℕ, q ^ (n + 1) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hl : ∫⁻ a, ENNReal.ofReal (D a) ∂P ≤ ENNReal.ofReal (K * (r + 1) + K * B * S) := by
    refine (lintegral_mono point).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun n => (measurable_const.indicator (hTm n)).aemeasurable,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add_right ?_ _
    have e : ENNReal.ofReal (K * B * S) = ∑' n : ℕ, ENNReal.ofReal (K * B * q ^ (n + 1)) := by
      rw [hS, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (geo.mul_left _)]
    rw [e]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_indicator_const (hTm n), mul_assoc, ENNReal.ofReal_mul hK.le]
    exact mul_le_mul_right (hTP n) _
  have hmean : ∫ a, D a ∂P ≤ K * (r + 1) + K * B * S := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hD0) hD.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl
  have h1 : K * B * S ≤ K * B * S * r := le_mul_of_one_le_right (by positivity) hr
  have h2 : K * (r + 1) ≤ 2 * K * r := by
    have := mul_le_mul_of_nonneg_left hr hK.le
    linarith
  linarith

/-- **The route length between the nearest points has two moments, and its mean is at most
linear.** -/
theorem exists_moment_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ r : ℝ, 1 ≤ r →
        MemLp (fun a => routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ))) 2 P ∧
        ∫ a, routeDist E (ω a) (nearest (ω a) 0) (nearest (ω a) (r : ℂ)) ∂P ≤ C * r := by
  obtain ⟨K, B, c, hK, hB, hc, h⟩ := exists_linear_bound
  have hS : 0 ≤ ∑' n : ℕ, Real.exp (-c) ^ (n + 1) := tsum_nonneg fun n => by positivity
  refine ⟨2 * K + K * B * ∑' n : ℕ, Real.exp (-c) ^ (n + 1), by positivity, ?_⟩
  intro Ω _ P _ ω hω E hE r hr
  refine moments_of_tail (Meas.measurable_routeDist ⟨hω.locallyFinite, hω.measurable_count⟩ hE _ _)
    (fun a => Real.sInf_nonneg (by rintro _ ⟨l, -, rfl⟩; exact pathLength_nonneg l))
    hK hB.le hc hr fun t ht => ?_
  have e : dist (0 : ℂ) (r : ℂ) = r := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have := h Ω P ω hω E hE 0 (r : ℂ) t ht
  rwa [e] at this

end Linear
end ProximityRoutesKPZ
