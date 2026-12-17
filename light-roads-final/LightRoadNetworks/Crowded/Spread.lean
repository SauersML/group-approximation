/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# Weights spread evenly over sets

Let `S y` be disjoint sets of measure at least `r`, for `y` in a finite set `Y`, and let `p y` be weights in `[0, 1]`. The
function that has on `S y` the constant value `p y * r / μ (S y)` has values in `[0, 1]`, and its integral is `r` times the
sum of the weights.
-/

@[expose] public section

open MeasureTheory

namespace LightRoadNetworks

variable {X β : Type*} [MeasurableSpace X]

/-- The function that has on each `S y` the constant value `p y * (r / μ (S y))`. -/
noncomputable def spread (μ : Measure X) (S : β → Set X) (r : ℝ) (p : β → ℝ) (Y : Finset β) (z : X) : ℝ :=
  ∑ y ∈ Y, (S y).indicator (fun _ ↦ p y * (r / μ.real (S y))) z

section

variable {μ : Measure X} {S : β → Set X} {r : ℝ} {p : β → ℝ} {Y : Finset β}

#report in theorem measurable_spread (hS : ∀ y ∈ Y, MeasurableSet (S y)) : Measurable (spread μ S r p Y) := by
  classical
  change Measurable fun z ↦ ∑ y ∈ Y, (S y).indicator (fun _ ↦ p y * (r / μ.real (S y))) z
  induction Y using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (measurable_const.indicator (hS a (Finset.mem_insert_self a s))).add
      (ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))

#report in theorem spread_eq_zero {z : X} (hz : ∀ y ∈ Y, z ∉ S y) : spread μ S r p Y z = 0 :=
  Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem (hz y hy) _

#report in theorem spread_eq {y : β} (hy : y ∈ Y) (hdis : ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → Disjoint (S v) (S w)) {z : X} (hz : z ∈ S y) :
    spread μ S r p Y z = p y * (r / μ.real (S y)) := by
  unfold spread
  rw [Finset.sum_eq_single y]
  · exact Set.indicator_of_mem hz _
  · intro v hv hvy
    exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.1 (hdis v hv y hy hvy) h hz) _
  · exact fun h ↦ absurd hy h

#report in theorem spread_nonneg (hr : 0 ≤ r) (hp : ∀ y, 0 ≤ p y) (z : X) : 0 ≤ spread μ S r p Y z :=
  Finset.sum_nonneg fun y _ ↦ Set.indicator_nonneg
    (fun _ _ ↦ mul_nonneg (hp y) (div_nonneg hr ENNReal.toReal_nonneg)) z

#report in theorem spread_le_one (hr : 0 < r) (hS : ∀ y ∈ Y, r ≤ μ.real (S y)) (hp1 : ∀ y, p y ≤ 1)
    (hdis : ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → Disjoint (S v) (S w)) (z : X) : spread μ S r p Y z ≤ 1 := by
  by_cases h : ∃ y ∈ Y, z ∈ S y
  · obtain ⟨y, hy, hz⟩ := h
    rw [spread_eq hy hdis hz]
    have h1 : r / μ.real (S y) ≤ 1 := (div_le_one (hr.trans_le (hS y hy))).2 (hS y hy)
    have h2 : 0 ≤ r / μ.real (S y) := div_nonneg hr.le (hr.trans_le (hS y hy)).le
    have h3 := mul_le_mul (hp1 y) h1 h2 zero_le_one
    rwa [one_mul] at h3
  · rw [spread_eq_zero fun y hy hz ↦ h ⟨y, hy, hz⟩]
    exact zero_le_one

variable [IsFiniteMeasure μ]

#report in theorem integrable_spread_term (y : β) (hS : MeasurableSet (S y)) :
    Integrable (fun z ↦ (S y).indicator (fun _ ↦ p y * (r / μ.real (S y))) z) μ :=
  (integrable_const _).indicator hS

#report in /-- The integral is `r` times the sum of the weights. -/
theorem integral_spread (hr : 0 < r) (hSm : ∀ y ∈ Y, MeasurableSet (S y)) (hS : ∀ y ∈ Y, r ≤ μ.real (S y)) :
    ∫ z, spread μ S r p Y z ∂μ = r * ∑ y ∈ Y, p y := by
  unfold spread
  rw [integral_finsetSum _ fun y hy ↦ integrable_spread_term y (hSm y hy), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have h1 : 0 < μ.real (S y) := hr.trans_le (hS y hy)
  rw [integral_indicator_const _ (hSm y hy), smul_eq_mul, mul_left_comm, mul_div_cancel₀ r h1.ne', mul_comm]

#report in /-- If `g` has values in `[0, 1]` and vanishes on all `S y` with `y` outside of `Z`, then only the weights in `Z` count for
the integral of the product. -/
theorem integral_mul_spread_le (hr : 0 < r) (hSm : ∀ y ∈ Y, MeasurableSet (S y)) (hS : ∀ y ∈ Y, r ≤ μ.real (S y))
    (hp : ∀ y, 0 ≤ p y) (hp1 : ∀ y, p y ≤ 1) (hdis : ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → Disjoint (S v) (S w)) {g : X → ℝ}
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1) {Z : Finset β} (hZ : Z ⊆ Y)
    (hgZ : ∀ y ∈ Y, y ∉ Z → ∀ z ∈ S y, g z = 0) : ∫ z, g z * spread μ S r p Y z ∂μ ≤ r * ∑ y ∈ Z, p y := by
  have hZm : ∀ y ∈ Z, MeasurableSet (S y) := fun y hy ↦ hSm y (hZ hy)
  have hZS : ∀ y ∈ Z, r ≤ μ.real (S y) := fun y hy ↦ hS y (hZ hy)
  have hZd : ∀ v ∈ Z, ∀ w ∈ Z, v ≠ w → Disjoint (S v) (S w) := fun v hv w hw ↦ hdis v (hZ hv) w (hZ hw)
  rw [← integral_spread hr hZm hZS]
  have h0 := spread_nonneg (μ := μ) (S := S) (Y := Y) hr.le hp
  have h1 := spread_le_one hr hS hp1 hdis
  have h0' := spread_nonneg (μ := μ) (S := S) (Y := Z) hr.le hp
  have h1' := spread_le_one hr hZS hp1 hZd
  refine integral_mono (Integrable.of_bound (hg.mul (measurable_spread hSm)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ ?_)) (Integrable.of_bound (measurable_spread hZm).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ ?_)) fun z ↦ ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 z) (h0 z))]
    exact (mul_le_mul (hg1 z) (h1 z) (h0 z) zero_le_one).trans (le_of_eq (one_mul 1))
  · rw [Real.norm_eq_abs, abs_of_nonneg (h0' z)]
    exact h1' z
  · change g z * spread μ S r p Y z ≤ spread μ S r p Z z
    by_cases h : ∃ y ∈ Y, z ∈ S y
    · obtain ⟨y, hy, hz⟩ := h
      by_cases hyZ : y ∈ Z
      · rw [spread_eq hyZ hZd hz, ← spread_eq hy hdis hz]
        exact mul_le_of_le_one_left (h0 z) (hg1 z)
      · rw [hgZ y hy hyZ z hz, zero_mul]
        exact h0' z
    · rw [spread_eq_zero fun y hy hz ↦ h ⟨y, hy, hz⟩, mul_zero]
      exact h0' z

end

#report in /-- A finite sum of powers of `1 / 2` is at most twice the bound for the largest one. -/
theorem sum_two_zpow_neg_le (T : Finset ℤ) : ∀ t : ℤ, (∀ j ∈ T, t ≤ j) → ∑ j ∈ T, (2 : ℝ) ^ (-j) ≤ 2 * 2 ^ (-t) := by
  classical
  induction T using Finset.induction_on_min with
  | empty =>
    intro t _
    rw [Finset.sum_empty]
    positivity
  | insert a s hs ih =>
    intro t ht
    have ha : a ∉ s := fun h1 ↦ lt_irrefl a (hs a h1)
    rw [Finset.sum_insert ha]
    have h1 := ih (a + 1) fun j hj ↦ Int.add_one_le_iff.2 (hs j hj)
    have h2 : (2 : ℝ) ^ (-(a + 1)) = 2 ^ (-a) / 2 := by
      have h3 : -(a + 1) = -a - 1 := by ring
      rw [h3, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]
    have h3 : (2 : ℝ) ^ (-a) ≤ 2 ^ (-t) :=
      zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (ht a (Finset.mem_insert_self a s)))
    rw [h2] at h1
    linarith

#report in /-- Numbers that grow linearly, with weights that fall like powers of `1 / 2`. -/
theorem sum_linear_mul_le {A : ℝ} (hA : 0 ≤ A) (U : Finset ℕ) :
    ∑ u ∈ U, ((2 : ℝ) ^ u)⁻¹ * (A + u) ≤ 2 * A + 2 := by
  have key : ∀ n : ℕ, ∑ u ∈ Finset.range n, ((2 : ℝ) ^ u)⁻¹ * (A + u) = 2 * A + 2 - 2 * (A + n + 1) * ((2 : ℝ) ^ n)⁻¹ := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, pow_zero, inv_one, Nat.cast_zero]
      ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, mul_inv]
      push_cast
      ring
  obtain ⟨n, hn⟩ : ∃ n : ℕ, U ⊆ Finset.range n := by
    obtain ⟨b, hb⟩ := U.bddAbove
    exact ⟨b + 1, fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hb (Finset.mem_coe.2 hj)))⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hn fun u _ _ ↦ by positivity).trans ?_
  rw [key n]
  have h1 : 0 ≤ 2 * (A + n + 1) * ((2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

#report in /-- The type of a sum of weights `T`, compared with the number `Φ`: the first `u` for which `2 ^ (u + 1) * T` is at least
`Φ`. -/
theorem exists_type {T Φ : ℝ} (hT : 0 < T) : ∃ u : ℕ, Φ ≤ 2 ^ (u + 1) * T ∧ (u = 0 ∨ 2 ^ u * T ≤ Φ) := by
  classical
  have h1 : ∃ n : ℕ, Φ ≤ 2 ^ (n + 1) * T := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Φ / T) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨n, ((div_le_iff₀ hT).1 hn.le).trans (mul_le_mul_of_nonneg_right ?_ hT.le)⟩
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  refine ⟨Nat.find h1, Nat.find_spec h1, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h1) with h2 | h2
  · exact Or.inl h2
  · right
    have h3 : 2 ^ (Nat.find h1 - 1 + 1) * T < Φ := not_le.1 (Nat.find_min h1 (Nat.sub_lt h2 one_pos))
    have h4 : Nat.find h1 - 1 + 1 = Nat.find h1 := Nat.succ_pred_eq_of_pos h2
    rw [h4] at h3
    exact h3.le

end LightRoadNetworks
