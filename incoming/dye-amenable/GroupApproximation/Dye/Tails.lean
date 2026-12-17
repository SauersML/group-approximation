import Mathlib

/-!
# Rates and tails

A function `f : X → ℕ` on a probability space may be integrable in the sense that `φ(f / C)` has a
finite integral for a given `φ` that tends to infinity and some constant `C`.  This file replaces
this by a statement on tails, `μ {w n < f} ≤ 2⁻ⁿ` for all large `n`, and goes back.

* `exists_tail_of_rate`: there is one sequence `u`, depending on `φ` only, that works for all `f`
  and all `C`.
* `lintegral_rateOf_lt_top`: for every sequence `w` there is one function `rateOf w`, depending on
  `w` only, that tends to infinity and is integrable for all `f` with this tail.

Tails of one orbit equivalence after another can be added up, so nothing else about `φ` is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace NoQuantitativeDye

theorem half_pow_mul (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

theorem le_half_pow {a : ℝ≥0∞} (n : ℕ) (h : 2 ^ n * 2 ^ n * a ≤ 2 ^ n) : a ≤ 2⁻¹ ^ n := by
  have h1 := half_pow_mul n
  generalize (2⁻¹ : ℝ≥0∞) ^ n = p at h1 ⊢
  generalize (2 : ℝ≥0∞) ^ n = q at h h1
  calc a = p * q * (p * q) * a := by rw [h1]; simp
    _ = p * p * (q * q * a) := by ring
    _ ≤ p * p * q := by gcongr
    _ = p * (p * q) := by ring
    _ = p := by rw [h1, mul_one]

/-- **From a rate to a tail.**  The sequence `u` depends on `φ` only.  The sets `s n` stand for
`{u n < f}`; they are measurable even if `f` is not. -/
theorem exists_tail_of_rate {φ : ℝ≥0 → ℝ≥0} (hφ : Tendsto φ atTop atTop) :
    ∃ u : ℕ → ℕ, ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℕ) (C : ℝ≥0)
      (s : ℕ → Set X), 0 < C → (∀ n, MeasurableSet (s n)) →
      (∀ n, ∀ᵐ x ∂μ, x ∈ s n → u n < f x) → ∫⁻ x, φ (f x / C) ∂μ < ∞ →
      ∀ᶠ n in atTop, μ (s n) ≤ 2⁻¹ ^ n := by
  have h : ∀ n : ℕ, ∃ v : ℕ, ∀ t : ℝ≥0, (v : ℝ≥0) ≤ t → 2 ^ n * 2 ^ n ≤ φ t := by
    intro n
    obtain ⟨t₀, ht₀⟩ := tendsto_atTop_atTop.1 hφ (2 ^ n * 2 ^ n)
    obtain ⟨v, hv⟩ := exists_nat_ge t₀
    exact ⟨v, fun t ht ↦ ht₀ t (hv.trans ht)⟩
  choose v hv using h
  refine ⟨fun n ↦ (n + 1) * v n, ?_⟩
  intro X _ μ f C s hC hs hsf hint
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hint.ne
  obtain ⟨m, hm⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop (max k m)] with n hn
  have hkn : k ≤ n := (le_max_left k m).trans hn
  have hmn : m ≤ n := (le_max_right k m).trans hn
  apply le_half_pow
  calc (2 : ℝ≥0∞) ^ n * 2 ^ n * μ (s n)
      = ∫⁻ x, (s n).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ n * 2 ^ n) x ∂μ :=
        (lintegral_indicator_const (hs n) _).symm
    _ ≤ ∫⁻ x, φ (f x / C) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hsf n] with x hx
        by_cases hxs : x ∈ s n
        · rw [indicator_of_mem hxs]
          have h2 : (n + 1) * v n < f x := hx hxs
          have h3 : (v n : ℝ≥0) ≤ f x / C := by
            rw [le_div_iff₀ hC]
            have h4 : C ≤ ((n + 1 : ℕ) : ℝ≥0) := hm.trans (by exact_mod_cast hmn.trans n.le_succ)
            calc (v n : ℝ≥0) * C ≤ v n * ((n + 1 : ℕ) : ℝ≥0) := by gcongr
              _ = (((n + 1) * v n : ℕ) : ℝ≥0) := by push_cast; ring
              _ ≤ f x := by exact_mod_cast h2.le
          exact_mod_cast hv n _ h3
        · rw [indicator_of_notMem hxs]
          simp
    _ ≤ k := hk.le
    _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) := by exact_mod_cast hkn.trans Nat.lt_two_pow_self.le
    _ = 2 ^ n := by simp

/-- The number of `n ≤ t` with `w n < t`. -/
noncomputable def rateOf (w : ℕ → ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (((Finset.range (⌊t⌋₊ + 1)).filter fun n ↦ (w n : ℝ≥0) < t).card : ℝ≥0)

theorem tendsto_rateOf (w : ℕ → ℕ) : Tendsto (rateOf w) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨m, hm⟩ := exists_nat_ge b
  have hM : ∀ n ∈ Finset.range m, w n < (Finset.range m).sup w + 1 :=
    fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup hn)
  generalize (Finset.range m).sup w + 1 = M at hM
  refine ⟨max (m : ℝ≥0) (M : ℝ≥0), fun t ht ↦ hm.trans ?_⟩
  have h1 : (m : ℝ≥0) ≤ t := (le_max_left _ _).trans ht
  have h2 : (M : ℝ≥0) ≤ t := (le_max_right _ _).trans ht
  have hsub : Finset.range m ⊆
      (Finset.range (⌊t⌋₊ + 1)).filter fun n ↦ (w n : ℝ≥0) < t := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · have h3 : m ≤ ⌊t⌋₊ := Nat.le_floor h1
      have h4 := Finset.mem_range.1 hn
      omega
    · exact lt_of_lt_of_le (by exact_mod_cast hM n hn) h2
  have h5 := Finset.card_le_card hsub
  rw [Finset.card_range] at h5
  unfold rateOf
  exact_mod_cast h5

/-- A series whose terms are at most `2⁻ⁿ` from some point on is finite. -/
theorem tsum_lt_top_of_tail {a : ℕ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞) (ha : ∀ n, a n ≤ M)
    (h : ∀ᶠ n in atTop, a n ≤ 2⁻¹ ^ n) : ∑' n, a n < ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hbound : ∀ n, a n ≤ 2⁻¹ ^ n * (2 ^ N * M + 1) := by
    intro n
    rcases le_or_gt N n with hn | hn
    · calc a n ≤ 2⁻¹ ^ n * 1 := by rw [mul_one]; exact hN n hn
        _ ≤ 2⁻¹ ^ n * (2 ^ N * M + 1) := by gcongr; exact le_add_self
    · calc a n ≤ M := ha n
        _ = 2⁻¹ ^ n * (2 ^ n * M) := by rw [← mul_assoc, half_pow_mul, one_mul]
        _ ≤ 2⁻¹ ^ n * (2 ^ N * M) :=
            mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_right₀ one_le_two hn.le) le_rfl)
        _ ≤ 2⁻¹ ^ n * (2 ^ N * M + 1) := by gcongr; exact le_self_add
  calc ∑' n, a n ≤ ∑' n : ℕ, 2⁻¹ ^ n * (2 ^ N * M + 1) := ENNReal.tsum_le_tsum hbound
    _ = 2 * (2 ^ N * M + 1) := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofNat_lt_top
          (ENNReal.add_lt_top.2 ⟨?_, ENNReal.one_lt_top⟩)
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) hM.lt_top

/-- **From a tail to a rate.**  The function `rateOf w` depends on `w` only. -/
theorem lintegral_rateOf_lt_top (w : ℕ → ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℕ)
    (h : ∀ᶠ n in atTop, μ {x | w n < f x} ≤ 2⁻¹ ^ n) :
    ∫⁻ x, rateOf w (f x / 1) ∂μ < ∞ := by
  let E : ℕ → Set X := fun n ↦ toMeasurable μ {x | w n < f x}
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_toMeasurable _ _
  have hpoint : ∀ x, (rateOf w (f x / 1) : ℝ≥0∞) ≤ ∑' n, (E n).indicator 1 x := by
    intro x
    rw [div_one]
    unfold rateOf
    refine le_trans ?_ (ENNReal.sum_le_tsum
      ((Finset.range (⌊(f x : ℝ≥0)⌋₊ + 1)).filter fun n ↦ (w n : ℝ≥0) < f x))
    rw [ENNReal.coe_natCast, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have h1 : w n < f x := by exact_mod_cast (Finset.mem_filter.1 hn).2
    have h2 : x ∈ E n := subset_toMeasurable μ _ h1
    rw [indicator_of_mem h2]
    simp
  calc ∫⁻ x, rateOf w (f x / 1) ∂μ ≤ ∫⁻ x, ∑' n, (E n).indicator 1 x ∂μ := lintegral_mono hpoint
    _ = ∑' n, ∫⁻ x, (E n).indicator 1 x ∂μ :=
        lintegral_tsum fun n ↦ (measurable_one.indicator (hE n)).aemeasurable
    _ = ∑' n, μ {x | w n < f x} := by
        refine tsum_congr fun n ↦ ?_
        rw [lintegral_indicator_one (hE n)]
        exact measure_toMeasurable _
    _ < ∞ := tsum_lt_top_of_tail (measure_ne_top μ univ) (fun _ ↦ measure_mono (subset_univ _)) h

end NoQuantitativeDye
