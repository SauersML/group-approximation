/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Integrable.LrNorm
public import HyperbolicLatticeCouplings.Taut.Integrable.Sections
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Tails and moments

* `integral_min_rpow_le`: a bound for `∫ min (f / lam) 1 ^ r` by the measures of the sets `s j < f`
  for an increasing sequence of levels `s j`.
* `integrable_rpow_of_tail`: a geometric bound for the measures of the sets `M * L ^ j < f` gives a
  finite moment.
* `IsNearlyFixed`: the conclusion of `NearlyFixedStatement` for one cocycle.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open HyperbolicLatticeCouplings.Lib.WordMetric
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

/-! ## Layers -/

open Classical in
/-- The indicator of `a < b`. -/
noncomputable def above (a b : ℝ) : ℝ := if a < b then 1 else 0

theorem above_of_lt {a b : ℝ} (h : a < b) : above a b = 1 := ite_eq_left h

theorem above_of_le {a b : ℝ} (h : b ≤ a) : above a b = 0 := ite_eq_right (not_lt.2 h)

theorem above_nonneg (a b : ℝ) : 0 ≤ above a b := by
  unfold above
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem div_rpow_le_layers {s : ℕ → ℝ} (hs : ∀ j, 0 ≤ s j) {lam r t : ℝ} (hl : 0 < lam)
    (hr : 0 ≤ r) (ht0 : 0 ≤ t) (k : ℕ) (ht : t ≤ s k) :
    (t / lam) ^ r ≤ (s 0 / lam) ^ r +
      ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * above (s j) t := by
  have hpos : ∀ j, 0 ≤ (s j / lam) ^ r := fun j => Real.rpow_nonneg (div_nonneg (hs j) hl.le) r
  have hsum : ∀ k, 0 ≤ ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * above (s j) t := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hpos _) (above_nonneg _ _)
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    exact Real.rpow_le_rpow (div_nonneg ht0 hl.le) (div_le_div_of_nonneg_right ht hl.le) hr
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : t ≤ s k
    · have h1 := ih h
      have h2 := mul_nonneg (hpos (k + 1)) (above_nonneg (s k) t)
      linarith
    · rw [above_of_lt (not_le.1 h), mul_one]
      have h1 : (t / lam) ^ r ≤ (s (k + 1) / lam) ^ r :=
        Real.rpow_le_rpow (div_nonneg ht0 hl.le) (div_le_div_of_nonneg_right ht hl.le) hr
      have h2 := hpos 0
      have h3 := hsum k
      linarith

theorem min_rpow_le_layers {s : ℕ → ℝ} (hs : ∀ j, 0 ≤ s j) {lam r t : ℝ} (hl : 0 < lam)
    (hr : 0 ≤ r) (ht0 : 0 ≤ t) (k : ℕ) :
    min (t / lam) 1 ^ r ≤ (s 0 / lam) ^ r +
      ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * above (s j) t + above (s k) t := by
  have h0 : 0 ≤ min (t / lam) 1 := le_min (div_nonneg ht0 hl.le) zero_le_one
  have hpos : ∀ j, 0 ≤ (s j / lam) ^ r := fun j => Real.rpow_nonneg (div_nonneg (hs j) hl.le) r
  by_cases h : t ≤ s k
  · have h1 := div_rpow_le_layers hs hl hr ht0 k h
    have h2 : min (t / lam) 1 ^ r ≤ (t / lam) ^ r := Real.rpow_le_rpow h0 (min_le_left _ _) hr
    have h3 := above_nonneg (s k) t
    linarith
  · rw [above_of_lt (not_le.1 h)]
    have h1 : min (t / lam) 1 ^ r ≤ 1 := Real.rpow_le_one h0 (min_le_right _ _) hr
    have h2 : 0 ≤ ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * above (s j) t :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hpos _) (above_nonneg _ _)
    have h3 := hpos 0
    linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem isBdd_above {f : X → ℝ} (hf : Measurable f) (a : ℝ) : IsBdd fun x => above a (f x) := by
  classical
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hf) measurable_const
    measurable_const, 1, fun x => ?_⟩
  rw [abs_of_nonneg (above_nonneg _ _)]
  unfold above
  split_ifs
  · exact le_rfl
  · exact zero_le_one

omit [IsProbabilityMeasure μ] in
theorem integral_above {f : X → ℝ} (hf : Measurable f) (a : ℝ) :
    ∫ x, above a (f x) ∂μ = μ.real {x | a < f x} := by
  have h1 : (fun x => above a (f x)) = {x | a < f x}.indicator fun _ => (1 : ℝ) := by
    funext x
    by_cases h : a < f x
    · rw [above_of_lt h, Set.indicator_of_mem (show x ∈ {x | a < f x} from h)]
    · rw [above_of_le (not_lt.1 h), Set.indicator_of_notMem (show x ∉ {x | a < f x} from h)]
  rw [h1, integral_indicator (measurableSet_lt measurable_const hf), setIntegral_const,
    smul_eq_mul, mul_one]

/-- The integral of `min (f / lam) 1 ^ r` against the tails of `f`. -/
theorem integral_min_rpow_le {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {s : ℕ → ℝ}
    (hs : ∀ j, 0 ≤ s j) {lam r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) (k : ℕ) :
    ∫ x, min (f x / lam) 1 ^ r ∂μ ≤ (s 0 / lam) ^ r +
      ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * μ.real {x | s j < f x} +
        μ.real {x | s k < f x} := by
  have b1 : ∀ j, IsBdd fun x => (s (j + 1) / lam) ^ r * above (s j) (f x) := fun j =>
    (isBdd_above hf _).const_mul _
  have b2 : IsBdd fun x => ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * above (s j) (f x) :=
    IsBdd.sum _ fun j _ => b1 j
  have b3 : IsBdd fun _ : X => (s 0 / lam) ^ r := IsBdd.const _
  have b4 := isBdd_above hf (s k)
  have h1 : ∫ x, min (f x / lam) 1 ^ r ∂μ ≤ ∫ x, ((s 0 / lam) ^ r +
      ∑ j ∈ Finset.range k, (s (j + 1) / lam) ^ r * above (s j) (f x) + above (s k) (f x)) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all μ fun x => ?_) (((b3.add b2).add b4).integrable μ)
      (ae_of_all μ fun x => min_rpow_le_layers hs hl hr (hf0 x) k)
    exact Real.rpow_nonneg (le_min (div_nonneg (hf0 x) hl.le) zero_le_one) r
  refine h1.trans (le_of_eq ?_)
  rw [integral_add ((b3.add b2).integrable μ) (b4.integrable μ),
    integral_add (b3.integrable μ) (b2.integrable μ),
    integral_finsetSum _ fun j _ => (b1 j).integrable μ, integral_above hf]
  simp only [integral_const_mul, integral_above hf, integral_const, probReal_univ, one_smul]

/-! ## Moments -/

theorem ofReal_rpow_le_tsum {M L q t : ℝ} (hM : 0 < M) (hL : 1 < L) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ENNReal.ofReal (t ^ q) ≤ ENNReal.ofReal (M ^ q) +
      ∑' j : ℕ, ENNReal.ofReal ((M * L ^ (j + 1)) ^ q * above (M * L ^ j) t) := by
  have hL0 : 0 < L := lt_trans one_pos hL
  have hs : ∀ j : ℕ, 0 ≤ M * L ^ j := fun j => by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, t ≤ M * L ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / M) hL
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hM] at hk
    linarith
  have h1 := div_rpow_le_layers (s := fun j => M * L ^ j) hs one_pos hq ht k hk
  simp only [div_one, pow_zero, mul_one] at h1
  have h2 : ∀ j, 0 ≤ (M * L ^ (j + 1)) ^ q * above (M * L ^ j) t := fun j =>
    mul_nonneg (Real.rpow_nonneg (hs _) q) (above_nonneg _ _)
  calc ENNReal.ofReal (t ^ q) ≤ ENNReal.ofReal (M ^ q + ∑ j ∈ Finset.range k,
        (M * L ^ (j + 1)) ^ q * above (M * L ^ j) t) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (M ^ q) + ∑ j ∈ Finset.range k,
        ENNReal.ofReal ((M * L ^ (j + 1)) ^ q * above (M * L ^ j) t) := by
        rw [ENNReal.ofReal_add (Real.rpow_nonneg hM.le q) (Finset.sum_nonneg fun j _ => h2 j),
          ENNReal.ofReal_sum_of_nonneg fun j _ => h2 j]
    _ ≤ _ := add_le_add le_rfl (ENNReal.sum_le_tsum _)

/-- A geometric tail gives a finite moment. -/
theorem integrable_rpow_of_tail {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {M L q A θ : ℝ} (hM : 0 < M) (hL : 1 < L) (hq : 0 ≤ q) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (hLθ : L ^ q * θ < 1) (htail : ∀ j : ℕ, μ.real {x | M * L ^ j < f x} ≤ A * θ ^ j) :
    Integrable (fun x => f x ^ q) μ := by
  have hL0 : 0 < L := lt_trans one_pos hL
  have hm : Measurable fun x => f x ^ q := hf.pow_const q
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun x => Real.rpow_nonneg (hf0 x) q)]
  have hρ0 : 0 ≤ L ^ q * θ := mul_nonneg (Real.rpow_nonneg hL0.le q) hθ
  have hterm : ∀ j : ℕ,
      ∫⁻ x, ENNReal.ofReal ((M * L ^ (j + 1)) ^ q * above (M * L ^ j) (f x)) ∂μ ≤
        ENNReal.ofReal (M ^ q * L ^ q * A * (L ^ q * θ) ^ j) := by
    intro j
    have b := (isBdd_above hf (M * L ^ j)).const_mul ((M * L ^ (j + 1)) ^ q)
    have hpos : 0 ≤ (M * L ^ (j + 1)) ^ q := Real.rpow_nonneg (by positivity) q
    rw [← ofReal_integral_eq_lintegral_ofReal (b.integrable μ)
      (ae_of_all μ fun x => mul_nonneg hpos (above_nonneg _ _)), integral_const_mul,
      integral_above hf]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (htail j) hpos).trans
      (le_of_eq ?_))
    have h1 : (L ^ (j + 1) : ℝ) ^ q = L ^ q * (L ^ q) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm, Real.rpow_mul hL0.le,
        Real.rpow_natCast, pow_succ, mul_comm]
    rw [Real.mul_rpow hM.le (by positivity), h1, mul_pow]
    ring
  calc ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (M ^ q) +
          ∑' j : ℕ, ENNReal.ofReal ((M * L ^ (j + 1)) ^ q * above (M * L ^ j) (f x))) ∂μ :=
        lintegral_mono fun x => ofReal_rpow_le_tsum hM hL hq (hf0 x)
    _ = ENNReal.ofReal (M ^ q) + ∑' j : ℕ,
          ∫⁻ x, ENNReal.ofReal ((M * L ^ (j + 1)) ^ q * above (M * L ^ j) (f x)) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun j =>
            ((isBdd_above hf _).const_mul _).measurable.ennreal_ofReal.aemeasurable]
    _ ≤ ENNReal.ofReal (M ^ q) +
          ∑' j : ℕ, ENNReal.ofReal (M ^ q * L ^ q * A * (L ^ q * θ) ^ j) :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)
    _ < ∞ := by
        have hsum : Summable fun j : ℕ => M ^ q * L ^ q * A * (L ^ q * θ) ^ j :=
          (summable_geometric_of_lt_one hρ0 hLθ).mul_left _
        have h0 : ∀ j : ℕ, 0 ≤ M ^ q * L ^ q * A * (L ^ q * θ) ^ j := fun j => by positivity
        rw [← ENNReal.ofReal_tsum_of_nonneg h0 hsum]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-! ## The conclusion of `NearlyFixedStatement` for one cocycle -/

section

variable {G H : Type*} [Group G] [MulAction G X] [Group H]

/-- Maps that are moved little outside of a small set are close to maps that are moved much less. -/
def IsNearlyFixed (μ : Measure X) (S : Finset G) (T : Set H) (c : G → X → H) (r : ℝ) : Prop :=
  ∀ B : ℝ, ∃ C₀ : ℝ, ∀ τ : ℝ, 0 < τ → ∃ κ : ℝ, 0 < κ ∧
    ∀ (z : X → H) (lam ε : ℝ), HasLevels z → 0 < lam → 0 < ε → ε ≤ κ → lam⁻¹ ≤ κ →
      ∫ x, min (disp S T c z x / lam) 1 ^ r ∂μ ≤ B * ε →
      (lam ^ r)⁻¹ * μ.real {x | 1 ≤ disp S T c z x} ≤ κ * ε →
      ∃ o : X → H, HasLevels o ∧ μ.real {x | τ * lam < disp S T c o x} ≤ τ * ε ∧
        μ.real {x | lam / 16 < wordDist T (z x) (o x)} ≤ C₀ * ε

end

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
