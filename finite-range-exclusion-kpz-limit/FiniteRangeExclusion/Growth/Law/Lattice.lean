/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Main
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.Compact

/-!
# The start runs through all even heights

The even heights in an interval are counted, so they spread the start as it is needed.  If first
moments are finite, a product of increasing test functions differs from the indicator of a start at
least `0` by something integrable, and the integral over the spread start is a sum over the even
heights.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Law

/-! ### Counting even heights -/

lemma lattice_apply (ε : ℝ) (w : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    lattice ε w s =
      ∑' k : ℤ, ENNReal.ofReal (ε * w (ε * (2 * k))) * s.indicator 1 (ε * (2 * (k : ℝ))) := by
  rw [lattice, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

instance sFinite_lattice (ε : ℝ) (w : ℝ → ℝ) : SFinite (lattice ε w) := by
  unfold lattice
  infer_instance

lemma lattice_Icc_le {ε : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} {W ρ : ℝ} (hρ : 0 ≤ ρ) (hW0 : 0 ≤ W)
    (hW : ∀ x ∈ Icc (-ρ) ρ, w x ≤ W) :
    lattice ε w (Icc (-ρ) ρ) ≤ ENNReal.ofReal ((ρ + ε) * W) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ρ / (2 * ε)⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) * (2 * ε) ≤ ρ := by
    rw [← le_div_iff₀ (by positivity), hn]
    exact Nat.floor_le (by positivity)
  have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  have hout : ∀ k ∉ Finset.Icc (-(n : ℤ)) n,
      ENNReal.ofReal (ε * w (ε * (2 * k))) *
        (Icc (-ρ) ρ).indicator 1 (ε * (2 * (k : ℝ))) = 0 := by
    intro k hk
    have hk' : ε * (2 * (k : ℝ)) ∉ Icc (-ρ) ρ := by
      intro hmem
      have h1 : |ε * (2 * (k : ℝ))| ≤ ρ := abs_le.2 hmem
      have h2 : |ε * (2 * (k : ℝ))| = |(k : ℝ)| * (2 * ε) := by
        rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring
      have h3 : (k.natAbs : ℝ) ≤ ρ / (2 * ε) := by
        rw [Nat.cast_natAbs, Int.cast_abs, le_div_iff₀ (by positivity), ← h2]
        exact h1
      have h4 : k.natAbs ≤ n := by
        rw [hn]
        exact Nat.le_floor h3
      exact hk (Finset.mem_Icc.2 (by omega))
    rw [indicator_of_notMem hk', mul_zero]
  rw [lattice_apply _ _ measurableSet_Icc, tsum_eq_sum hout]
  calc ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ENNReal.ofReal (ε * w (ε * (2 * k))) *
        (Icc (-ρ) ρ).indicator 1 (ε * (2 * (k : ℝ)))
      ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) n, ENNReal.ofReal (ε * W) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : ε * (2 * (k : ℝ)) ∈ Icc (-ρ) ρ
        · rw [indicator_of_mem hk, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hW _ hk) hε.le)
        · rw [indicator_of_notMem hk, mul_zero]
          exact zero_le
    _ = ENNReal.ofReal (((2 * n + 1 : ℕ) : ℝ) * (ε * W)) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((ρ + ε) * W) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ((2 * n + 1 : ℕ) : ℝ) * (ε * W) = (n * (2 * ε) + ε) * W := by
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) hW0

lemma le_lattice_Icc {ε : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} {m ρ : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m)
    (hw : ∀ x ∈ Icc (-ρ) ρ, m ≤ w x) :
    ENNReal.ofReal (ρ / 2 * m) ≤ lattice ε w (Icc (-ρ) ρ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ρ / (2 * ε)⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) * (2 * ε) ≤ ρ := by
    rw [← le_div_iff₀ (by positivity), hn]
    exact Nat.floor_le (by positivity)
  have hn2 : ρ < ((n : ℝ) + 1) * (2 * ε) := by
    rw [← div_lt_iff₀ (by positivity), hn]
    exact Nat.lt_floor_add_one _
  rw [lattice_apply _ _ measurableSet_Icc]
  calc ENNReal.ofReal (ρ / 2 * m)
      ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (ε * m)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ((n + 1 : ℕ) : ℝ) * (ε * m) = (((n : ℝ) + 1) * (2 * ε)) / 2 * m := by
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) hm
    _ = ∑ _k ∈ (Finset.range (n + 1)).map (Nat.castEmbedding (R := ℤ)),
          ENNReal.ofReal (ε * m) := by
        rw [Finset.sum_const, Finset.card_map, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑ k ∈ (Finset.range (n + 1)).map (Nat.castEmbedding (R := ℤ)),
          ENNReal.ofReal (ε * w (ε * (2 * k))) *
            (Icc (-ρ) ρ).indicator 1 (ε * (2 * (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
        have hi' : (i : ℝ) ≤ n := by
          exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hmem : ε * (2 * (((Nat.castEmbedding (R := ℤ)) i : ℤ) : ℝ)) ∈ Icc (-ρ) ρ := by
          have e : ε * (2 * (((Nat.castEmbedding (R := ℤ)) i : ℤ) : ℝ)) = i * (2 * ε) := by
            change ε * (2 * (((i : ℕ) : ℤ) : ℝ)) = _
            rw [Int.cast_natCast]
            ring
          rw [e]
          have h1 : (i : ℝ) * (2 * ε) ≤ n * (2 * ε) :=
            mul_le_mul_of_nonneg_right hi' (by positivity)
          have h2 : (0 : ℝ) ≤ i * (2 * ε) := by positivity
          exact ⟨by linarith, by linarith⟩
        rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw _ hmem) hε.le)
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- See `LatticeSpreads`. -/
theorem latticeSpreads : LatticeSpreads := by
  intro Θ l ε w hε hw hw0
  have bound : ∀ ρ : ℝ, 0 ≤ ρ → ∀ T, 0 < ε T → lattice (ε T) w (Icc (-ρ) ρ) < ∞ := by
    intro ρ hρ T hT
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -ρ) (b := ρ)).exists_bound_of_continuousOn
      hw.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith, hρ⟩)
    exact (lattice_Icc_le hT hρ hC0 fun x hx ↦ (le_abs_self _).trans (hC x hx)).trans_lt
      ENNReal.ofReal_lt_top
  constructor
  · filter_upwards [hε] with T hT
    refine ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩⟩
    refine (measure_mono fun y hy ↦ ?_).trans_lt (bound (|x| + 1) (by positivity) T hT)
    have h1 : |y - x| ≤ 1 := by
      rw [← Real.dist_eq]
      exact mem_closedBall.1 hy
    have h2 := abs_le.1 h1
    have h3 := neg_abs_le x
    have h4 := le_abs_self x
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · intro r hr
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -r) (b := r)).exists_isMinOn
      ⟨0, by linarith, hr.le⟩ hw.continuousOn
    refine ⟨r / 2 * w x, mul_pos (by positivity) (hw0 x), ?_⟩
    filter_upwards [hε] with T hT
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (bound r hr.le T hT).ne]
    exact le_lattice_Icc hT hr (hw0 x).le fun y hy ↦ isMinOn_iff.1 hx y hy

/-! ### Integrals over the spread start -/

variable {Θ J S : Type} [Fintype J] [Fintype S]

lemma measurable_shift : Measurable fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i := by
  have hc : Continuous fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i := by fun_prop
  exact hc.measurable

/-- A function is integrable over the spread start if its integrals over the height of the start
have an integrable bound. -/
lemma integrable_spread {ν : Measure ℝ} [SFinite ν] {P : Measure (J × S → ℝ)} [SFinite P]
    {φ : (J × S → ℝ) → ℝ} (hφ : Measurable φ) {H : (J × S → ℝ) → ℝ} (hH : Integrable H P)
    (h : ∀ᵐ z ∂P, ∫⁻ u, ‖φ fun i ↦ u + z i‖ₑ ∂ν ≤ ENNReal.ofReal (H z)) :
    Integrable φ (spread ν P) := by
  unfold spread
  rw [integrable_map_measure hφ.aestronglyMeasurable measurable_shift.aemeasurable]
  have hm : Measurable (φ ∘ fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i) := hφ.comp measurable_shift
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ q, ‖(φ ∘ fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i) q‖ₑ ∂(ν.prod P) < ∞
  rw [lintegral_prod_symm _ hm.enorm.aemeasurable]
  exact (lintegral_mono_ae h).trans_lt hH.lintegral_lt_top

/-- The integral over the spread start, first over its height. -/
lemma integral_spread_eq {ν : Measure ℝ} [SFinite ν] {P : Measure (J × S → ℝ)} [SFinite P]
    {φ : (J × S → ℝ) → ℝ} (hφ : Integrable φ (spread ν P)) :
    (∀ᵐ z ∂P, Integrable (fun u ↦ φ fun i ↦ u + z i) ν) ∧
      ∫ z, φ z ∂spread ν P = ∫ z, ∫ u, φ (fun i ↦ u + z i) ∂ν ∂P := by
  have h1 : Integrable (φ ∘ fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i) (ν.prod P) :=
    (integrable_map_measure hφ.aestronglyMeasurable measurable_shift.aemeasurable).1 hφ
  refine ⟨h1.prod_left_ae, ?_⟩
  calc ∫ z, φ z ∂spread ν P
      = ∫ q, (φ ∘ fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i) q ∂(ν.prod P) :=
        integral_map measurable_shift.aemeasurable hφ.aestronglyMeasurable
    _ = _ := integral_prod_symm _ h1

lemma integral_lattice {ε : ℝ} (hε : 0 ≤ ε) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) {g : ℝ → ℝ}
    (hg : Integrable g (lattice ε w)) :
    ∫ u, g u ∂lattice ε w = ε * ∑' k : ℤ, w (ε * (2 * k)) * g (ε * (2 * k)) := by
  rw [← tsum_mul_left]
  unfold lattice at hg ⊢
  rw [integral_sum_measure hg]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal
    (mul_nonneg hε (hw _)), mul_assoc]

/-! ### Products of increasing test functions -/

/-- A product of increasing test functions minus the indicator of a start at least `0`. -/
noncomputable def centred (F : J → (S → ℝ) → ℝ) (i₀ : J × S) (z : J × S → ℝ) : ℝ :=
  several F z - (Ici (0 : ℝ)).indicator 1 (z i₀)

lemma measurable_centred {F : J → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) (i₀ : J × S) :
    Measurable (centred F i₀) := by
  have h1 : Continuous (several F) := continuous_several fun j ↦ by
    obtain ⟨L, hL⟩ := (hF j).lipschitz
    exact hL.continuous
  exact h1.measurable.sub
    ((measurable_one.indicator measurableSet_Ici).comp (measurable_pi_apply i₀))

lemma abs_centred_le {F : J → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) (i₀ : J × S)
    (z : J × S → ℝ) : |centred F i₀ z| ≤ 1 := by
  have h1 : 0 ≤ several F z := Finset.prod_nonneg fun j _ ↦ (hF j).nonneg _
  have h2 : several F z ≤ 1 :=
    Finset.prod_le_one (fun j _ ↦ (hF j).nonneg _) fun j _ ↦ (hF j).le_one _
  have h3 : (0 : ℝ) ≤ (Ici (0 : ℝ)).indicator 1 (z i₀) :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h4 : (Ici (0 : ℝ)).indicator 1 (z i₀) ≤ (1 : ℝ) :=
    indicator_le_self' (fun _ _ ↦ zero_le_one) _
  unfold centred
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Far up and far down the product of test functions equals the indicator. -/
lemma exists_centred_eq_zero {F : J → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) (i₀ : J × S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : J × S → ℝ) (u : ℝ), z i₀ = 0 → K + ‖z‖ < |u| →
      centred F i₀ (fun i ↦ u + z i) = 0 := by
  choose K hK1 hK0 using fun j ↦ (hF j).ends
  refine ⟨∑ j, |K j|, Finset.sum_nonneg fun j _ ↦ abs_nonneg _, fun z u hz hu ↦ ?_⟩
  have hK : ∀ j, K j ≤ ∑ j, |K j| := fun j ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |K j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
  have hK' : 0 ≤ ∑ j, |K j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hz' : ∀ i, |z i| ≤ ‖z‖ := fun i ↦ norm_le_pi_norm z i
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  change several F (fun i ↦ u + z i) - (Ici (0 : ℝ)).indicator 1 (u + z i₀) = 0
  rw [hz, add_zero]
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu
    have h1 : several F (fun i ↦ u + z i) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ hK1 j _ fun s ↦ ?_
      change K j ≤ u + z (j, s)
      linarith [hK j, (abs_le.1 (hz' (j, s))).1]
    rw [h1, indicator_of_mem (mem_Ici.2 h), Pi.one_apply, sub_self]
  · rw [abs_of_neg h] at hu
    have h1 : several F (fun i ↦ u + z i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀.1) (hK0 i₀.1 _ fun s ↦ ?_)
      change u + z (i₀.1, s) ≤ -K i₀.1
      linarith [hK i₀.1, (abs_le.1 (hz' (i₀.1, s))).2]
    rw [h1, indicator_of_notMem (fun hmem ↦ absurd (mem_Ici.1 hmem) (not_le.2 h)), sub_self]

lemma integrable_centred {F : J → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) {i₀ : J × S} {ε : ℝ}
    (hε : 0 < ε) {P : Measure (J × S → ℝ)} [IsProbabilityMeasure P] (h0 : ∀ᵐ z ∂P, z i₀ = 0)
    (hP : Integrable (fun z ↦ ‖z‖) P) :
    Integrable (centred F i₀) (spread (lattice ε fun _ ↦ 1) P) := by
  obtain ⟨K, hK, hzero⟩ := exists_centred_eq_zero hF i₀
  have hH : Integrable (fun z : J × S → ℝ ↦ (K + ‖z‖ + ε) * 1) P :=
    (((integrable_const K).add hP).add (integrable_const ε)).mul_const 1
  refine integrable_spread (measurable_centred hF i₀) hH (h0.mono fun z hz ↦ ?_)
  have hρ : 0 ≤ K + ‖z‖ := by positivity
  calc ∫⁻ u, ‖centred F i₀ fun i ↦ u + z i‖ₑ ∂lattice ε (fun _ ↦ 1)
      ≤ ∫⁻ u, (Icc (-(K + ‖z‖)) (K + ‖z‖)).indicator 1 u ∂lattice ε (fun _ ↦ 1) := by
        refine lintegral_mono fun u ↦ ?_
        by_cases hu : u ∈ Icc (-(K + ‖z‖)) (K + ‖z‖)
        · change ‖centred F i₀ fun i ↦ u + z i‖ₑ ≤ _
          rw [indicator_of_mem hu, Pi.one_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (abs_centred_le hF i₀ _)
        · change ‖centred F i₀ fun i ↦ u + z i‖ₑ ≤ _
          rw [hzero z u hz (not_le.1 fun h ↦ hu (abs_le.1 h)), enorm_zero]
          exact zero_le
    _ = lattice ε (fun _ ↦ 1) (Icc (-(K + ‖z‖)) (K + ‖z‖)) :=
        lintegral_indicator_one measurableSet_Icc
    _ ≤ ENNReal.ofReal ((K + ‖z‖ + ε) * 1) :=
        lattice_Icc_le hε hρ zero_le_one fun _ _ ↦ le_rfl

/-- The integral over the spread start is the mean of the sum over the even heights. -/
lemma integral_centred {F : J → (S → ℝ) → ℝ} (hF : ∀ j, IsTest (F j)) {i₀ : J × S} {ε : ℝ}
    (hε : 0 < ε) {P : Measure (J × S → ℝ)} [IsProbabilityMeasure P] (h0 : ∀ᵐ z ∂P, z i₀ = 0)
    (hP : Integrable (fun z ↦ ‖z‖) P) :
    ∫ z, centred F i₀ z ∂spread (lattice ε fun _ ↦ 1) P = ∫ z, latticeSum F ε z ∂P := by
  obtain ⟨h1, h2⟩ := integral_spread_eq (integrable_centred hF hε h0 hP)
  rw [h2]
  refine integral_congr_ae ?_
  filter_upwards [h1, h0] with z hz hz0
  rw [integral_lattice hε.le (fun _ ↦ zero_le_one) hz, latticeSum]
  congr 1
  refine tsum_congr fun u ↦ ?_
  rw [one_mul]
  change several F (fun i ↦ ε * (2 * (u : ℝ)) + z i) -
    (Ici (0 : ℝ)).indicator 1 (ε * (2 * (u : ℝ)) + z i₀) = _
  rw [hz0, add_zero]
  congr 1
  by_cases hu : 0 ≤ u
  · have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
    rw [if_pos hu, indicator_of_mem (mem_Ici.2 (by positivity)), Pi.one_apply]
  · have hu' : (u : ℝ) < 0 := by exact_mod_cast not_le.1 hu
    have h3 : ε * (2 * (u : ℝ)) < 0 := mul_neg_of_pos_of_neg hε (by linarith)
    rw [if_neg hu, indicator_of_notMem fun hmem ↦ absurd (mem_Ici.1 hmem) (not_le.2 h3)]

/-- See `LawFromLattice`. -/
theorem lawFromLattice : LawFromLattice := by
  intro Θ J S _ _ l ε P P' Q j₀ s₀ hε h0 hmom h hP'
  refine lawFromTests (𝒞 := tests S) (a := fun _ z ↦ (Ici (0 : ℝ)).indicator 1 (z (j₀, s₀)))
    (latticeSpreads hε continuous_const fun _ ↦ one_pos) h0 (Or.inl subset_rfl) ?_ hP'
  intro F hF
  constructor
  · filter_upwards [hε, h0, hmom] with T h1 h2 h3
    exact ⟨integrable_centred hF h1 h2.1 h3.1, integrable_centred hF h1 h2.2 h3.2⟩
  · refine (h F hF).congr' ?_
    filter_upwards [hε, h0, hmom] with T h1 h2 h3
    rw [← integral_centred hF h1 h2.1 h3.1, ← integral_centred hF h1 h2.2 h3.2]
    rfl

end FiniteRangeExclusion.Growth.Law
