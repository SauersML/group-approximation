/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Flow
public import FiniteRangeExclusion.Growth.Line.Powers

/-!
# The balance of finitely many clocks

Independent Poisson clocks ring at the rates of a rule `R`, and the front makes the move of every ring of
the clocks in a finite set `A`.  Let `G` be a bounded function of the front, and let `W` be a bounded
function of the clocks that does not depend on the rings after the time `s`.  Then

`E [(G (Y t) - G (Y s) - ∫ r in s..t, ∑ j ∈ A, part R j G (Y r)) * W] = 0`   (`IsState.martingale`).

The change of `G (Y ·)` is the sum of its jumps.  Neither `W` nor the front just before a ring depends
on this ring, so Mecke's formula replaces the sum over the rings by an integral over all times.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Line

variable {E : Type*} [DecidableEq E] {ν : E → Measure ℝ} [∀ e, IsFiniteMeasure (ν e)]

/-! ### Almost surely no two rings at once -/

theorem ae_ne (hν : ∀ e t, ν e {t} = 0) (e : E) (t : ℝ) : ∀ᵐ ω ∂field ν, ∀ i, (ω e).2 i ≠ t := by
  refine ae_forall_ring ν e (Q := fun s _ ↦ s ≠ t) ?_ ?_
  · exact (measurableSet_eq_fun measurable_fst measurable_const).compl
  · have h1 : ∀ᵐ s ∂ν e, s ≠ t :=
      ae_iff.2 (measure_mono_null (fun s hs ↦ not_not.1 hs) (hν e t))
    exact h1.mono fun s hs ↦ Eventually.of_forall fun _ ↦ hs

theorem ae_simple [Countable E] (hν : ∀ e t, ν e {t} = 0) : ∀ᵐ ω ∂field ν, Simple ω := by
  have h1 : ∀ e e', ∀ᵐ ω ∂field ν, ∀ i, ¬ ∃ v, Rung (drop ω e i) e' v ∧ (ω e).2 i = v := by
    intro e e'
    refine ae_forall_ring ν e (Q := fun t ω ↦ ¬ ∃ v, Rung ω e' v ∧ t = v) ?_ ?_
    · exact (measurableSet_exists_rung e' (Q := fun t v ↦ t = v)
        (measurableSet_eq_fun measurable_fst measurable_snd)).compl
    · refine Eventually.of_forall fun t ↦ (ae_ne hν e' t).mono fun ω h ↦ ?_
      rintro ⟨v, ⟨j, hj⟩, hv⟩
      exact h j (hj.trans hv.symm)
  filter_upwards [ae_all_iff.2 fun e ↦ ae_all_iff.2 fun e' ↦ h1 e e'] with ω h
  refine ⟨fun e i j hij ↦ ?_, fun e e' v hv hv' ↦ ?_⟩
  · by_contra hne
    refine h e e i ⟨_, ?_, hij⟩
    unfold Rung drop
    rw [Function.update_self]
    exact exists_dropRing_of_ne (Ne.symm hne)
  · by_contra hne
    obtain ⟨i, hi⟩ := hv
    refine h e e' i ⟨v, ?_, hi⟩
    unfold Rung drop
    rw [Function.update_of_ne (Ne.symm hne)]
    exact hv'

/-! ### The jumps and their means -/

variable {mv : E → Front → Front} {h₀ : Front} {Λ : Finset E}
  {Y : ℝ × Bool → (E → Reading) → Front} {G : Front → ℝ} {W : (E → Reading) → ℝ} {B C : ℝ}

/-- What a ring of the clock `e` at time `v` adds to `G`, times the factor `W`. -/
def gain (mv : E → Front → Front) (Y : ℝ × Bool → (E → Reading) → Front) (G : Front → ℝ)
    (W : (E → Reading) → ℝ) (b : Bool) (e : E) (v : ℝ) (ω : E → Reading) : ℝ :=
  (G (mv e (Y (v, b) ω)) - G (Y (v, b) ω)) * W ω

omit [DecidableEq E] in
theorem measurable_gain (hY : IsState mv h₀ Λ Y) (hmv : ∀ e, Measurable (mv e)) (hG : Measurable G)
    (hW : Measurable W) (b : Bool) (e : E) :
    Measurable (Function.uncurry (gain mv Y G W b e)) := by
  have h1 : Measurable fun z : ℝ × (E → Reading) ↦ Y (z.1, b) z.2 :=
    hY.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact ((hG.comp ((hmv e).comp h1)).sub (hG.comp h1)).mul (hW.comp measurable_snd)

omit [DecidableEq E] in
theorem abs_gain_le (hB : ∀ h, |G h| ≤ B) (hC : ∀ ω, |W ω| ≤ C) (b : Bool) (e : E) (v : ℝ)
    (ω : E → Reading) : |gain mv Y G W b e v ω| ≤ (B + B) * C := by
  have h1 : |G (mv e (Y (v, b) ω)) - G (Y (v, b) ω)| ≤ B + B :=
    (Rings.abs_sub_le_add _ _).trans (add_le_add (hB _) (hB _))
  rw [gain, abs_mul]
  exact mul_le_mul h1 (hC ω) (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The mean of the gain at a fixed time. -/
noncomputable def meanGain (ν : E → Measure ℝ) (mv : E → Front → Front)
    (Y : ℝ × Bool → (E → Reading) → Front) (G : Front → ℝ) (W : (E → Reading) → ℝ) (e : E) (v : ℝ) :
    ℝ :=
  ∫ ω, gain mv Y G W true e v ω ∂field ν

omit [DecidableEq E] in
theorem measurable_meanGain (hY : IsState mv h₀ Λ Y) (hmv : ∀ e, Measurable (mv e))
    (hG : Measurable G) (hW : Measurable W) (e : E) : Measurable (meanGain ν mv Y G W e) :=
  (measurable_gain hY hmv hG hW true e).stronglyMeasurable.integral_prod_right'.measurable

omit [DecidableEq E] in
theorem abs_meanGain_le (hB : ∀ h, |G h| ≤ B) (hC : ∀ ω, |W ω| ≤ C) (e : E) (v : ℝ) :
    |meanGain ν mv Y G W e v| ≤ (B + B) * C := by
  have h1 : ∀ ω, ‖gain mv Y G W true e v ω‖ ≤ (B + B) * C := fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_gain_le hB hC true e v ω
  have h2 := norm_integral_le_of_norm_le_const (μ := field ν) (Eventually.of_forall h1)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
  exact h2

/-- **The balance**: the mean change of `G` is the sum of the mean gains of the clocks. -/
theorem IsState.balance [Countable E] (hν : ∀ e t, ν e {t} = 0) (hY : IsState mv h₀ Λ Y)
    (hmv : ∀ e, Measurable (mv e)) (hG : Measurable G) (hB : ∀ h, |G h| ≤ B) (hW : Measurable W)
    (hC : ∀ ω, |W ω| ≤ C) {s t : ℝ} (hst : s ≤ t)
    (hW' : ∀ ω, Simple ω → ∀ e i, s < (ω e).2 i → W (Line.drop ω e i) = W ω) :
    ∫ ω, (G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω ∂field ν =
      ∑ e ∈ Λ, ∫ v, (Ioc s t).indicator (meanGain ν mv Y G W e) v ∂ν e := by
  -- the gain at the rings between `s` and `t`
  have h1 : ∀ e, Measurable (Function.uncurry fun (v : ℝ) (ω : E → Reading) ↦
      (Ioc s t).indicator (fun v ↦ gain mv Y G W false e v ω) v) := fun e ↦ by
    have h2 : (Function.uncurry fun (v : ℝ) (ω : E → Reading) ↦
        (Ioc s t).indicator (fun v ↦ gain mv Y G W false e v ω) v) =
        (Prod.fst ⁻¹' Ioc s t).indicator (Function.uncurry (gain mv Y G W false e)) := by
      funext z
      change (Ioc s t).indicator (fun v ↦ gain mv Y G W false e v z.2) z.1 = _
      by_cases hz : z.1 ∈ Ioc s t
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc s t from hz)]
        rfl
      · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc s t from hz)]
    rw [h2]
    exact (measurable_gain hY hmv hG hW false e).indicator (measurable_fst measurableSet_Ioc)
  have h3 : ∀ e v ω, |(Ioc s t).indicator (fun v ↦ gain mv Y G W false e v ω) v| ≤ (B + B) * C := by
    intro e v ω
    have h4 := abs_gain_le (mv := mv) (Y := Y) hB hC false e v ω
    by_cases hz : v ∈ Ioc s t
    · rwa [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, abs_zero]
      exact (abs_nonneg _).trans h4
  have h5 : ∀ᵐ ω ∂field ν, (G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω =
      ∑ e ∈ Λ, ∑ i, (Ioc s t).indicator
        (fun v ↦ gain mv Y G W false e v (Line.drop ω e i)) ((ω e).2 i) := by
    filter_upwards [ae_simple hν] with ω hω
    rw [hY.telescope hω G (s, true) (t, true)
      fun v h ↦ before_true.2 ((before_true.1 h).trans hst), Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (ω e).2 i ∈ Ioc s t
    · have h6 : Before (t, true) ((ω e).2 i) ∧ ¬ Before (s, true) ((ω e).2 i) :=
        ⟨before_true.2 h.2, fun h' ↦ not_le_of_gt h.1 (before_true.1 h')⟩
      have h7 : ¬ Before ((ω e).2 i, false) ((ω e).2 i) := fun h' ↦
        lt_irrefl _ (before_false.1 h')
      rw [if_pos h6, indicator_of_mem h, gain, hY.drop hω h7, hW' ω hω e i h.1]
    · have h6 : ¬ (Before (t, true) ((ω e).2 i) ∧ ¬ Before (s, true) ((ω e).2 i)) := fun h' ↦
        h ⟨lt_of_not_ge fun h7 ↦ h'.2 (before_true.2 h7), before_true.1 h'.1⟩
      rw [if_neg h6, indicator_of_notMem h, zero_mul]
  -- at a fixed time there is no ring
  have h6 : ∀ e v, ∫ ω, (Ioc s t).indicator (fun v ↦ gain mv Y G W false e v ω) v ∂field ν =
      (Ioc s t).indicator (meanGain ν mv Y G W e) v := by
    intro e v
    by_cases hz : v ∈ Ioc s t
    · rw [indicator_of_mem hz, meanGain]
      refine integral_congr_ae ?_
      filter_upwards [ae_simple hν, ae_all_iff.2 fun e ↦ ae_ne hν e v] with ω hω h7
      have h8 : Y (v, false) ω = Y (v, true) ω := by
        refine hY.same hω ?_
        rintro e' _ w ⟨i, rfl⟩
        rw [before_false, before_true]
        exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (h7 e' i)⟩
      rw [indicator_of_mem hz, gain, gain, h8]
    · rw [indicator_of_notMem hz]
      simp only [indicator_of_notMem hz, integral_zero]
  calc ∫ ω, (G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω ∂field ν
      = ∫ ω, ∑ e ∈ Λ, ∑ i, (Ioc s t).indicator
          (fun v ↦ gain mv Y G W false e v (Line.drop ω e i)) ((ω e).2 i) ∂field ν :=
        integral_congr_ae h5
    _ = ∑ e ∈ Λ, ∫ ω, ∑ i, (Ioc s t).indicator
          (fun v ↦ gain mv Y G W false e v (Line.drop ω e i)) ((ω e).2 i) ∂field ν :=
        integral_finsetSum _ fun e _ ↦ (integral_ring_sum ν e (h1 e) (h3 e)).1
    _ = ∑ e ∈ Λ, ∫ v, (Ioc s t).indicator (meanGain ν mv Y G W e) v ∂ν e := by
        refine Finset.sum_congr rfl fun e _ ↦ (integral_ring_sum ν e (h1 e) (h3 e)).2.trans ?_
        have h7 := integral_prod (μ := ν e) (ν := field ν) _
          (Integrable.of_bound (h1 e).aestronglyMeasurable ((B + B) * C)
            (Eventually.of_forall fun z ↦ h3 e z.1 z.2))
        exact h7.trans (integral_congr_ae (Eventually.of_forall fun v ↦ h6 e v))

/-! ### The clocks of a rule -/

section Rule

variable {J : Type*} {R : Rings Front J}

/-- When a clock of the rule `R` may ring: the clock `(j, i)` rings at the rate of `j` in the time from
`i` to `i + 1`. -/
noncomputable def times (R : Rings Front J) (e : J × ℕ) : Measure ℝ :=
  ENNReal.ofReal (R.rate e.1) • volume.restrict (Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ))

instance isFiniteMeasure_times (R : Rings Front J) (e : J × ℕ) : IsFiniteMeasure (times R e) := by
  constructor
  rw [times, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem times_singleton (R : Rings Front J) (e : J × ℕ) (t : ℝ) : times R e {t} = 0 := by
  rw [times, Measure.smul_apply, measure_singleton, smul_zero]

theorem ae_times_mem (R : Rings Front J) (e : J × ℕ) :
    ∀ᵐ v ∂times R e, v ∈ Ioc (e.2 : ℝ) ((e.2 + 1 : ℕ) : ℝ) :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

/-- The rings of the clocks `(j, 0), (j, 1), …` together fill the time at the rate of `j`. -/
theorem sum_integral_times (hR : R.Nonneg) (j : J) {g : ℝ → ℝ} (hg : Measurable g) {D : ℝ}
    (hD : ∀ v, |g v| ≤ D) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {K : ℕ} (hK : t ≤ K) :
    ∑ i ∈ Finset.range K, ∫ v, (Ioc s t).indicator g v ∂times R (j, i) =
      R.rate j * ∫ v in s..t, g v := by
  have h1 : ∀ i < K, IntervalIntegrable ((Ioc s t).indicator g) volume ((i : ℕ) : ℝ)
      ((i + 1 : ℕ) : ℝ) := fun i _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_le.2 (Nat.le_add_right i 1))]
    refine Integrable.of_bound (hg.indicator measurableSet_Ioc).aestronglyMeasurable D
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hv : v ∈ Ioc s t
    · rw [indicator_of_mem hv]
      exact hD v
    · rw [indicator_of_notMem hv, abs_zero]
      exact (abs_nonneg _).trans (hD v)
  have h2 : ∀ i ∈ Finset.range K, ∫ v, (Ioc s t).indicator g v ∂times R (j, i) =
      R.rate j * ∫ v in ((i : ℕ) : ℝ)..((i + 1 : ℕ) : ℝ), (Ioc s t).indicator g v := fun i _ ↦ by
    rw [times, integral_smul_measure, ENNReal.toReal_ofReal (hR j), smul_eq_mul,
      intervalIntegral.integral_of_le (Nat.cast_le.2 (Nat.le_add_right i 1))]
  have h3 : Ioc ((0 : ℕ) : ℝ) (K : ℝ) ∩ Ioc s t = Ioc s t :=
    inter_eq_right.2 (Ioc_subset_Ioc (by rwa [Nat.cast_zero]) hK)
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (i : ℝ)) h1,
    intervalIntegral.integral_of_le (Nat.cast_le.2 (Nat.zero_le K)),
    setIntegral_indicator measurableSet_Ioc, h3, intervalIntegral.integral_of_le hst]

/-- **The martingale property for finitely many clocks.** -/
theorem IsState.martingale [DecidableEq J] [Countable J] (hR : R.Nonneg)
    (hmv : ∀ j, Measurable (R.move j)) {A : Finset J} {K : ℕ}
    {Y : ℝ × Bool → (J × ℕ → Reading) → Front}
    (hY : IsState (fun e : J × ℕ ↦ R.move e.1) h₀ (A ×ˢ Finset.range K) Y) (hG : Measurable G)
    (hB : ∀ h, |G h| ≤ B) {W : (J × ℕ → Reading) → ℝ} (hW : Measurable W) (hC : ∀ ω, |W ω| ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hK : t ≤ K)
    (hW' : ∀ ω, Simple ω → ∀ e i, s < (ω e).2 i → W (Line.drop ω e i) = W ω) :
    ∫ ω, (G (Y (t, true) ω) - G (Y (s, true) ω) -
      ∫ r in s..t, ∑ j ∈ A, part R j G (Y (r, true) ω)) * W ω ∂field (times R) = 0 := by
  have hmv' : ∀ e : J × ℕ, Measurable (R.move e.1) := fun e ↦ hmv e.1
  have h2 : ∀ j, Measurable (meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, 0)) :=
    fun j ↦ measurable_meanGain hY hmv' hG hW (j, 0)
  have h3 : ∀ j v, |meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, 0) v| ≤ (B + B) * C :=
    fun j v ↦ abs_meanGain_le hB hC (j, 0) v
  have h4 := hY.balance (times_singleton R) hmv' hG hB hW hC hst hW'
  -- the gain of the clock `(j, i)` does not depend on `i`
  have h1 : ∑ j ∈ A, ∑ i ∈ Finset.range K, ∫ v, (Ioc s t).indicator
      (meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, i)) v ∂times R (j, i) =
      ∑ j ∈ A, R.rate j *
        ∫ v in s..t, meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, 0) v :=
    Finset.sum_congr rfl fun j _ ↦ sum_integral_times hR j (h2 j) (h3 j) hs hst hK
  rw [Finset.sum_product, h1] at h4
  -- the integral over time, with the factor `W`
  have h5 : ∀ j, Measurable (Function.uncurry
      (gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0))) := fun j ↦
    measurable_gain hY hmv' hG hW true (j, 0)
  have h6 : ∀ j v ω, |gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) v ω| ≤ (B + B) * C :=
    fun j v ω ↦ abs_gain_le hB hC true (j, 0) v ω
  have h7 : ∀ ω r, (∑ j ∈ A, part R j G (Y (r, true) ω)) * W ω =
      ∑ j ∈ A, R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω := fun ω r ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [part, gain]
    exact mul_assoc _ _ _
  have h8 : Integrable (Function.uncurry fun (ω : J × ℕ → Reading) (r : ℝ) ↦
      ∑ j ∈ A, R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω)
      ((field (times R)).prod (volume.restrict (Ioc s t))) := by
    refine Integrable.of_bound (C := ∑ j ∈ A, R.rate j * ((B + B) * C)) ?_
      (Eventually.of_forall fun z ↦ ?_)
    · exact (Finset.measurable_fun_sum A fun j _ ↦
        ((h5 j).comp measurable_swap).const_mul (R.rate j)).aestronglyMeasurable
    · change ‖∑ j ∈ A, R.rate j *
        gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) z.2 z.1‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR j)]
      exact mul_le_mul_of_nonneg_left (h6 j _ _) (hR j)
  have h9 : ∫ ω, (∫ r in Ioc s t,
      ∑ j ∈ A, R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω) ∂field (times R) =
      ∑ j ∈ A, R.rate j *
        ∫ v in s..t, meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, 0) v := by
    refine (integral_integral_swap h8).trans ?_
    have h10 : ∀ r : ℝ, ∫ ω,
        ∑ j ∈ A, R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω ∂field (times R) =
        ∑ j ∈ A, R.rate j * meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, 0) r := by
      intro r
      have hi : ∀ j, Integrable (fun ω ↦ gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω)
          (field (times R)) := fun j ↦ by
        have hm : Measurable fun ω ↦ gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω :=
          (h5 j).comp measurable_prodMk_left
        exact Integrable.of_bound hm.aestronglyMeasurable ((B + B) * C)
          (Eventually.of_forall fun ω ↦ h6 j r ω)
      exact Eq.trans (integral_finsetSum A fun j _ ↦ (hi j).const_mul (R.rate j))
        (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)
    have hi : ∀ j, Integrable (meanGain (times R) (fun e : J × ℕ ↦ R.move e.1) Y G W (j, 0))
        (volume.restrict (Ioc s t)) := fun j ↦
      Integrable.of_bound (h2 j).aestronglyMeasurable ((B + B) * C)
        (Eventually.of_forall fun v ↦ h3 j v)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall h10)) ?_
    refine Eq.trans (integral_finsetSum A fun j _ ↦ (hi j).const_mul (R.rate j))
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [integral_const_mul, intervalIntegral.integral_of_le hst]
  have h11 : ∀ ω, (G (Y (t, true) ω) - G (Y (s, true) ω) -
      ∫ r in s..t, ∑ j ∈ A, part R j G (Y (r, true) ω)) * W ω =
      (G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω - ∫ r in Ioc s t,
        ∑ j ∈ A, R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω := fun ω ↦ by
    rw [sub_mul, intervalIntegral.integral_of_le hst, ← integral_mul_const]
    simp only [h7]
  have h12 : ∀ r : ℝ, Measurable fun ω ↦ G (Y (r, true) ω) := fun r ↦
    hG.comp (hY.measurable.comp (measurable_const.prodMk measurable_id))
  have h13 : Integrable (fun ω ↦ (G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω)
      (field (times R)) := by
    refine Integrable.of_bound (((h12 t).sub (h12 s)).mul hW).aestronglyMeasurable ((B + B) * C)
      (Eventually.of_forall fun ω ↦ ?_)
    have h14 : |G (Y (t, true) ω) - G (Y (s, true) ω)| ≤ B + B :=
      (Rings.abs_sub_le_add _ _).trans (add_le_add (hB _) (hB _))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h14 (hC ω) (abs_nonneg _) ((abs_nonneg _).trans h14)
  have h15 : ∫ ω, ((G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω - ∫ r in Ioc s t,
      ∑ j ∈ A, R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω) ∂field (times R) =
      ∫ ω, (G (Y (t, true) ω) - G (Y (s, true) ω)) * W ω ∂field (times R) -
        ∫ ω, (∫ r in Ioc s t, ∑ j ∈ A,
          R.rate j * gain (fun e : J × ℕ ↦ R.move e.1) Y G W true (j, 0) r ω) ∂field (times R) :=
    integral_sub h13 h8.integral_prod_left
  exact (integral_congr_ae (Eventually.of_forall h11)).trans (h15.trans (by rw [h4, h9, sub_self]))

end Rule

end FiniteRangeExclusion.Growth.Line
