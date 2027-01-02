/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.WalkKernel
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Geometric

/-!
# The walk sum is an expectation

`walkSum` is the mean of the value at the stopping level of a walk with independent geometric
steps.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory

namespace FiniteRangeExclusion.Tasep

/-- The parameter one half. -/
noncomputable def halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The law of one step beyond `1`. -/
noncomputable def geo : Measure ℕ := geometricMeasure halfI

instance : IsProbabilityMeasure geo := by unfold geo; infer_instance

/-- The law of all steps. -/
noncomputable def steps : Measure (ℕ → ℕ) := Measure.infinitePi fun _ => geo

instance : IsProbabilityMeasure steps := by unfold steps; infer_instance

theorem halfI_ne_zero : halfI ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  norm_num [halfI] at this

theorem geo_real_singleton (s : ℕ) : geo.real {s} = (1 / 2) ^ (s + 1) := by
  rw [geo, geometricMeasure_real_singleton halfI_ne_zero, pow_succ]
  norm_num [halfI]

/-- Put a first step in front. -/
def consStep (q : ℕ × (ℕ → ℕ)) : ℕ → ℕ
  | 0 => q.1
  | n + 1 => q.2 n

theorem measurable_consStep : Measurable consStep := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem map_consStep : (geo.prod steps).map consStep = steps := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  set s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  set A : Set ℕ := if 0 ∈ s then t 0 else Set.univ with hA
  have hpre : consStep ⁻¹' Set.pi s t = A ×ˢ Set.pi s' (fun n => t (n + 1)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, hs', mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun n hn => h (n + 1) hn⟩
      rw [hA]
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ n hn
      cases n with
      | zero =>
        rw [hA, if_pos hn] at h0
        exact h0
      | succ n => exact h1 n hn
  rw [Measure.map_apply measurable_consStep (MeasurableSet.pi s.countable_toSet ht), hpre,
    Measure.prod_prod, steps, Measure.infinitePi_pi _ fun n hn => ht _ (mem_preimage.1 hn)]
  have h1 : ∏ n ∈ s', geo (t (n + 1)) = ∏ n ∈ s.erase 0, geo (t n) := by
    refine prod_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by simpa using h)
      (fun b hb => ?_) (fun _ _ => rfl)
    · rw [hs', mem_preimage] at hn
      exact mem_erase.2 ⟨Nat.succ_ne_zero n, hn⟩
    · rw [mem_erase] at hb
      have e : b - 1 + 1 = b := by omega
      refine ⟨b - 1, ?_, e⟩
      rw [hs', mem_preimage, Nat.succ_eq_add_one, e]
      exact hb.2
  rw [h1, hA]
  split_ifs with h0
  · exact mul_prod_erase s (fun n => geo (t n)) h0
  · rw [measure_univ, one_mul, erase_eq_of_notMem h0]

variable (y : ℕ → ℤ) (B : ℕ → ℤ → ℝ)

/-- The value at the stopping level, for given steps. -/
noncomputable def stopVal : ℕ → ℕ → ℤ → (ℕ → ℕ) → ℝ
  | 0, _, _, _ => 0
  | n + 1, j, w, ω => if y j < w then B j w
      else stopVal n (j + 1) (w - 1 - ω 0) (fun i => ω (i + 1))

theorem measurable_stopVal : ∀ (n j : ℕ) (w : ℤ), Measurable (stopVal y B n j w) := by
  intro n
  induction n with
  | zero => exact fun _ _ => measurable_const
  | succ n ih =>
    intro j w
    change Measurable fun ω : ℕ → ℕ => if y j < w then B j w
      else stopVal y B n (j + 1) (w - 1 - ω 0) (fun i => ω (i + 1))
    split_ifs
    · exact measurable_const
    have h : Measurable fun q : ℕ × (ℕ → ℕ) => stopVal y B n (j + 1) (w - 1 - q.1) q.2 :=
      measurable_from_prod_countable_right fun s => ih (j + 1) (w - 1 - s)
    have hf : Measurable fun ω : ℕ → ℕ => (ω 0, fun i => ω (i + 1)) :=
      (measurable_pi_apply 0).prodMk
        (measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1))
    exact h.comp hf

theorem exists_abs_stopVal_le : ∀ (n j : ℕ) (w : ℤ), ∃ M : ℝ, ∀ w' ≤ w, ∀ ω,
    |stopVal y B n j w' ω| ≤ M := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨0, fun _ _ _ => by simp [stopVal]⟩
  | succ n ih =>
    intro j w
    obtain ⟨M, hM⟩ := ih (j + 1) w
    refine ⟨max M 0 + ∑ u ∈ Ioc (y j) w, |B j u|, fun w' hw' ω => ?_⟩
    have hS : 0 ≤ ∑ u ∈ Ioc (y j) w, |B j u| := sum_nonneg fun _ _ => abs_nonneg _
    unfold stopVal
    split_ifs with h
    · have := single_le_sum (f := fun u => |B j u|) (fun _ _ => abs_nonneg _)
        (mem_Ioc.2 ⟨h, hw'⟩)
      exact this.trans (le_add_of_nonneg_left (le_max_right _ _))
    · refine (hM _ (by omega) _).trans ((le_max_left M 0).trans (le_add_of_nonneg_right hS))

theorem integrable_stopVal (n j : ℕ) (w : ℤ) : Integrable (stopVal y B n j w) steps := by
  obtain ⟨M, hM⟩ := exists_abs_stopVal_le y B n j w
  exact Integrable.of_bound (measurable_stopVal y B n j w).aestronglyMeasurable M
    (.of_forall fun ω => hM w le_rfl ω)

/-- **The walk sum is the mean of the value at the stopping level.** -/
theorem walkSum_eq_integral : ∀ (n j : ℕ) (w : ℤ),
    walkSum y B n j w = ∫ ω, stopVal y B n j w ω ∂steps := by
  intro n
  induction n with
  | zero => intro j w; simp [walkSum, stopVal]
  | succ n ih =>
    intro j w
    by_cases h : y j < w
    · simp [walkSum, stopVal, h]
    have hint := integrable_stopVal y B (n + 1) j w
    have hcomp : ∀ q : ℕ × (ℕ → ℕ), stopVal y B (n + 1) j w (consStep q)
        = stopVal y B n (j + 1) (w - 1 - q.1) q.2 := by
      intro q
      simp only [stopVal, if_neg h]
      rfl
    have hint2 : Integrable (fun q : ℕ × (ℕ → ℕ) => stopVal y B n (j + 1) (w - 1 - q.1) q.2)
        (geo.prod steps) := by
      have h1 : Integrable (stopVal y B (n + 1) j w) ((geo.prod steps).map consStep) := by
        rwa [map_consStep]
      exact ((integrable_map_measure (measurable_stopVal y B _ _ _).aestronglyMeasurable
        measurable_consStep.aemeasurable).1 h1).congr (.of_forall hcomp)
    have e : ∫ ω, stopVal y B (n + 1) j w ω ∂steps
        = ∫ q, stopVal y B n (j + 1) (w - 1 - q.1) q.2 ∂(geo.prod steps) := by
      conv_lhs => rw [← map_consStep]
      rw [integral_map measurable_consStep.aemeasurable
        (measurable_stopVal y B _ _ _).aestronglyMeasurable]
      exact integral_congr_ae (.of_forall hcomp)
    rw [e, integral_prod _ hint2, integral_countable hint2.integral_prod_left, walkSum, if_neg h]
    refine tsum_congr fun s => ?_
    rw [geo_real_singleton, smul_eq_mul, ih]

/-- The position of the walk after `i` steps. -/
def pos (w : ℤ) (ω : ℕ → ℕ) (i : ℕ) : ℤ := w - i - ∑ k ∈ range i, (ω k : ℤ)

theorem pos_zero (w : ℤ) (ω : ℕ → ℕ) : pos w ω 0 = w := by simp [pos]

theorem pos_succ (w : ℤ) (ω : ℕ → ℕ) (i : ℕ) :
    pos w ω (i + 1) = pos (w - 1 - ω 0) (fun k => ω (k + 1)) i := by
  unfold pos
  rw [sum_range_succ']
  push_cast
  ring

/-- The value at the first level `i < n` at which the walk is above the curve. -/
theorem stopVal_eq_of_first : ∀ (n j : ℕ) (w : ℤ) (ω : ℕ → ℕ) (i : ℕ), i < n →
    y (j + i) < pos w ω i → (∀ k < i, pos w ω k ≤ y (j + k)) →
    stopVal y B n j w ω = B (j + i) (pos w ω i) := by
  intro n
  induction n with
  | zero => intro j w ω i hi; omega
  | succ n ih =>
    intro j w ω i hi hlt hall
    cases i with
    | zero =>
      rw [pos_zero, Nat.add_zero] at hlt ⊢
      simp only [stopVal, if_pos hlt, Nat.add_zero]
    | succ i =>
      have h0 := hall 0 (Nat.succ_pos i)
      rw [pos_zero, Nat.add_zero] at h0
      have e : ∀ k, j + (k + 1) = j + 1 + k := fun k => by omega
      simp only [stopVal, if_neg (not_lt.2 h0)]
      rw [pos_succ, e i]
      refine ih (j + 1) _ _ i (by omega) ?_ fun k hk => ?_
      · rwa [← pos_succ, ← e]
      · rw [← pos_succ, ← e]
        exact hall (k + 1) (by omega)

theorem stopVal_eq_zero : ∀ (n j : ℕ) (w : ℤ) (ω : ℕ → ℕ),
    (∀ k < n, pos w ω k ≤ y (j + k)) → stopVal y B n j w ω = 0 := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j w ω h
    have h0 := h 0 n.succ_pos
    rw [pos_zero, Nat.add_zero] at h0
    simp only [stopVal, if_neg (not_lt.2 h0)]
    refine ih (j + 1) _ _ fun k hk => ?_
    rw [← pos_succ]
    have e : j + 1 + k = j + (k + 1) := by omega
    rw [e]
    exact h (k + 1) (by omega)

end FiniteRangeExclusion.Tasep
