/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Regions

/-!
# Clocks that are silent, next to other clocks

* `le_blockLaw_silent`: the clocks of finitely many places and units of time are all silent with
  probability at least `exp (-n)`, where `n` is their number.
* `mul_le_union_inter`: events `E k` that exclude each other depend on the clocks in one region,
  and events `S k` depend on the clocks in another region.  If every `S k` has at least the
  probability `q`, then the probability that some `E k` happens together with its `S k` is at least
  `q` times the probability that some `E k` happens.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading lintegral_poissonClock poissonClock ringWeight)

theorem measurableSet_silent : MeasurableSet {r : Reading | (r.1 : ℝ) = 0} :=
  measurable_number (measurableSet_singleton 0)

/-- A clock is silent for one unit of time with probability at least `exp (-1)`. -/
theorem le_clock_silent :
    ENNReal.ofReal (Real.exp (-1)) ≤ clock {r : Reading | (r.1 : ℝ) = 0} := by
  obtain ⟨S, hS⟩ : ∃ S : Set Reading, S = {r : Reading | (r.1 : ℝ) = 0} := ⟨_, rfl⟩
  have hm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_silent
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = volume.restrict (Set.Ioc (0 : ℝ) 1) := ⟨_, rfl⟩
  have hf : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  have h1 : clock S = ∑' k, ringWeight ν k *
      ∫⁻ q : Fin k → ℝ, S.indicator 1 (⟨k, q⟩ : Reading) ∂Measure.pi fun _ ↦ ν := by
    have e : clock = poissonClock ν := (congrArg poissonClock hν).symm
    rw [e, ← lintegral_indicator_one hm]
    exact lintegral_poissonClock ν (S.indicator 1)
  have h2 : ∫⁻ q : Fin 0 → ℝ, S.indicator 1 (⟨0, q⟩ : Reading) ∂Measure.pi (fun _ ↦ ν) = 1 := by
    have h3 : ∀ q : Fin 0 → ℝ, S.indicator (1 : Reading → ℝ≥0∞) (⟨0, q⟩ : Reading) = 1 := by
      intro q
      refine Set.indicator_of_mem ?_ _
      rw [hS]
      exact Nat.cast_zero
    rw [lintegral_congr h3, lintegral_one, Measure.pi_univ]
    exact Fin.prod_univ_zero _
  have h4 : ringWeight ν 0 ≤ clock S := by
    have h6 := ENNReal.le_tsum (f := fun k ↦ ringWeight ν k *
      ∫⁻ q : Fin k → ℝ, S.indicator 1 (⟨k, q⟩ : Reading) ∂Measure.pi fun _ ↦ ν) 0
    have h7 : ringWeight ν 0 *
        ∫⁻ q : Fin 0 → ℝ, S.indicator 1 (⟨0, q⟩ : Reading) ∂Measure.pi (fun _ ↦ ν) =
          ringWeight ν 0 := by
      rw [h2, mul_one]
    rw [h1]
    exact h7.symm.trans_le h6
  have h5 : ringWeight ν 0 = ENNReal.ofReal (Real.exp (-1)) := by
    unfold ringWeight
    rw [Nat.factorial_zero, Nat.cast_one, div_one, measureReal_def, hν, unit_univ,
      ENNReal.toReal_one]
  rw [← hS]
  exact h5.symm.trans_le h4

/-- **All clocks of a finite region are silent** with probability at least `exp (-n)`, where `n` is
the number of these clocks. -/
theorem le_blockLaw_silent (F : Finset (ℤ × ℕ)) :
    Real.exp (-(F.card : ℝ)) ≤ blockLaw.real {ω | ∀ e ∈ F, ((ω e).1 : ℝ) = 0} := by
  have h1 : blockLaw {ω | ∀ e ∈ F, ((ω e).1 : ℝ) = 0} =
      ∏ _e ∈ F, clock {r : Reading | (r.1 : ℝ) = 0} :=
    Measure.infinitePi_pi (μ := fun _ : ℤ × ℕ ↦ clock) (s := F)
      (t := fun _ ↦ {r : Reading | (r.1 : ℝ) = 0}) fun _ _ ↦ measurableSet_silent
  rw [Finset.prod_const] at h1
  have h2 : ENNReal.ofReal (Real.exp (-(F.card : ℝ))) =
      ENNReal.ofReal (Real.exp (-1)) ^ F.card := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_neg, mul_one]
  have h3 : ENNReal.ofReal (Real.exp (-(F.card : ℝ))) ≤
      blockLaw {ω | ∀ e ∈ F, ((ω e).1 : ℝ) = 0} := by
    rw [h1, h2]
    exact pow_le_pow_left' le_clock_silent _
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h3

theorem measurableSet_silent_all (F : Finset (ℤ × ℕ)) :
    MeasurableSet {ω : Blocks | ∀ e ∈ F, ((ω e).1 : ℝ) = 0} :=
  measurableSet_setOf.2 (Measurable.forall fun e ↦ measurable_const.imp
    (measurableSet_setOf.1 (measurable_number_at e (measurableSet_singleton 0))))

/-- **Events that exclude each other, each of them together with an event in another region.** -/
theorem mul_le_union_inter {A A' : Set (ℤ × ℕ)} (hA : Disjoint A A') {n : ℕ}
    {E S : ℕ → Set Blocks} (hE : ∀ k, MeasurableSet (E k))
    (hE' : ∀ k, ∀ ω ω' : Blocks, (∀ e ∈ A, ω e = ω' e) → (ω ∈ E k ↔ ω' ∈ E k))
    (hS : ∀ k, MeasurableSet (S k))
    (hS' : ∀ k, ∀ ω ω' : Blocks, (∀ e ∈ A', ω e = ω' e) → (ω ∈ S k ↔ ω' ∈ S k))
    (hd : ∀ j k, j ≠ k → Disjoint (E j) (E k)) {q : ℝ} (hq : 0 ≤ q)
    (hqS : ∀ k, q ≤ blockLaw.real (S k)) :
    q * blockLaw.real (⋃ k ∈ Finset.range n, E k) ≤
      blockLaw.real (⋃ k ∈ Finset.range n, E k ∩ S k) := by
  have h1 : blockLaw.real (⋃ k ∈ Finset.range n, E k ∩ S k) =
      ∑ k ∈ Finset.range n, blockLaw.real (E k ∩ S k) :=
    measureReal_biUnion_finset (fun j _ k _ hjk ↦
      (hd j k hjk).mono Set.inter_subset_left Set.inter_subset_left)
        fun k _ ↦ (hE k).inter (hS k)
  have h2 : ∀ k, blockLaw.real (E k ∩ S k) = blockLaw.real (E k) * blockLaw.real (S k) := by
    intro k
    have h3 := congrArg ENNReal.toReal (blockLaw_inter hA (hE k) (hE' k) (hS k) (hS' k))
    rw [ENNReal.toReal_mul] at h3
    exact h3
  rw [h1]
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) hq).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_left (hqS k) measureReal_nonneg

end KExclusionFlux.KExclusion.Price
