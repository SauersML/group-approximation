/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Line.Field
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# What it costs to slow down finitely many clocks

Take independent Poisson clocks with the intensities `ν e`, and multiply the intensities of the
clocks in a finite set `T` by a number `s` (`slow T s ν`).  Then every event `A` satisfies

`P' A ^ 2 ≤ exp ((1 - s) ^ 2 * M) * P A`,

where `P'` is the law with the slow clocks and `M` is the mean number of all rings of the clocks in
`T` before the change (`field_slow_sq_le`).  So an event that is likely with slow clocks is not very
rare with the old ones: the exponent has the square of the change of the rate.

*Proof.*  For one clock the slow law has the density `exp ((1 - s) * m) * s ^ k` at a reading with
`k` rings, where `m` is the mean number of rings, and the mean of the square of the density is
`exp ((1 - s) ^ 2 * m)`.  Then use the inequality of Cauchy and Schwarz for one clock after the
other.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line

/-! ### Cauchy and Schwarz -/

theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable
    hg.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h1
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero,
      ENNReal.rpow_one]
  refine (pow_le_pow_left' h1 2).trans (le_of_eq ?_)
  rw [mul_pow, h2, h2]

/-! ### One clock -/

section OneClock

variable (s : ℝ≥0) (ν : Measure ℝ)

/-- The density of the slow clock. -/
noncomputable def slowWeight (r : Reading) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((1 - s) * ν.real Set.univ)) * (s : ℝ≥0∞) ^ r.1

theorem measurable_slowWeight : Measurable (slowWeight s ν) := by
  intro B hB
  refine measurableSet_rings.2 fun k ↦ ?_
  have h1 : Measurable fun _ : Fin k → ℝ ↦
      ENNReal.ofReal (Real.exp ((1 - s) * ν.real Set.univ)) * (s : ℝ≥0∞) ^ k := measurable_const
  exact h1 hB

theorem real_slow : (s • ν).real Set.univ = s * ν.real Set.univ := by
  rw [measureReal_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, measureReal_def]

theorem ringWeight_slow (k : ℕ) : ringWeight (s • ν) k =
    ringWeight ν k * ENNReal.ofReal (Real.exp ((1 - s) * ν.real Set.univ)) := by
  have h1 : Real.exp (-(s * ν.real Set.univ)) =
      Real.exp (-ν.real Set.univ) * Real.exp ((1 - s) * ν.real Set.univ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold ringWeight
  rw [real_slow, h1, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.mul_div_right_comm]

variable [IsFiniteMeasure ν]

theorem pi_slow (k : ℕ) : (Measure.pi fun _ : Fin k ↦ s • ν) =
    (s : ℝ≥0∞) ^ k • Measure.pi fun _ : Fin k ↦ ν := by
  refine Measure.pi_eq fun A _ ↦ ?_
  have h1 : ∀ i, (s • ν) (A i) = (s : ℝ≥0∞) * ν (A i) := fun i ↦ by
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h2 : ∏ i, (s • ν) (A i) = ∏ i, (s : ℝ≥0∞) * ν (A i) := Finset.prod_congr rfl fun i _ ↦ h1 i
  rw [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Measure.smul_apply, Measure.pi_pi, smul_eq_mul]

/-- The law of the slow clock has a density. -/
theorem lintegral_slowClock (f : Reading → ℝ≥0∞) :
    ∫⁻ r, f r ∂poissonClock (s • ν) = ∫⁻ r, slowWeight s ν r * f r ∂poissonClock ν := by
  rw [lintegral_poissonClock, lintegral_poissonClock]
  refine tsum_congr fun k ↦ ?_
  have h1 : ∫⁻ g : Fin k → ℝ, slowWeight s ν ⟨k, g⟩ * f ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) =
      ENNReal.ofReal (Real.exp ((1 - s) * ν.real Set.univ)) * (s : ℝ≥0∞) ^ k *
        ∫⁻ g : Fin k → ℝ, f ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) :=
    lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  rw [h1, pi_slow, lintegral_smul_measure, smul_eq_mul, ringWeight_slow]
  ring

/-- The mean of the square of the density. -/
theorem lintegral_slowWeight_sq : ∫⁻ r, slowWeight s ν r ^ 2 ∂poissonClock ν =
    ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * ν.real Set.univ)) := by
  have h1 := lintegral_slowClock (s ^ 2) ν fun _ ↦ 1
  rw [lintegral_one, measure_univ] at h1
  have h2 : ∀ r : Reading, slowWeight s ν r ^ 2 =
      ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * ν.real Set.univ)) * (slowWeight (s ^ 2) ν r * 1) := by
    intro r
    have h3 : Real.exp ((1 - s) * ν.real Set.univ) ^ 2 =
        Real.exp ((1 - s) ^ 2 * ν.real Set.univ) *
          Real.exp ((1 - (s ^ 2 : ℝ≥0)) * ν.real Set.univ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, NNReal.coe_pow]
      congr 1
      push_cast
      ring
    unfold slowWeight
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, h3,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.coe_pow, mul_one, mul_assoc, ← pow_mul,
      ← pow_mul, Nat.mul_comm r.1 2]
  rw [lintegral_congr h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1, mul_one]

/-- The price of the change for one clock. -/
theorem slowClock_sq_le {f : Reading → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂poissonClock (s • ν)) ^ 2 ≤
      ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * ν.real Set.univ)) *
        ∫⁻ r, f r ^ 2 ∂poissonClock ν := by
  rw [lintegral_slowClock, ← lintegral_slowWeight_sq]
  exact lintegral_mul_sq_le _ (measurable_slowWeight s ν) hf

end OneClock

/-! ### Finitely many clocks -/

variable {E : Type*} [DecidableEq E]

/-- One of the independent clocks may be replaced by a fresh one with another intensity. -/
theorem map_update_of_eq (ν ν' : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)]
    [∀ e, IsFiniteMeasure (ν' e)] (e : E) (h : ∀ i, i ≠ e → ν' i = ν i) :
    ((field ν).prod (poissonClock (ν' e))).map (fun p ↦ Function.update p.1 e p.2) = field ν' := by
  refine Measure.eq_infinitePi (μ := _) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_update'
    (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i (Finset.mem_coe.1 hi))]
  by_cases he : e ∈ s
  · have h1 : (fun p : (E → Reading) × Reading ↦ Function.update p.1 e p.2) ⁻¹' Set.pi s t =
        Set.pi (s.erase e : Finset E) t ×ˢ t e := by
      ext ⟨ω, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have h2 := h i hi.2
          rwa [Function.update_of_ne hi.1] at h2
        · have h2 := h e he
          rwa [Function.update_self] at h2
      · rintro ⟨h, hr⟩ i hi
        by_cases h2 : i = e
        · subst h2
          rwa [Function.update_self]
        · rw [Function.update_of_ne h2]
          exact h i ⟨h2, hi⟩
    have h3 : ∏ i ∈ s.erase e, poissonClock (ν i) (t i) =
        ∏ i ∈ s.erase e, poissonClock (ν' i) (t i) := Finset.prod_congr rfl fun i hi ↦ by
      rw [h i (Finset.ne_of_mem_erase hi)]
    rw [h1, Measure.prod_prod, field,
      Measure.infinitePi_pi (μ := _) fun i hi ↦ ht i (Finset.mem_of_mem_erase hi), h3]
    exact Finset.prod_erase_mul s (fun i ↦ poissonClock (ν' i) (t i)) he
  · have h1 : (fun p : (E → Reading) × Reading ↦ Function.update p.1 e p.2) ⁻¹' Set.pi s t =
        Set.pi s t ×ˢ Set.univ := by
      ext ⟨ω, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi ↦ ?_
      have h2 : i ≠ e := fun h3 ↦ he (h3 ▸ hi)
      rw [Function.update_of_ne h2]
    rw [h1, Measure.prod_prod, measure_univ, mul_one, field,
      Measure.infinitePi_pi (μ := _) ht]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [h i fun h3 ↦ he (h3 ▸ hi)]

theorem lintegral_update_of_eq (ν ν' : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)]
    [∀ e, IsFiniteMeasure (ν' e)] (e : E) (h : ∀ i, i ≠ e → ν' i = ν i)
    {f : (E → Reading) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂field ν' =
      ∫⁻ ω, ∫⁻ r, f (Function.update ω e r) ∂poissonClock (ν' e) ∂field ν := by
  have h0 := lintegral_map (μ := (field ν).prod (poissonClock (ν' e))) hf
    (measurable_update' (a := e))
  have h1 : Measurable fun p : (E → Reading) × Reading ↦ f (Function.update p.1 e p.2) :=
    hf.comp measurable_update'
  have h2 := lintegral_prod (μ := field ν) (ν := poissonClock (ν' e)) _ h1.aemeasurable
  rw [map_update_of_eq ν ν' e h] at h0
  exact h0.trans h2

/-- The intensities of the clocks in `T` are multiplied by `s`. -/
noncomputable def slow (T : Finset E) (s : ℝ≥0) (ν : E → Measure ℝ) (e : E) : Measure ℝ :=
  if e ∈ T then s • ν e else ν e

instance isFiniteMeasure_slow (T : Finset E) (s : ℝ≥0) (ν : E → Measure ℝ)
    [∀ e, IsFiniteMeasure (ν e)] (e : E) : IsFiniteMeasure (slow T s ν e) := by
  unfold slow
  split_ifs <;> infer_instance

theorem lintegral_slow_sq_le (s : ℝ≥0) (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)]
    (T : Finset E) : ∀ {f : (E → Reading) → ℝ≥0∞}, Measurable f →
      (∫⁻ ω, f ω ∂field (slow T s ν)) ^ 2 ≤
        ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * ∑ e ∈ T, (ν e).real Set.univ)) *
          ∫⁻ ω, f ω ^ 2 ∂field ν := by
  induction T using Finset.induction_on with
  | empty =>
    intro f hf
    have h1 : slow ∅ s ν = ν := funext fun e ↦ if_neg (Finset.notMem_empty e)
    have h2 := lintegral_mul_sq_le (field ν) hf (measurable_const (a := (1 : ℝ≥0∞)))
    simp only [mul_one, one_pow, lintegral_one, measure_univ] at h2
    rw [h1, Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact h2
  | insert e T he ih =>
    intro f hf
    have h0 : ∀ i, i ≠ e → slow (insert e T) s ν i = slow T s ν i := fun i hi ↦ by
      unfold slow
      simp only [Finset.mem_insert, hi, false_or]
    have h1 : slow (insert e T) s ν e = s • ν e := if_pos (Finset.mem_insert_self e T)
    obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * (ν e).real Set.univ)) :=
      ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : (E → Reading) → ℝ≥0∞, G = fun ω ↦
      ∫⁻ r, f (Function.update ω e r) ^ 2 ∂poissonClock (ν e) := ⟨_, rfl⟩
    have hGm : Measurable G := by
      have h2 : Measurable fun p : (E → Reading) × Reading ↦ f (Function.update p.1 e p.2) ^ 2 :=
        (hf.comp measurable_update').pow_const 2
      rw [hG]
      exact h2.lintegral_prod_right'
    have h2 : ∀ ω, ∫⁻ r, f (Function.update ω e r) ∂poissonClock (slow (insert e T) s ν e) ≤
        (c * G ω) ^ (1 / 2 : ℝ) := by
      intro ω
      have h3 := slowClock_sq_le s (ν e) (f := fun r ↦ f (Function.update ω e r))
        (hf.comp (measurable_update ω))
      rw [h1, one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two, hc, hG]
      exact h3
    have h3 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      intro x
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero,
        ENNReal.rpow_one]
    have h4 : ∫⁻ ω, ((c * G ω) ^ (1 / 2 : ℝ)) ^ 2 ∂field ν = c * ∫⁻ ω, f ω ^ 2 ∂field ν := by
      rw [lintegral_congr fun ω ↦ h3 (c * G ω), lintegral_const_mul c hGm,
        lintegral_update ν e (hf.pow_const 2), hG]
    have h5 := ih (f := fun ω ↦ (c * G ω) ^ (1 / 2 : ℝ)) ((hGm.const_mul c).pow_const _)
    rw [h4] at h5
    have h6 : ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * ∑ i ∈ insert e T, (ν i).real Set.univ)) =
        ENNReal.ofReal (Real.exp ((1 - s) ^ 2 * ∑ i ∈ T, (ν i).real Set.univ)) * c := by
      rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_insert he,
        ← mul_add, add_comm]
    rw [h6, mul_assoc, lintegral_update_of_eq (slow T s ν) (slow (insert e T) s ν) e h0 hf]
    exact (pow_le_pow_left' (lintegral_mono h2) 2).trans h5

/-- **What it costs to slow down finitely many clocks.** -/
theorem field_slow_sq_le (s : ℝ≥0) (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)]
    (T : Finset E) {A : Set (E → Reading)} (hA : MeasurableSet A) :
    (field (slow T s ν)).real A ^ 2 ≤
      Real.exp ((1 - s) ^ 2 * ∑ e ∈ T, (ν e).real Set.univ) * (field ν).real A := by
  have h1 := lintegral_slow_sq_le s ν T (measurable_one.indicator hA)
  have h2 : ∀ ω, A.indicator (1 : (E → Reading) → ℝ≥0∞) ω ^ 2 = A.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Pi.one_apply, one_pow]
    · rw [Set.indicator_of_notMem hω, zero_pow two_ne_zero]
  rw [lintegral_congr h2, lintegral_indicator_one hA, lintegral_indicator_one hA] at h1
  have h3 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (field ν) A)) h1
  rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3

end KExclusionFlux.KExclusion.Price
