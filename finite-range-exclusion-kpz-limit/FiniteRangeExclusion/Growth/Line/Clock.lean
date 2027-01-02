/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# One Poisson clock

A *reading* of a clock says how many times it rings, and at which times.  The law `poissonClock ν` is
that of a Poisson process whose mean number of rings in a set of times `A` is `ν A`.  It is a
probability measure (`isProbabilityMeasure_poissonClock`), and it satisfies Mecke's formula for one
ring (`lintegral_sum_rings`): a sum over the rings, of a function of the ring and of the other rings,
has the mean of an independent ring with intensity `ν` together with an unchanged clock.

The formula is due to J. Mecke (1967).  The definitions and proofs are taken over from the Lean files
of this project on random stirring (one clock), with changed names.
-/

@[expose] public section


set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal Nat

namespace FiniteRangeExclusion.Growth.Line

/-- What one clock shows: how many times it rings, and the times, in no particular order. -/
abbrev Reading : Type := Σ k : ℕ, (Fin k → ℝ)

/-- The law of a Poisson clock whose mean number of rings in a set of times `A` is `ν A`: it rings
`k` times at times in `A₁, …, A_k` with probability `exp (-ν ℝ) * ν A₁ * ⋯ * ν A_k / k!`. -/
noncomputable def poissonClock (ν : Measure ℝ) : Measure Reading :=
  Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal (Real.exp (-ν.real Set.univ)) / (k.factorial : ℝ≥0∞)) •
      (Measure.pi fun _ : Fin k ↦ ν).map (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k)

/-! ## The measurable space of readings -/

theorem measurableSet_rings {s : Set Reading} :
    MeasurableSet s ↔ ∀ k, MeasurableSet (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k ⁻¹' s) := by
  constructor
  · intro h k
    exact (MeasurableSpace.measurableSet_iInf.1 h) k
  · intro h
    exact MeasurableSpace.measurableSet_iInf.2 h

theorem measurable_mk (k : ℕ) : Measurable (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k) :=
  fun _ hs ↦ measurableSet_rings.1 hs k

theorem measurableEmbedding_mk (k : ℕ) : MeasurableEmbedding (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k) where
  injective := sigma_mk_injective
  measurable := measurable_mk k
  measurableSet_image' := by
    intro s hs
    have h1 : ∀ i, Function.Injective (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) i) := fun _ ↦ sigma_mk_injective
    rw [measurableSet_rings]
    intro j
    by_cases h : j = k
    · subst h
      rw [Set.preimage_image_eq _ (h1 _)]
      exact hs
    · have h2 : @Sigma.mk ℕ (fun k ↦ Fin k → ℝ) j ⁻¹' (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k '' s) = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        rintro _ ⟨_, _, hg⟩
        exact h (congrArg Sigma.fst hg).symm
      rw [h2]
      exact MeasurableSet.empty

/-- A function of a reading and of a further variable is measurable if it is so for each number of
rings. -/
theorem measurable_rings_prod {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {f : Reading × Y → Z} (h : ∀ k, Measurable fun p : (Fin k → ℝ) × Y ↦ f (⟨k, p.1⟩, p.2)) :
    Measurable f := by
  intro s hs
  have key : f ⁻¹' s = ⋃ k, Prod.map (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k) (id : Y → Y) ''
      ((fun p : (Fin k → ℝ) × Y ↦ f (⟨k, p.1⟩, p.2)) ⁻¹' s) := by
    ext ⟨⟨k, g⟩, y⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hf
      exact ⟨k, (g, y), hf, rfl⟩
    · rintro ⟨j, ⟨g', y'⟩, hf, he⟩
      rw [← he]
      exact hf
  rw [key]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableEmbedding_mk k).prodMap MeasurableEmbedding.id).measurableSet_image.2 (h k hs)

/-! ## Integrals -/

/-- The weight of the readings with `k` rings. -/
noncomputable def ringWeight (ν : Measure ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ν.real Set.univ)) / (k.factorial : ℝ≥0∞)

theorem lintegral_poissonClock (ν : Measure ℝ) (f : Reading → ℝ≥0∞) :
    ∫⁻ r, f r ∂poissonClock ν =
      ∑' k, ringWeight ν k * ∫⁻ g : Fin k → ℝ, f ⟨k, g⟩ ∂Measure.pi fun _ ↦ ν := by
  rw [poissonClock, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, (measurableEmbedding_mk k).lintegral_map, smul_eq_mul]
  rfl

theorem ringWeight_succ (ν : Measure ℝ) (k : ℕ) :
    ringWeight ν (k + 1) * ((k + 1 : ℕ) : ℝ≥0∞) = ringWeight ν k := by
  have h0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have ht : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ringWeight, ringWeight, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_assoc, mul_right_comm,
    ENNReal.inv_mul_cancel h0 ht, one_mul]

instance isProbabilityMeasure_poissonClock (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (poissonClock ν) := by
  constructor
  rw [← lintegral_one, lintegral_poissonClock]
  set r : ℝ≥0 := (ν Set.univ).toNNReal
  have hr' : ν Set.univ = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal (measure_ne_top ν _)).symm
  have hreal : ν.real Set.univ = (r : ℝ) := by
    rw [measureReal_def, hr']
    rfl
  have hs := ProbabilityTheory.hasSum_one_poissonMeasure r
  have hterm : ∀ k : ℕ, ringWeight ν k * ∫⁻ _ : Fin k → ℝ, 1 ∂Measure.pi (fun _ ↦ ν) =
      ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / (k ! : ℝ)) := by
    intro k
    rw [lintegral_one, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ringWeight, hreal, hr', ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow r.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, ENNReal.mul_div_right_comm]
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

/-! ## Mecke's formula for one ring -/

/-- The reading without its ring number `i`. -/
def dropRing : (r : Reading) → Fin r.1 → Reading
  | ⟨0, _⟩, i => i.elim0
  | ⟨k + 1, g⟩, i => ⟨k, fun j ↦ g (i.succAbove j)⟩

theorem measurable_dropRing (k : ℕ) (i : Fin k) :
    Measurable fun g : Fin k → ℝ ↦ dropRing ⟨k, g⟩ i := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have h1 : Measurable fun (g : Fin (k + 1) → ℝ) (j : Fin k) ↦ g (i.succAbove j) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply (i.succAbove j)
    exact (measurable_mk k).comp h1

theorem lintegral_sum_rings (ν : Measure ℝ) [IsFiniteMeasure ν] (Φ : ℝ → Reading → ℝ≥0∞)
    (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ r, ∑ i : Fin r.1, Φ (r.2 i) (dropRing r i) ∂poissonClock ν =
      ∫⁻ t, ∫⁻ r, Φ t r ∂poissonClock ν ∂ν := by
  have hsec : ∀ k, Measurable fun p : ℝ × (Fin k → ℝ) ↦ Φ p.1 ⟨k, p.2⟩ := fun k ↦ by
    have h1 : Measurable fun p : ℝ × (Fin k → ℝ) ↦ (p.1, (⟨k, p.2⟩ : Reading)) :=
      measurable_fst.prodMk ((measurable_mk k).comp measurable_snd)
    exact hΦ.comp h1
  have hterm : ∀ k : ℕ, ∫⁻ g : Fin (k + 1) → ℝ, ∑ i : Fin (k + 1),
      Φ (g i) ⟨k, fun j ↦ g (i.succAbove j)⟩ ∂Measure.pi (fun _ ↦ ν) =
        ((k + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ t, ∫⁻ g : Fin k → ℝ, Φ t ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) ∂ν := by
    intro k
    have hi : ∀ i : Fin (k + 1), ∫⁻ g : Fin (k + 1) → ℝ,
        Φ (g i) ⟨k, fun j ↦ g (i.succAbove j)⟩ ∂Measure.pi (fun _ ↦ ν) =
          ∫⁻ t, ∫⁻ g : Fin k → ℝ, Φ t ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) ∂ν := by
      intro i
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) i).lintegral_comp
        (hsec k)
      rw [lintegral_prod _ (hsec k).aemeasurable] at h
      exact h
    rw [lintegral_finsetSum _ fun i _ ↦ ?_, Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : Measurable fun (g : Fin (k + 1) → ℝ) (j : Fin k) ↦ g (i.succAbove j) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply (i.succAbove j)
    have h2 : Measurable fun g : Fin (k + 1) → ℝ ↦ (g i, fun j : Fin k ↦ g (i.succAbove j)) :=
      (measurable_pi_apply i).prodMk h1
    exact (hsec k).comp h2
  have hleft : ∫⁻ r, ∑ i : Fin r.1, Φ (r.2 i) (dropRing r i) ∂poissonClock ν =
      ∑' k, ringWeight ν k * ∫⁻ t, ∫⁻ g : Fin k → ℝ, Φ t ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) ∂ν := by
    rw [lintegral_poissonClock, tsum_eq_zero_add' ENNReal.summable]
    have h0 : ringWeight ν 0 * ∫⁻ g : Fin 0 → ℝ,
        ∑ i : Fin (⟨0, g⟩ : Reading).1, Φ ((⟨0, g⟩ : Reading).2 i) (dropRing ⟨0, g⟩ i)
          ∂Measure.pi (fun _ ↦ ν) = 0 := by
      have : ∀ g : Fin 0 → ℝ,
          ∑ i : Fin (⟨0, g⟩ : Reading).1, Φ ((⟨0, g⟩ : Reading).2 i) (dropRing ⟨0, g⟩ i) = 0 :=
        fun g ↦ Fin.sum_univ_zero _
      rw [lintegral_congr this, lintegral_zero, mul_zero]
    rw [h0, zero_add]
    refine tsum_congr fun k ↦ ?_
    rw [← ringWeight_succ ν k, mul_assoc]
    exact congrArg (ringWeight ν (k + 1) * ·) (hterm k)
  have hright : ∫⁻ t, ∫⁻ r, Φ t r ∂poissonClock ν ∂ν =
      ∑' k, ringWeight ν k * ∫⁻ t, ∫⁻ g : Fin k → ℝ, Φ t ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) ∂ν := by
    have h : ∀ t, ∫⁻ r, Φ t r ∂poissonClock ν =
        ∑' k, ringWeight ν k * ∫⁻ g : Fin k → ℝ, Φ t ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) :=
      fun t ↦ lintegral_poissonClock ν (Φ t)
    have hm : ∀ k, Measurable fun t ↦ ∫⁻ g : Fin k → ℝ, Φ t ⟨k, g⟩ ∂Measure.pi (fun _ ↦ ν) :=
      fun k ↦ (hsec k).lintegral_prod_right'
    rw [lintegral_congr h, lintegral_tsum fun k ↦ ((hm k).const_mul _).aemeasurable]
    exact tsum_congr fun k ↦ lintegral_const_mul _ (hm k)
  rw [hleft, hright]

end FiniteRangeExclusion.Growth.Line
