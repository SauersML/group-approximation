import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Group.Lattice
import GroupApproximation.KExclusion.Equilibrium.Statement

/-!
# Rows of particles: small facts

Some facts about means of bounded functions, and about the shift of rows `ℤ → ℕ`.  They are used in
all files on equilibria.
-/

set_option autoImplicit false

open Filter MeasureTheory Set

namespace GroupApproximation.KExclusion.Equilibrium

/-! ### Means of bounded functions -/

section Bounded

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}

/-- A measurable function with a bound is integrable. -/
theorem integrable_of_abs_le [IsFiniteMeasure m] {g : α → ℝ} (hg : AEStronglyMeasurable g m)
    {C : ℝ} (hC : ∀ᵐ x ∂m, |g x| ≤ C) : Integrable g m :=
  (integrable_const C).mono' hg hC

/-- The mean of a function with a bound has the same bound. -/
theorem abs_integral_le_of_ae [IsProbabilityMeasure m] {g : α → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂m, |g x| ≤ C) : |∫ x, g x ∂m| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := m) (f := g) (C := C) hC
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem abs_integral_le_of_abs_le [IsProbabilityMeasure m] {g : α → ℝ} {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : |∫ x, g x ∂m| ≤ C :=
  abs_integral_le_of_ae (Eventually.of_forall hC)

theorem ae_mem_of_compl_null {Q : Set α} (h : m Qᶜ = 0) : ∀ᵐ x ∂m, x ∈ Q :=
  (measure_eq_zero_iff_ae_notMem.1 h).mono fun _ hx ↦ notMem_compl_iff.1 hx

/-- The probability of an event is the mean of its probability for a given first entry. -/
theorem real_prod_eq_integral [IsFiniteMeasure m] {n : Measure β} [IsFiniteMeasure n]
    {E : Set (α × β)} (hE : MeasurableSet E) :
    (m.prod n).real E = ∫ x, n.real {y | (x, y) ∈ E} ∂m := by
  have h := integral_prod (μ := m) (ν := n) (E.indicator fun _ ↦ (1 : ℝ))
    ((integrable_const (1 : ℝ)).indicator hE)
  have h1 : ∫ z, E.indicator (fun _ ↦ (1 : ℝ)) z ∂m.prod n = (m.prod n).real E :=
    integral_indicator_one hE
  rw [← h1, h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact integral_indicator_one (measurable_prodMk_left hE)

theorem measurable_real_prodMk {n : Measure β} [IsFiniteMeasure n] {E : Set (α × β)}
    (hE : MeasurableSet E) : Measurable fun x ↦ n.real {y | (x, y) ∈ E} :=
  (measurable_measure_prodMk_left hE).ennreal_toReal

end Bounded

/-! ### The shift -/

theorem continuous_shift : Continuous shift :=
  continuous_pi fun i ↦ continuous_apply (i + 1)

theorem measurable_shift : Measurable shift :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i + 1)

theorem measurable_entry (i : ℤ) : Measurable fun x : ℤ → ℕ ↦ (x i : ℝ) :=
  (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply i)

end GroupApproximation.KExclusion.Equilibrium
