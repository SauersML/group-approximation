import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import GroupApproximation.KExclusion.Equilibrium.Rows

/-!
# Evenly spread rows with a law that the shift keeps

For a density `ρ` and a number `u` put `⌊ρ * (i + 1) + u⌋ - ⌊ρ * i + u⌋` particles at the place `i`.
Then the number of particles in `k` neighbouring places differs from `ρ * k` by at most one.  To
shift the row is to replace `u` by `u + ρ`, and `u + 1` gives the same row as `u`.  So if `u` is
chosen at random, evenly between `0` and `1`, then the shift keeps the law of the row.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction

namespace GroupApproximation.KExclusion.Equilibrium

/-- The evenly spread row with the density `ρ` that begins at `u`. -/
noncomputable def evenRow (ρ u : ℝ) (i : ℤ) : ℕ :=
  (⌊ρ * ((i + 1 : ℤ) : ℝ) + u⌋ - ⌊ρ * (i : ℝ) + u⌋).toNat

theorem evenRow_cast {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ) (i : ℤ) :
    (evenRow ρ u i : ℤ) = ⌊ρ * ((i + 1 : ℤ) : ℝ) + u⌋ - ⌊ρ * (i : ℝ) + u⌋ := by
  refine Int.toNat_of_nonneg (sub_nonneg.2 (Int.floor_le_floor ?_))
  push_cast
  linarith

theorem evenRow_le {ρ : ℝ} {K : ℕ} (hρ : 0 ≤ ρ) (hK : ρ ≤ K) (u : ℝ) (i : ℤ) :
    evenRow ρ u i ≤ K := by
  have h1 : ⌊ρ * ((i + 1 : ℤ) : ℝ) + u⌋ ≤ ⌊ρ * (i : ℝ) + u + (K : ℕ)⌋ := by
    refine Int.floor_le_floor ?_
    push_cast
    linarith
  rw [Int.floor_add_natCast] at h1
  have h2 := evenRow_cast hρ u i
  omega

theorem sum_evenRow {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ) (a : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (evenRow ρ u (a + j) : ℤ) =
      ⌊ρ * ((a + k : ℤ) : ℝ) + u⌋ - ⌊ρ * (a : ℝ) + u⌋ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, evenRow_cast hρ]
    have h1 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by
      push_cast
      ring
    rw [h1]
    ring

/-- In `k` neighbouring places there are `ρ * k` particles, up to one. -/
theorem abs_sum_evenRow_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (u : ℝ) (a : ℤ) (k : ℕ) :
    |∑ j ∈ Finset.range k, (evenRow ρ u (a + j) : ℝ) - ρ * k| ≤ 1 := by
  have h1 : ∑ j ∈ Finset.range k, (evenRow ρ u (a + j) : ℝ) =
      (⌊ρ * ((a + k : ℤ) : ℝ) + u⌋ : ℝ) - ⌊ρ * (a : ℝ) + u⌋ := by
    have h := congrArg (Int.cast (R := ℝ)) (sum_evenRow hρ u a k)
    push_cast at h ⊢
    exact h
  have h2 := Int.floor_le (ρ * ((a + k : ℤ) : ℝ) + u)
  have h3 := Int.lt_floor_add_one (ρ * ((a + k : ℤ) : ℝ) + u)
  have h4 := Int.floor_le (ρ * (a : ℝ) + u)
  have h5 := Int.lt_floor_add_one (ρ * (a : ℝ) + u)
  have h6 : ρ * ((a + k : ℤ) : ℝ) = ρ * a + ρ * k := by
    push_cast
    ring
  rw [h1, abs_le]
  constructor <;> linarith

theorem shift_evenRow (ρ u : ℝ) : shift (evenRow ρ u) = evenRow ρ (u + ρ) := by
  funext i
  have h1 : ρ * ((i + 1 + 1 : ℤ) : ℝ) + u = ρ * ((i + 1 : ℤ) : ℝ) + (u + ρ) := by
    push_cast
    ring
  have h2 : ρ * ((i + 1 : ℤ) : ℝ) + u = ρ * (i : ℝ) + (u + ρ) := by
    push_cast
    ring
  change (⌊ρ * ((i + 1 + 1 : ℤ) : ℝ) + u⌋ - ⌊ρ * ((i + 1 : ℤ) : ℝ) + u⌋).toNat = _
  rw [h1, h2]
  rfl

theorem periodic_evenRow (ρ : ℝ) : Function.Periodic (evenRow ρ) 1 := by
  intro u
  funext i
  unfold evenRow
  rw [← add_assoc, ← add_assoc, Int.floor_add_one, Int.floor_add_one, add_sub_add_right_eq_sub]

theorem measurable_evenRow (ρ : ℝ) : Measurable (evenRow ρ) := by
  refine measurable_pi_lambda _ fun i ↦ ?_
  have h1 : Measurable fun u : ℝ ↦ ⌊ρ * ((i + 1 : ℤ) : ℝ) + u⌋ - ⌊ρ * (i : ℝ) + u⌋ :=
    (measurable_const.add measurable_id).floor.sub (measurable_const.add measurable_id).floor
  exact (Measurable.of_discrete (f := Int.toNat)).comp h1

/-- **For every density in `[0, K]` there is a random row that the shift keeps in law, with at most
`K` particles at each place and `ρ * k` particles in `k` neighbouring places, up to one.** -/
theorem exists_even_start {ρ : ℝ} {K : ℕ} (hρ : 0 ≤ ρ) (hK : ρ ≤ K) :
    ∃ μ : Measure (ℤ → ℕ), IsProbabilityMeasure μ ∧ μ.map shift = μ ∧
      ∀ᵐ x ∂μ, (∀ i, x i ≤ K) ∧
        ∀ (a : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (x (a + j) : ℝ) - ρ * k| ≤ 1 := by
  have hm := measurable_evenRow ρ
  have hv : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have hμ : IsProbabilityMeasure ((volume.restrict (Ioc (0 : ℝ) 1)).map (evenRow ρ)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨(volume.restrict (Ioc (0 : ℝ) 1)).map (evenRow ρ), hμ, ?_, ?_⟩
  · have hμ' : IsProbabilityMeasure
        (((volume.restrict (Ioc (0 : ℝ) 1)).map (evenRow ρ)).map shift) :=
      Measure.isProbabilityMeasure_map measurable_shift.aemeasurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hf := f.continuous.stronglyMeasurable
    have hp : Function.Periodic (fun u ↦ f (evenRow ρ u)) 1 := fun u ↦
      congrArg f (periodic_evenRow ρ u)
    calc ∫ x, f x ∂((volume.restrict (Ioc (0 : ℝ) 1)).map (evenRow ρ)).map shift
        = ∫ x, f (shift x) ∂(volume.restrict (Ioc (0 : ℝ) 1)).map (evenRow ρ) :=
          integral_map measurable_shift.aemeasurable hf.aestronglyMeasurable
      _ = ∫ u in Ioc (0 : ℝ) 1, f (shift (evenRow ρ u)) :=
          integral_map hm.aemeasurable
            (hf.comp_measurable measurable_shift).aestronglyMeasurable
      _ = ∫ u in (0 : ℝ)..1, f (evenRow ρ (u + ρ)) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          simp only [shift_evenRow]
      _ = ∫ u in (0 + ρ)..(1 + ρ), f (evenRow ρ u) :=
          intervalIntegral.integral_comp_add_right (fun u ↦ f (evenRow ρ u)) ρ
      _ = ∫ u in ρ..(ρ + 1), f (evenRow ρ u) := by rw [zero_add, add_comm 1 ρ]
      _ = ∫ u in (0 : ℝ)..(0 + 1), f (evenRow ρ u) := hp.intervalIntegral_add_eq ρ 0
      _ = ∫ u in Ioc (0 : ℝ) 1, f (evenRow ρ u) := by
          rw [zero_add, intervalIntegral.integral_of_le zero_le_one]
      _ = ∫ x, f x ∂(volume.restrict (Ioc (0 : ℝ) 1)).map (evenRow ρ) :=
          (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
  · have hset : MeasurableSet {x : ℤ → ℕ | (∀ i, x i ≤ K) ∧
        ∀ (a : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (x (a + j) : ℝ) - ρ * k| ≤ 1} := by
      refine measurableSet_setOf.2 (Measurable.and ?_ ?_)
      · exact Measurable.forall fun i ↦
          measurableSet_setOf.1 (measurableSet_le (measurable_pi_apply i) measurable_const)
      · refine Measurable.forall fun a ↦ Measurable.forall fun k ↦ ?_
        have h1 : Measurable fun x : ℤ → ℕ ↦ ∑ j ∈ Finset.range k, (x (a + j) : ℝ) :=
          Finset.measurable_fun_sum _ fun j _ ↦ measurable_entry (a + j)
        exact measurableSet_setOf.1
          (measurableSet_le (h1.sub_const (ρ * k)).abs measurable_const)
    exact (ae_map_iff hm.aemeasurable hset).2 (Eventually.of_forall fun u ↦
      ⟨evenRow_le hρ hK u, abs_sum_evenRow_sub_le hρ u⟩)

end GroupApproximation.KExclusion.Equilibrium
