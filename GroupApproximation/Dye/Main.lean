import GroupApproximation.Dye.Construct
import GroupApproximation.Dye.Contradiction
import GroupApproximation.Dye.Factor

/-!
# There is no quantitative Dye theorem

`noRateForExtensions`: for every `φ` that tends to infinity there is an ergodic extension of the
`2`-adic odometer that is not `φ`-integrably orbit equivalent to it.
`noRateForDye`: so no nondecreasing unbounded `φ` works for all pairs of ergodic transformations.

The definitions are in `Statement.lean`.  The proof: choose the run lengths `2 ^ R t` and the sizes
of tiles `2 ^ U t` between them, so far apart that `φ` cannot cross a gap (`exists_speeds`), and let
`T` be the transformation with these runs (`exists_typeModel`).  Suppose that there is an integrable
orbit equivalence.  Compare the types of `x` and of `x + w`, where `w` is divisible by a high power
of `2`.

* At a fixed level `i₀` they agree for most `x`, since the translation by `w` is close to the
  identity (`exists_forall_measureReal_ne_le`).
* At a high level they agree for few `x`, for some `w` (`exists_measureReal_eq_le`).
* From one level to the next the measure of agreement grows only by a small number, and the sum of
  these numbers is small (`Link.measureReal_agree_le_add`).
-/

open Filter Finset MeasureTheory
open scoped NNReal Topology

namespace NoQuantitativeDye

/-! ## The theorems -/

theorem odometerIsErgodic : OdometerIsErgodic :=
  ⟨inferInstance, inferInstance, ergodic_odometer⟩

/-- **For every `φ` that tends to infinity there is an ergodic extension of the `2`-adic odometer
that is not `φ`-integrably orbit equivalent to it.** -/
theorem noRateForExtensions : NoRateForExtensions := by
  intro φ hφ
  obtain ⟨R, U, s, D, h⟩ := exists_speeds φ hφ gap
  have hR : ∀ t, R t + t < R (t + 1) := by
    intro t
    have h1 : 2 ^ (R t + t) ≤ 2 ^ U t := by
      refine le_trans ?_ (h.mul_run_le t)
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact ((Nat.pow_le_pow_iff_right Nat.one_lt_two).1 h1).trans_lt (h.size_lt t)
  obtain ⟨M, hM⟩ := exists_typeModel hR
  refine ⟨M.Y, M.meas, M.borel, M.ν, M.prob,
    nullSingletonClass_of_tower M.mp M.measurable_π M.π_T, M.T, M.π, hM,
    measurePreserving_factor M.mp M.measurable_π M.π_T, Eventually.of_forall M.π_T, fun hOE ↦ ?_⟩
  obtain ⟨E⟩ := exists_link hOE
  exact E.false_of_speeds h hR

/-- **For every `φ` that tends to infinity there is an ergodic transformation that is not
`φ`-integrably orbit equivalent to the `2`-adic odometer.** -/
theorem noRateForOdometer : NoRateForOdometer := by
  intro φ hφ
  obtain ⟨Y, h1, h2, ν, h3, h4, T, _, hT, _, _, hOE⟩ := noRateForExtensions φ hφ
  exact ⟨Y, h1, h2, ν, h3, h4, T, hT, hOE⟩

/-- **No quantitative Dye theorem.**  No nondecreasing unbounded `φ` works for all pairs of ergodic
transformations of standard probability spaces without atoms. -/
theorem noRateForDye : NoRateForDye := by
  intro φ hmono hunb hφ
  have htop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun b ↦ ?_
    by_contra hcon
    refine hunb ⟨b, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact (not_le.1 fun hle ↦ hcon ⟨a, hle⟩).le
  obtain ⟨Y, _, _, ν, _, _, T, hT, hOE⟩ := noRateForOdometer φ htop
  exact hOE (hφ ℤ_[2] Y haar ν odometer T ergodic_odometer hT)

end NoQuantitativeDye
