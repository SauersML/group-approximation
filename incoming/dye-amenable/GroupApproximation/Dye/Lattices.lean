import GroupApproximation.Dye.OdometerOrbits
import GroupApproximation.Dye.Products

/-!
# No quantitative Dye theorem for the groups `ℤ ^ d`

For every `d ≥ 1`, every free ergodic action `S` of a finitely generated group on a standard
probability space and every `φ` that tends to infinity, the group `ℤ ^ d` has a free ergodic action
that is not `φ`-integrably orbit equivalent to `S` (`noRateForGroup_int_pow`).  Nothing is assumed:
the groups `ℤ ^ d` have the orbits of the odometer by `hasOdometerOrbits_int_pow`.
-/

namespace NoQuantitativeDye

/-- **No quantitative Dye theorem for `ℤ ^ d`, `d ≥ 1`.** -/
theorem noRateForGroup_int_pow (d : ℕ) : NoRateForGroup (Multiplicative (Fin (d + 1) → ℤ)) :=
  noRateForGroupsWithOdometerOrbits _ (hasOdometerOrbits_int_pow d)

end NoQuantitativeDye
