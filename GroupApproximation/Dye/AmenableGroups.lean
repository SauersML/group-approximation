import GroupApproximation.Dye.FolnerTowerExists
import GroupApproximation.Dye.FolnerTowerLimit
import GroupApproximation.Dye.OdometerOrbits

/-!
# No quantitative Dye theorem for infinite amenable groups

Every countably infinite amenable group has a free ergodic action on the `2`-adic integers with the
orbits of the odometer (`hasOdometerOrbits_of_isAmenable`).  D. Ornstein and B. Weiss proved more:
every free ergodic measure-preserving action of such a group on a standard probability space has,
up to null sets, the orbits of an action of `ℤ`.  Here one action is built, from almost invariant
finite subsets of the group.

With `noRateForGroupsWithOdometerOrbits` it follows that no infinite, finitely generated amenable
group has a common rate for its free ergodic actions (`noRateForGroup_of_isAmenable`).

For single transformations the nearest earlier statement known to us is due to A. M. Vershik (1973).
The header of `Main` quotes it and says why it does not imply the theorem there.
-/

namespace NoQuantitativeDye

open GroupApproximation.Amenability

variable {G : Type} [Group G]

/-- **One free ergodic action with the orbits of the odometer**, for every countably infinite
amenable group. -/
theorem hasOdometerOrbits_of_isAmenable [Countable G] [Infinite G] (h : IsAmenable G) :
    HasOdometerOrbits G := by
  obtain ⟨τ⟩ := nonempty_tower (cofinal_univ h)
  exact τ.hasOdometerOrbits

/-- **No quantitative Dye theorem for infinite amenable groups.**  If `G` is not finitely generated,
then `NoRateForGroup G` says nothing. -/
theorem noRateForGroup_of_isAmenable [Infinite G] (h : IsAmenable G) : NoRateForGroup G := by
  intro A hA
  have : Countable G := countable_of_closure hA
  exact noRateForGroupsWithOdometerOrbits G (hasOdometerOrbits_of_isAmenable h) A hA

end NoQuantitativeDye
