import GroupApproximation.Taut.Kazhdan.MeasureEquivalence
import GroupApproximation.Taut.Kazhdan.PlaneMain

set_option autoImplicit false

/-!
# Property (T) for groups that are measure equivalent to lattices of the Cayley hyperbolic plane

Every lattice in the isometry group of the Cayley hyperbolic plane has property (T)
(`hasKazhdanPropertyT_of_isLattice_cayleyIsom`), and property (T) is invariant under measure
equivalence (`MeasureEquivalent.hasKazhdanPropertyT_left`). So every countable group that is measure
equivalent to such a lattice has property (T). For the lattices the theorem is due to B. Kostant and
D. Kazhdan, the invariance to A. Furman, Ann. of Math. 150 (1999), Corollary 1.4.
-/

open MeasureTheory

namespace GroupApproximation.Taut.Kazhdan

open Plane

/-- **Every countable group that is measure equivalent to a lattice** in the isometry group of the
Cayley hyperbolic plane **has property (T).** -/
theorem hasKazhdanPropertyT_of_measureEquivalent_cayleyIsom (μ : Measure CayleyIsom)
    [μ.IsHaarMeasure] (Λ : Type) [Group Λ] [Countable Λ] {Δ : Subgroup CayleyIsom}
    (hΔ : Couplings.IsLattice μ Δ) (h : MeasureEquivalent Λ Δ) : HasKazhdanPropertyT.{0, 0} Λ := by
  haveI : Countable Δ := Couplings.countable_of_discrete hΔ.discrete
  exact h.hasKazhdanPropertyT_left (hasKazhdanPropertyT_of_isLattice_cayleyIsom μ hΔ)

end GroupApproximation.Taut.Kazhdan
