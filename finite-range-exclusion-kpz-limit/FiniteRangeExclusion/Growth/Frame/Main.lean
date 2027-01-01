/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.Main
public import FiniteRangeExclusion.Growth.Corner.BoxTail
public import FiniteRangeExclusion.Growth.Energy.BoxEnd
public import FiniteRangeExclusion.Growth.Energy.BoxEnergy
public import FiniteRangeExclusion.Growth.Frame.Least
public import FiniteRangeExclusion.Growth.Frame.Several
public import FiniteRangeExclusion.Growth.Rings.Main
public import FiniteRangeExclusion.Growth.Sign.Forms
public import FiniteRangeExclusion.Growth.Squeeze.Equilibrium
public import FiniteRangeExclusion.Growth.Squeeze.Lower
public import FiniteRangeExclusion.Growth.Variance.Size
public import FiniteRangeExclusion.Growth.Variance.Steps

/-!
# Reversible moves and the size of a growing front: the results

The statements are in `Statement.lean`.  Here their proofs are put together; no hypothesis is left.

* `falls`: the correlation `J` of increasing functions goes down when the asymmetry or the rate of
  the reversible window moves goes up.
* `lower_squeeze`: with window moves `J` is not much smaller than for the exclusion process with a
  larger asymmetry.
* `equilibrium_squeeze`: in equilibrium at slope `0` the correlation `J` of test functions lies
  between its values for two exclusion processes, up to a small multiple of their size.
* `start_by_start`, `several_times`: from most corner starts the means under the rule with window
  moves are those of the exclusion process, if two exclusion processes have nearly the same means.
* `least_size`: the rule in which minima rise and nothing else happens fluctuates least. -/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth

/-- **`J` goes down when the asymmetry or the rate of the windows goes up**, in every box and at
every time. -/
theorem falls : Falls :=
  falls_of keeps_rising Corner.converges Sign.interpolation_of_rules Sign.forms_nonneg

/-- A window that is drawn anew is dominated by the exchange of neighbouring steps, up to a small
multiple of the energy. -/
theorem comparison : Comparison :=
  Compare.comparison_of_corner Corner.corner_mean_one

/-- **The lower half of the squeeze**, on one interval of time. -/
theorem lower_squeeze : LowerSqueeze :=
  Squeeze.lowerSqueeze_of keeps_rising Corner.converges Sign.interpolation_of_rules
    Sign.forms_nonneg (energy_bound Corner.converges) comparison falls

/-- **The squeeze in equilibrium at slope `0`.** -/
theorem equilibrium_squeeze : EquilibriumSqueeze :=
  Squeeze.equilibriumSqueeze_of falls lower_squeeze test_rises
    (flat_end_values Corner.corner_mean_one steps_spread) (size_from_j adjoint_rule)

/-- **The squeeze start by start.** -/
theorem start_by_start : StartByStart :=
  startByStart_of keeps_rising Corner.converges adjoint_rule falls lower_squeeze

/-- **The squeeze start by start, at several times.** -/
theorem several_times : SeveralTimes :=
  severalTimes_of keeps_rising Corner.converges adjoint_rule start_by_start

/-- **The rule in which minima rise and nothing else happens fluctuates least**, up to the constant
`4`. -/
theorem least_size : LeastSize :=
  leastSize_of falls test_rises (size_from_j adjoint_rule)

end FiniteRangeExclusion.Growth
