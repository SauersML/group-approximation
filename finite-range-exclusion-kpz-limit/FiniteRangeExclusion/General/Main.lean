/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Equilibrium
public import FiniteRangeExclusion.Donsker.EquilibriumOne
public import FiniteRangeExclusion.Tasep.EveryStart

/-!
# The rules `L + V` from equilibrium
-/

@[expose] public section

namespace FiniteRangeExclusion

/-- TASEP from equilibrium. -/
theorem tasep_equilibriumLimit : EquilibriumLimit (exclusion Bridge.tasep) 1 := by
  have d : drift Bridge.tasep = 1 := Bridge.drift_tasep
  have h := Donsker.equilibriumLimit_of_oneTime (p := Bridge.tasep) Tasep.everyStartN_one
    (d ▸ one_pos)
  rwa [d] at h

/-- **The rules `L + V` from equilibrium** and from densities against it. -/
theorem generalEquilibriumStatement : GeneralEquilibriumStatement :=
  Bridge.Dep.generalEquilibriumStatement_of_tasep tasep_equilibriumLimit

end FiniteRangeExclusion
