/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Limit

/-!
# The equilibrium theorem from TASEP's fixed starts

The equilibrium statement for all exclusion processes of finite range follows from two facts about
the totally asymmetric process: the limit objects exist, and it converges from every fixed start.
-/

@[expose] public section

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

theorem equilibriumStatement_of_tasepStarts (hK : KPZExists)
    (H : EveryStartAt (Finsupp.single 1 1)) : ExclusionEquilibriumStatement :=
  Bridge.equilibriumStatement_of_tasep hK (equilibriumLimit_tasep H)

end FiniteRangeExclusion.Donsker
