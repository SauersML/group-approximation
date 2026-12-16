/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TypeA2.Witness
public import TypeA2.SemidirectFinitePresentation
public import TypeA2.GeometricF

/-!
# The witness group is finitely presented

`WitnessGroup = geoF 0 ⋊ FreeGroup (Fin 2)` is finitely presented, because `geoF 0` is
(`HigmanThompson.geoF_isFinitelyPresented`) and a semidirect product of a finitely presented
group by a finitely generated free group is.
-/

@[expose] public section

namespace GroupApproximation.TypeA2

open HigmanThompson

theorem witnessGroup_isFinitelyPresented : Group.IsFinitelyPresented WitnessGroup :=
  haveI := geoF_isFinitelyPresented 0
  isFinitelyPresented_semidirectProduct_freeGroup _

end GroupApproximation.TypeA2
