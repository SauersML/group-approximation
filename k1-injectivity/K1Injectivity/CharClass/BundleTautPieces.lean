/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinData

/-! # Complex vector bundles in the projection model, XXV: the tautological line on -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section TautPieces

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### On the zero section the tautological line is trivial -/

omit [DecidableEq ι] in
theorem trace_comap_zeroSectionProj_tautLine (p : Bundle X ι) (x : X) :
    (comap (zeroSectionProj p) (tautLine p.plusOne) x).trace = 1 :=
  trace_rankOneProj (infVec_mem_unitVectors (ι := ι))

omit [DecidableEq ι] in
theorem comap_zeroSectionProj_tautLine_diag (p : Bundle X ι) (x : X) :
    comap (zeroSectionProj p) (tautLine p.plusOne) x (Sum.inr ()) (Sum.inr ()) ≠ 0 := by
  show infPoint ι (Sum.inr ()) (Sum.inr ()) ≠ 0
  rw [infPoint, rankOneProj_apply]
  simp

/-- **On the zero section the tautological line is trivial.**  So the chart's
Euler-class field is the Euler class of a trivial line. -/
noncomputable def tautLineZeroSectionIso (p : Bundle X ι) :
    BundleIso (comap (zeroSectionProj p) (tautLine p.plusOne)) (triv X (Fin 1)) :=
  lineIso (comap (zeroSectionProj p) (tautLine p.plusOne))
    (trace_comap_zeroSectionProj_tautLine p) (Sum.inr ())
    (comap_zeroSectionProj_tautLine_diag p)

/-! ### The chart's homotopy inverse is the zero section -/

omit [DecidableEq ι] in
/-- **The homotopy inverse of the chart's equivalence to the base is the zero
section**, the mirror of `chartOpensHomotopyEquivBase_toFun_apply`.

Unlike the forward map this is not definitional on a consumer's side, because
the equivalence is assembled from `Homeomorph.symm`s and the `invFun` of a
`trans` composes those; so the `invFun` side needs the chart computation that
the `toFun` side does not.  Here it is one step: the chart sends the zero vector
of a fibre to the line spanned by the `Unit` coordinate, which is `infPoint`. -/
theorem chartOpensHomotopyEquivBase_invFun_apply (p : Bundle X ι) (x : X) :
    (((chartOpensHomotopyEquivBase p).invFun x : ↥(chartOpensSet p)) : Proj p.plusOne)
      = zeroSectionProj p x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact lineOf_of_mem_unitVectors infVec_mem_unitVectors

end TautPieces

end Bundle

end CharClass
end K1Injectivity
