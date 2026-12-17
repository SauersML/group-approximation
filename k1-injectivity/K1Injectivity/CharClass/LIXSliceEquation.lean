/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXVBundle

/-! # The mapping torus on a polar slice -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-! ## 2. The slice equation -/

/-- **The mapping torus on the south polar slice is `0 ⊕ V`, on the nose.**  The clutching
field `G` is absent: the horizontal coordinate vanishes at the pole, so it is annihilated
before the block algebra runs. -/
theorem mappingTorus_lixSlice (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ)
    (m : baseM dd) :
    mappingTorus Vmat G circHoriz circHeight (southPole, m)
      = Matrix.fromBlocks 0 0 0 (Vmat m) :=
  mappingTorus_south circHoriz_southPole circHeight_southPole m

/-- The slice equation in the projective coordinate alone, which is the form the even side
consumes: over `Y`, at the marked sphere point, the restricted mapping torus is `0 ⊕ V`. -/
theorem mappingTorus_lixSlice_baseY (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ)
    (y : baseY dd) :
    mappingTorus Vmat G circHoriz circHeight (southPole, ((negEThree, y) : baseM dd))
      = Matrix.fromBlocks 0 0 0 (VmatY y) := by
  rw [mappingTorus_lixSlice G ((negEThree, y) : baseM dd)]
  rw [VmatY_eq ((negEThree, y) : baseM dd)]

/-! ## 3. The ranks match -/

theorem trace_mappingTorus_lixSlice (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ)
    (m : baseM dd) :
    Matrix.trace (mappingTorus Vmat G circHoriz circHeight (southPole, m))
      = (((∑ j, dd j : ℕ) + 3 : ℕ) : ℂ) := by
  rw [mappingTorus_lixSlice G m, trace_fromBlocks_gen, Matrix.trace_zero, zero_add,
    trace_Vmat]

end K1Injectivity.CharClass
