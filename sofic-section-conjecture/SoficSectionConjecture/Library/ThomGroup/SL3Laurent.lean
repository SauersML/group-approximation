/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.PropertyT.IntegralColumnPlaneClosure
public import SoficSectionConjecture.Library.ThomGroup.SL3Euclid

/-!
# Property (T) for `SL_3(F_p[t,t⁻¹])`
-/

@[expose] public section

namespace GroupApproximation.Full.A2ThomT

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The transvection `slTrans i k h c`, viewed in `GL`, is
`elementaryUnit i k h c`. -/
theorem slTrans_toGL (i k : n) (h : i ≠ k) (c : R) :
    Matrix.SpecialLinearGroup.toGL (slTrans i k h c) = elementaryUnit i k h c :=
  Units.ext rfl

/-- The elementary group of `GL` lies in the image of `SL`. -/
theorem elementaryGroup_le_range_toGL :
    elementaryGroup n R ≤
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup n R →* Matrix.GeneralLinearGroup n R).range := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, k, h, c, rfl⟩
  exact MonoidHom.mem_range.2 ⟨slTrans i k h c, slTrans_toGL i k h c⟩

end General

section Laurent

variable {K : Type*} [Field K]

end Laurent

end GroupApproximation.Full.A2ThomT
