/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.CStarMatrixBlockInclusion
public import K1Injectivity.Analysis.CStarUnitaryComponent

/-! # Topological `K_1` of a unital C-star algebra -/

@[expose] public section

namespace K1Injectivity

universe u

noncomputable section

section OneByOne

variable (A : Type u) [CStarAlgebra A]

/-- The star monoid homomorphism `A →⋆* M_1(A)` sending `a` to the 1×1 matrix `(a)`.

Mathlib has this as a star algebra equivalence, `CStarMatrix.toOneByOne`; only the monoid and
star structure are needed here, and writing it out keeps the coercion definitional. -/
def toOneByOneHom : A →⋆* CStarMat 1 A where
  toFun a := fun _ _ => a
  map_one' := by
    ext i j
    rw [CStarMatrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
  map_mul' a b := by
    ext i j
    exact ((CStarMatrix.mul_apply (M := (fun _ _ => a : CStarMat 1 A))
      (N := (fun _ _ => b : CStarMat 1 A)) (i := i) (k := j)).trans (Fin.sum_univ_one _)).symm
  map_star' a := by
    ext i j
    exact (CStarMatrix.star_apply (f := (fun _ _ => a : CStarMat 1 A)) (i := i) (j := j)).symm

@[simp] theorem toOneByOneHom_apply (a : A) (i j : Fin 1) : toOneByOneHom A a i j = a := rfl

/-- `U(A) →* U(M_1(A))`, the unitary group of the 1×1 matrix identification. -/
def unitaryOneByOne : unitary A →* unitary (CStarMat 1 A) :=
  (Unitary.map (toOneByOneHom A)).toMonoidHom

@[simp] theorem coe_unitaryOneByOne (v : unitary A) :
    ((unitaryOneByOne A v : unitary (CStarMat 1 A)) : CStarMat 1 A)
      = toOneByOneHom A (v : A) := rfl

end OneByOne

end

end K1Injectivity
