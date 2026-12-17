/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The two shears in `SL(2, ℤ)`

The matrices `upper = [1 1; 0 1]` and `lower = [1 0; 1 1]` generate a submonoid `shears` of `SL(2, ℤ)`. All its
elements have only entries that are not negative, so it does not contain the inverses of the two matrices.

With the matrix `quarter = [0 -1; 1 0]` of order 4 and the matrix `rot = [0 1; -1 -1]` of order 3 we have
`upper = quarter * rot` and `lower = quarter * quarter * (quarter * (rot * rot))`, and `quarter * quarter` is central.

The group is finitely generated, by a theorem of Mathlib, and residually finite, by reduction modulo `m`.
-/

@[expose] public section

set_option autoImplicit false

namespace KambitesQuestion54

/-- The group `SL(2, ℤ)`. -/
abbrev SL2Z : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The matrix `[0 -1; 1 0]`. -/
abbrev quarter : SL2Z :=
  ModularGroup.S

/-- The matrix `[1 1; 0 1]`. -/
abbrev upper : SL2Z :=
  ModularGroup.T

/-- The matrix `[1 0; 1 1]`. -/
def lower : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, 0; 1, 1] (by simp [Matrix.det_fin_two_of])

/-- The matrix `[0 1; -1 -1]`. -/
def rot : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![0, 1; -1, -1] (by simp [Matrix.det_fin_two_of])

/-- The matrix `[1 -1; 0 1]`. -/
def upperInv : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, -1; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- The matrix `[1 0; -1 1]`. -/
def lowerInv : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, 0; -1, 1] (by simp [Matrix.det_fin_two_of])

/-! ## Relations -/

theorem quarter_mul_rot : quarter * rot = upper := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem lower_eq : quarter * quarter * (quarter * (rot * rot)) = lower := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem rot_cube : rot * (rot * rot) = 1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem quarter_four : quarter * quarter * (quarter * quarter) = 1 := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem rot_comm : rot * (quarter * quarter) = quarter * quarter * rot := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem upper_inv : upper⁻¹ = upperInv := by
  refine inv_eq_of_mul_eq_one_left (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
  fin_cases i <;> fin_cases j <;> rfl

theorem lower_inv : lower⁻¹ = lowerInv := by
  refine inv_eq_of_mul_eq_one_left (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
  fin_cases i <;> fin_cases j <;> rfl

/-! ## The submonoid -/

/-- The matrices without negative entries. -/
def nonneg : Submonoid SL2Z where
  carrier := {g | ∀ i j, 0 ≤ g i j}
  one_mem' := by
    intro i j
    show (0 : ℤ) ≤ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    rw [Matrix.one_apply]
    by_cases h : i = j
    · rw [ite_eq_left h]
      exact zero_le_one
    · exact le_of_eq (ite_eq_right h).symm
  mul_mem' := by
    intro a b ha hb i j
    have ha' : ∀ i j, 0 ≤ a i j := ha
    have hb' : ∀ i j, 0 ≤ b i j := hb
    show (0 : ℤ) ≤ ((a : Matrix (Fin 2) (Fin 2) ℤ) * (b : Matrix (Fin 2) (Fin 2) ℤ)) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha' i k) (hb' k j)

/-- The submonoid that the two shears generate. -/
def shears : Submonoid SL2Z :=
  Submonoid.closure {upper, lower}

theorem upper_mem : upper ∈ shears :=
  Submonoid.subset_closure (Set.mem_insert _ _)

theorem lower_mem : lower ∈ shears :=
  Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem shears_le : shears ≤ nonneg := by
  refine Submonoid.closure_le.mpr fun g hg => ?_
  show ∀ i j, (0 : ℤ) ≤ g i j
  rcases Set.mem_insert_iff.mp hg with h | h
  · rw [h]
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [Set.mem_singleton_iff.mp h]
    intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem inv_upper_notMem : upper⁻¹ ∉ shears := by
  rw [upper_inv]
  intro h
  have h1 : ∀ i j, (0 : ℤ) ≤ upperInv i j := shears_le h
  exact absurd (h1 0 1) (by decide)

theorem inv_lower_notMem : lower⁻¹ ∉ shears := by
  rw [lower_inv]
  intro h
  have h1 : ∀ i j, (0 : ℤ) ≤ lowerInv i j := shears_le h
  exact absurd (h1 1 0) (by decide)

theorem shears_fg : Monoid.FG ↥shears :=
  (Monoid.fg_iff_submonoid_fg shears).mpr
    ((Submonoid.fg_iff shears).mpr ⟨{upper, lower}, rfl, (Set.finite_singleton _).insert _⟩)

/-! ## The group -/

theorem SL2Z_fg : Group.FG SL2Z :=
  Group.fg_iff.mpr ⟨{ModularGroup.S, ModularGroup.T}, SpecialLinearGroup.SL2Z_generators,
    (Set.finite_singleton _).insert _⟩

/-- Reduction modulo a large number keeps a matrix different from the identity. -/
theorem SL2Z_residuallyFinite : Group.ResiduallyFinite SL2Z := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  obtain ⟨i, j, hij⟩ : ∃ i j, g i j ≠ (1 : SL2Z) i j := by
    by_contra h
    refine hg (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    exact not_not.mp fun h1 => h ⟨i, j, h1⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = g i j - (1 : SL2Z) i j := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = d.natAbs := ⟨_, rfl⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin 2) (ZMod (m + 1)), inferInstance, inferInstance,
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m + 1))), fun h => ?_⟩
  have h1 : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m + 1))) g =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (m + 1))) 1 := by
    rw [h, map_one]
  have h2 : ((g i j : ℤ) : ZMod (m + 1)) = (((1 : SL2Z) i j : ℤ) : ZMod (m + 1)) :=
    congrArg (fun a : Matrix.SpecialLinearGroup (Fin 2) (ZMod (m + 1)) => a i j) h1
  have h3 : ((d : ℤ) : ZMod (m + 1)) = 0 := by
    rw [hd, Int.cast_sub, h2, sub_self]
  have h4 : ((m + 1 : ℕ) : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d (m + 1)).mp h3
  have h5 : d = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h4 ?_
    rw [Int.abs_eq_natAbs, ← hm]
    exact Int.ofNat_lt.mpr (Nat.lt_succ_self m)
  rw [hd] at h5
  exact hij (sub_eq_zero.mp h5)

end KambitesQuestion54
