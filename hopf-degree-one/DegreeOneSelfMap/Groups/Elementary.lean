/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Elementary matrices

The elementary matrices over a ring and the relations between them.
-/

@[expose] public section

set_option autoImplicit false

section

namespace DegreeOneSelfMap

open scoped BigOperators commutatorElement

section Basic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

theorem single_mul_self_eq_zero (i j : ι) (h : i ≠ j) (a : R) :
    Matrix.single i j a * Matrix.single i j a = 0 :=
  Matrix.single_mul_single_of_ne (c := a) i j i h.symm a

/-- The elementary matrix `x_{ij}(a)`, with its inverse written explicitly. -/
def elementaryUnit (i j : ι) (h : i ≠ j) (a : R) : (Matrix ι ι R)ˣ where
  val := 1 + Matrix.single i j a
  inv := 1 - Matrix.single i j a
  val_inv := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]
  inv_val := by
    have hx := single_mul_self_eq_zero i j h a
    noncomm_ring [hx]

@[simp] theorem elementaryUnit_zero (i j : ι) (h : i ≠ j) :
    elementaryUnit (R := R) i j h 0 = 1 := by
  apply Units.ext
  simp [elementaryUnit]

theorem elementaryUnit_mul (i j : ι) (h : i ≠ j) (a b : R) :
    elementaryUnit i j h a * elementaryUnit i j h b = elementaryUnit i j h (a + b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single i j b) =
    1 + Matrix.single i j (a + b)
  have hab : Matrix.single i j a * Matrix.single i j b = 0 :=
    Matrix.single_mul_single_of_ne (c := a) i j i h.symm b
  rw [Matrix.single_add]
  noncomm_ring [hab]

theorem elementaryUnit_injective (i j : ι) (h : i ≠ j) :
    Function.Injective (elementaryUnit (R := R) i j h) := by
  intro a b hab
  have he := congrArg (fun z : (Matrix ι ι R)ˣ ↦ (z : Matrix ι ι R) i j) hab
  simpa [elementaryUnit, Matrix.one_apply, h] using he

/-- `EL_ι(R)`. -/
def elementaryGroup (ι R : Type*) [Fintype ι] [DecidableEq ι] [Ring R] :
    Subgroup (Matrix ι ι R)ˣ :=
  Subgroup.closure
    {z | ∃ (i j : ι) (h : i ≠ j) (a : R), elementaryUnit i j h a = z}

theorem elementaryUnit_mem (i j : ι) (h : i ≠ j) (a : R) :
    elementaryUnit i j h a ∈ elementaryGroup ι R :=
  Subgroup.subset_closure ⟨i, j, h, a, rfl⟩

/-- **Whitehead's identity in general rank**: the elementary commutator
identity `[x_{ij}(a), x_{jk}(b)] = x_{ik}(ab)`. -/
theorem elementaryUnit_commutator (i j k : ι)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅elementaryUnit i j hij a, elementaryUnit j k hjk b⁆ =
      elementaryUnit i k hik (a * b) := by
  apply Units.ext
  change
    (1 + Matrix.single i j a) * (1 + Matrix.single j k b) *
      (1 - Matrix.single i j a) * (1 - Matrix.single j k b) =
      1 + Matrix.single i k (a * b)
  have hxx := single_mul_self_eq_zero i j hij a
  have hyy := single_mul_self_eq_zero j k hjk b
  have hyx : Matrix.single j k b * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := b) j k i hik.symm a
  have hxy : Matrix.single i j a * Matrix.single j k b =
      Matrix.single i k (a * b) :=
    Matrix.single_mul_single_same (c := a) i j k b
  have hzx : Matrix.single i k (a * b) * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := a * b) i k i hik.symm a
  have hzy : Matrix.single i k (a * b) * Matrix.single j k b = 0 :=
    Matrix.single_mul_single_of_ne (c := a * b) i k j hjk.symm b
  have hzz := single_mul_self_eq_zero i k hik (a * b)
  noncomm_ring [hxx, hyy, hyx, hxy, hzx, hzy, hzz]

end Basic

end DegreeOneSelfMap

end

section

namespace DegreeOneSelfMap

open scoped commutatorElement

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

/-- An elementary matrix bundled as an element of the elementary group. -/
def elementaryRoot (i j : I) (hij : i ≠ j) (a : R) : elementaryGroup I R :=
  ⟨elementaryUnit i j hij a, elementaryUnit_mem i j hij a⟩

@[simp] theorem elementaryRoot_val (i j : I) (hij : i ≠ j) (a : R) :
    (elementaryRoot i j hij a : (Matrix I I R)ˣ) = elementaryUnit i j hij a := rfl

@[simp] theorem elementaryRoot_zero (i j : I) (hij : i ≠ j) :
    elementaryRoot (R := R) i j hij 0 = 1 := by
  apply Subtype.ext
  exact elementaryUnit_zero i j hij

theorem elementaryRoot_mul (i j : I) (hij : i ≠ j) (a b : R) :
    elementaryRoot i j hij a * elementaryRoot i j hij b =
      elementaryRoot i j hij (a + b) := by
  apply Subtype.ext
  exact elementaryUnit_mul i j hij a b

@[simp] theorem elementaryRoot_neg (i j : I) (hij : i ≠ j) (a : R) :
    elementaryRoot i j hij (-a) = (elementaryRoot i j hij a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [elementaryRoot_mul]
  simp

/-- Root groups in non-addable positions commute. -/
theorem elementaryUnit_commute_of_ne
    (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (elementaryUnit i j hij a) (elementaryUnit k l hkl b) := by
  apply Units.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single k l b) =
    (1 + Matrix.single k l b) * (1 + Matrix.single i j a)
  have hxy : Matrix.single i j a * Matrix.single k l b = 0 :=
    Matrix.single_mul_single_of_ne (c := a) i j k hjk b
  have hyx : Matrix.single k l b * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (c := b) k l i hli a
  noncomm_ring [hxy, hyx]

theorem elementaryRoot_commute_of_ne
    (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (elementaryRoot i j hij a) (elementaryRoot k l hkl b) := by
  apply Subtype.ext
  exact (elementaryUnit_commute_of_ne i j k l hij hkl hjk hli a b).eq

/-- The Steinberg commutator relation, bundled inside the elementary group. -/
theorem elementaryRoot_commutator (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅elementaryRoot i j hij a, elementaryRoot j k hjk b⁆ =
      elementaryRoot i k hik (a * b) := by
  apply Subtype.ext
  exact elementaryUnit_commutator i j k hij hjk hik a b

end DegreeOneSelfMap

end
