/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Thom's group, and why it is not simple

The group is from A. Thom, *Examples of hyperlinear groups without factorization property*
(arXiv:0810.2180), Section 2.1.
-/

@[expose] public section

namespace GroupApproximation.Full.A2Endpoint

section Shape

variable {R : Type*} [CommRing R]

/-- Thom's shape (Thom, §2.1): first column `e_1` and last row `e_5ᵀ`. -/
structure IsThomShape (M : Matrix (Fin 5) (Fin 5) R) : Prop where
  col : ∀ i, M i 0 = (1 : Matrix (Fin 5) (Fin 5) R) i 0
  row : ∀ j, M 4 j = (1 : Matrix (Fin 5) (Fin 5) R) 4 j

theorem IsThomShape.mul {M N : Matrix (Fin 5) (Fin 5) R} (hM : IsThomShape M)
    (hN : IsThomShape N) : IsThomShape (M * N) := by
  constructor
  · intro i
    calc (M * N) i 0 = (M * (1 : Matrix (Fin 5) (Fin 5) R)) i 0 := by
          simp only [Matrix.mul_apply, hN.col]
      _ = (1 : Matrix (Fin 5) (Fin 5) R) i 0 := by rw [Matrix.mul_one, hM.col]
  · intro j
    calc (M * N) 4 j = ((1 : Matrix (Fin 5) (Fin 5) R) * N) 4 j := by
          simp only [Matrix.mul_apply, hM.row]
      _ = (1 : Matrix (Fin 5) (Fin 5) R) 4 j := by rw [Matrix.one_mul, hN.row]

/-- A two-sided inverse of a matrix of Thom shape has Thom shape. -/
theorem IsThomShape.of_mul_eq_one {M N : Matrix (Fin 5) (Fin 5) R} (hM : IsThomShape M)
    (h1 : N * M = 1) (h2 : M * N = 1) : IsThomShape N := by
  constructor
  · intro i
    calc N i 0 = (N * (1 : Matrix (Fin 5) (Fin 5) R)) i 0 := by rw [Matrix.mul_one]
      _ = (N * M) i 0 := by simp only [Matrix.mul_apply, hM.col]
      _ = (1 : Matrix (Fin 5) (Fin 5) R) i 0 := by rw [h1]
  · intro j
    calc N 4 j = ((1 : Matrix (Fin 5) (Fin 5) R) * N) 4 j := by rw [Matrix.one_mul]
      _ = (M * N) 4 j := by simp only [Matrix.mul_apply, hM.row]
      _ = (1 : Matrix (Fin 5) (Fin 5) R) 4 j := by rw [h2]

end Shape

section G0

variable (R : Type*) [CommRing R]

/-- Thom's `G_0(R)` (Thom, §2.1): the matrices in `SL_5(R)` with first column `e_1` and last row
`e_5ᵀ`. -/
def thomG0 : Subgroup (Matrix.SpecialLinearGroup (Fin 5) R) where
  carrier := {g | IsThomShape g.1}
  mul_mem' := by
    intro a b ha hb
    have ha' : IsThomShape a.1 := ha
    have hb' : IsThomShape b.1 := hb
    show IsThomShape (a.1 * b.1)
    exact ha'.mul hb'
  one_mem' := by
    show IsThomShape (1 : Matrix (Fin 5) (Fin 5) R)
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  inv_mem' := by
    intro a ha
    have ha' : IsThomShape a.1 := ha
    have h1 : (a⁻¹).1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
    have h2 : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
    exact ha'.of_mul_eq_one h1 h2

theorem mem_thomG0 {g : Matrix.SpecialLinearGroup (Fin 5) R} : g ∈ thomG0 R ↔ IsThomShape g.1 :=
  Iff.rfl

end G0

section Quotient

variable (K : Type*) [CommRing K]

end Quotient

end GroupApproximation.Full.A2Endpoint
