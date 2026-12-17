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

theorem fin_zero_ne_four : (0 : Fin 5) ≠ 4 := by decide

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

/-- The elementary matrix `e_{ij}(c)` has Thom shape when `i ≠ 5` and `j ≠ 1` (Thom's indices). -/
theorem isThomShape_transvection {i j : Fin 5} (hi : i ≠ 4) (hj : j ≠ 0) (c : R) :
    IsThomShape (Matrix.transvection i j c) := by
  constructor
  · intro k
    calc Matrix.transvection i j c k 0
        = ((1 : Matrix (Fin 5) (Fin 5) R) * Matrix.transvection i j c) k 0 := by
          rw [Matrix.one_mul]
      _ = (1 : Matrix (Fin 5) (Fin 5) R) k 0 :=
          Matrix.mul_transvection_apply_of_ne i j k 0 (Ne.symm hj) c 1
  · intro l
    calc Matrix.transvection i j c 4 l
        = (Matrix.transvection i j c * (1 : Matrix (Fin 5) (Fin 5) R)) 4 l := by
          rw [Matrix.mul_one]
      _ = (1 : Matrix (Fin 5) (Fin 5) R) 4 l :=
          Matrix.transvection_mul_apply_of_ne i j 4 l (Ne.symm hi) c 1

theorem transvection_apply_self {i j : Fin 5} (h : i ≠ j) (c : R) :
    Matrix.transvection i j c i j = c := by
  calc Matrix.transvection i j c i j
      = ((1 : Matrix (Fin 5) (Fin 5) R) * Matrix.transvection i j c) i j := by
        rw [Matrix.one_mul]
    _ = (1 : Matrix (Fin 5) (Fin 5) R) i j + c * (1 : Matrix (Fin 5) (Fin 5) R) i i :=
        Matrix.mul_transvection_apply_same i j i c 1
    _ = c := by rw [Matrix.one_apply_ne h, Matrix.one_apply_eq, mul_one, zero_add]

/-- `e_15(c)` commutes with every matrix of Thom shape (Thom, §2.1: it is central in `G_0`). -/
theorem transvection_comm_of_isThomShape {M : Matrix (Fin 5) (Fin 5) R} (hM : IsThomShape M)
    (c : R) :
    Matrix.transvection (0 : Fin 5) 4 c * M = M * Matrix.transvection (0 : Fin 5) 4 c := by
  ext a b
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 4
    · subst hb
      rw [Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_same, hM.row, hM.col,
        Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.transvection_mul_apply_same,
        Matrix.mul_transvection_apply_of_ne (0 : Fin 5) 4 (0 : Fin 5) b hb, hM.row,
        Matrix.one_apply_ne (Ne.symm hb), mul_zero, add_zero]
  · by_cases hb : b = 4
    · subst hb
      rw [Matrix.transvection_mul_apply_of_ne (0 : Fin 5) 4 a (4 : Fin 5) ha,
        Matrix.mul_transvection_apply_same, hM.col, Matrix.one_apply_ne ha, mul_zero, add_zero]
    · rw [Matrix.transvection_mul_apply_of_ne (0 : Fin 5) 4 a b ha,
        Matrix.mul_transvection_apply_of_ne (0 : Fin 5) 4 a b hb]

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

/-- The central transvections `a ↦ e_15(a)` of `G_0(R)` (Thom, §2.1). -/
def thomCentral : Multiplicative R →* thomG0 R where
  toFun a := ⟨⟨Matrix.transvection (0 : Fin 5) 4 (Multiplicative.toAdd a),
      Matrix.det_transvection_of_ne (0 : Fin 5) 4 fin_zero_ne_four _⟩,
    (mem_thomG0 R).2 (isThomShape_transvection fin_zero_ne_four fin_zero_ne_four.symm _)⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact Matrix.transvection_zero (0 : Fin 5) 4
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Matrix.transvection_mul_transvection_same (0 : Fin 5) 4 fin_zero_ne_four
      (Multiplicative.toAdd a) (Multiplicative.toAdd b)).symm

theorem thomCentral_comm (a : Multiplicative R) (g : thomG0 R) :
    thomCentral R a * g = g * thomCentral R a := by
  apply Subtype.ext
  apply Subtype.ext
  exact transvection_comm_of_isThomShape ((mem_thomG0 R).1 g.2) (Multiplicative.toAdd a)

end G0

section Quotient

variable (K : Type*) [CommRing K]

end Quotient

end GroupApproximation.Full.A2Endpoint
