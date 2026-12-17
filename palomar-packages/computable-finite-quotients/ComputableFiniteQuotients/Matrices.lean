/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.Ring

/-!
# A product of two free groups in `SL(4, ℤ)`

The matrices `up = (1 2; 0 1)` and `low = (1 0; 2 1)` generate a free group (`pair_injective`).
This is the usual ping-pong argument; the sets are given by linear inequalities for the first column
of a matrix.  Two such groups in the two diagonal blocks give an injective homomorphism from
`F₂ × F₂` to `SL(4, ℤ)` (`embed_injective`).
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows
namespace Matrices

open scoped MatrixGroups Pointwise

/-! ## Two matrices that generate a free group -/

/-- The matrix `(1 2; 0 1)`. -/
def up : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- The matrix `(1 0; 2 1)`. -/
def low : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- The two matrices as a family. -/
def pair : Fin 2 → SL(2, ℤ) := ![up, low]

theorem up_mul (g : SL(2, ℤ)) :
    (up * g) 0 0 = g 0 0 + 2 * g 1 0 ∧ (up * g) 1 0 = g 1 0 := by
  constructor
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (1 : ℤ) * g 0 0 + 2 * g 1 0 = _
    ring
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (0 : ℤ) * g 0 0 + 1 * g 1 0 = _
    ring

theorem low_mul (g : SL(2, ℤ)) :
    (low * g) 0 0 = g 0 0 ∧ (low * g) 1 0 = g 1 0 + 2 * g 0 0 := by
  constructor
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (1 : ℤ) * g 0 0 + 0 * g 1 0 = _
    ring
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change (2 : ℤ) * g 0 0 + 1 * g 1 0 = _
    ring

/-- The first column of a matrix of determinant one is not zero. -/
theorem column_ne_zero (g : SL(2, ℤ)) : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
  rintro ⟨h1, h2⟩
  have h := g.det_coe
  rw [Matrix.det_fin_two, h1, h2, zero_mul, mul_zero, sub_zero] at h
  exact zero_ne_one h

/-- The sets into which `up` and `low` move everything outside `negSet`. -/
def posSet : Fin 2 → Set SL(2, ℤ)
  | 0 => {g | (0 ≤ g 1 0 ∧ g 1 0 ≤ g 0 0) ∨ (g 1 0 ≤ 0 ∧ g 0 0 ≤ g 1 0)}
  | 1 => {g | (0 ≤ g 0 0 ∧ g 0 0 < g 1 0) ∨ (g 0 0 ≤ 0 ∧ g 1 0 < g 0 0)}

/-- The sets into which `up⁻¹` and `low⁻¹` move everything outside `posSet`. -/
def negSet : Fin 2 → Set SL(2, ℤ)
  | 0 => {g | (0 < g 1 0 ∧ g 0 0 < -g 1 0) ∨ (g 1 0 < 0 ∧ -g 1 0 < g 0 0)}
  | 1 => {g | (0 < g 0 0 ∧ g 1 0 ≤ -g 0 0) ∨ (g 0 0 < 0 ∧ -g 0 0 ≤ g 1 0)}

theorem mem_pos_zero (g : SL(2, ℤ)) : g ∈ posSet 0 ↔
    (0 ≤ g 1 0 ∧ g 1 0 ≤ g 0 0) ∨ (g 1 0 ≤ 0 ∧ g 0 0 ≤ g 1 0) := Iff.rfl

theorem mem_pos_one (g : SL(2, ℤ)) : g ∈ posSet 1 ↔
    (0 ≤ g 0 0 ∧ g 0 0 < g 1 0) ∨ (g 0 0 ≤ 0 ∧ g 1 0 < g 0 0) := Iff.rfl

theorem mem_neg_zero (g : SL(2, ℤ)) : g ∈ negSet 0 ↔
    (0 < g 1 0 ∧ g 0 0 < -g 1 0) ∨ (g 1 0 < 0 ∧ -g 1 0 < g 0 0) := Iff.rfl

theorem mem_neg_one (g : SL(2, ℤ)) : g ∈ negSet 1 ↔
    (0 < g 0 0 ∧ g 1 0 ≤ -g 0 0) ∨ (g 0 0 < 0 ∧ -g 0 0 ≤ g 1 0) := Iff.rfl

theorem posSet_nonempty : ∀ i, (posSet i).Nonempty
  | 0 => ⟨1, (mem_pos_zero 1).mpr (Or.inl (by simp))⟩
  | 1 => by
    have h := low_mul 1
    refine ⟨low * 1, (mem_pos_one _).mpr (Or.inl ?_)⟩
    rw [h.1, h.2]
    simp

theorem disjoint_of_two {X : Fin 2 → Set SL(2, ℤ)} (h : ∀ g, g ∈ X 0 → g ∈ X 1 → False) :
    Pairwise (Function.onFun Disjoint X) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun g hi hj ↦ ?_
  exact match i, j, hij, hi, hj with
  | 0, 0, hij, _, _ => hij rfl
  | 0, 1, _, hi, hj => h g hi hj
  | 1, 0, _, hi, hj => h g hj hi
  | 1, 1, hij, _, _ => hij rfl

theorem posSet_disjoint : Pairwise (Function.onFun Disjoint posSet) := by
  refine disjoint_of_two fun g h0 h1 ↦ ?_
  rw [mem_pos_zero] at h0
  rw [mem_pos_one] at h1
  omega

theorem negSet_disjoint : Pairwise (Function.onFun Disjoint negSet) := by
  refine disjoint_of_two fun g h0 h1 ↦ ?_
  rw [mem_neg_zero] at h0
  rw [mem_neg_one] at h1
  omega

theorem posSet_negSet_disjoint (i j : Fin 2) : Disjoint (posSet i) (negSet j) := by
  refine Set.disjoint_left.mpr fun g hi hj ↦ ?_
  match i, j, hi, hj with
  | 0, 0, hi, hj =>
    rw [mem_pos_zero] at hi
    rw [mem_neg_zero] at hj
    omega
  | 0, 1, hi, hj =>
    rw [mem_pos_zero] at hi
    rw [mem_neg_one] at hj
    omega
  | 1, 0, hi, hj =>
    rw [mem_pos_one] at hi
    rw [mem_neg_zero] at hj
    omega
  | 1, 1, hi, hj =>
    rw [mem_pos_one] at hi
    rw [mem_neg_one] at hj
    omega

theorem pair_smul (i : Fin 2) : pair i • (negSet i)ᶜ ⊆ posSet i := by
  refine Set.smul_set_subset_iff.mpr fun g hg ↦ ?_
  have h0 := column_ne_zero g
  match i, hg with
  | 0, hg =>
    change up * g ∈ posSet 0
    rw [mem_pos_zero, (up_mul g).1, (up_mul g).2]
    rw [Set.mem_compl_iff, mem_neg_zero] at hg
    omega
  | 1, hg =>
    change low * g ∈ posSet 1
    rw [mem_pos_one, (low_mul g).1, (low_mul g).2]
    rw [Set.mem_compl_iff, mem_neg_one] at hg
    omega

theorem pair_inv_smul (i : Fin 2) : pair⁻¹ i • (posSet i)ᶜ ⊆ negSet i := by
  refine Set.smul_set_subset_iff.mpr fun g hg ↦ ?_
  have h0 := column_ne_zero g
  match i, hg with
  | 0, hg =>
    change up⁻¹ * g ∈ negSet 0
    have h := up_mul (up⁻¹ * g)
    rw [mul_inv_cancel_left] at h
    rw [mem_neg_zero]
    rw [Set.mem_compl_iff, mem_pos_zero] at hg
    omega
  | 1, hg =>
    change low⁻¹ * g ∈ negSet 1
    have h := low_mul (low⁻¹ * g)
    rw [mul_inv_cancel_left] at h
    rw [mem_neg_one]
    rw [Set.mem_compl_iff, mem_pos_one] at hg
    omega

/-- The two matrices generate a free group. -/
theorem pair_injective : Function.Injective (FreeGroup.lift pair) :=
  FreeGroup.injective_lift_of_ping_pong pair posSet negSet posSet_nonempty posSet_disjoint
    negSet_disjoint posSet_negSet_disjoint pair_smul pair_inv_smul

/-! ## Two diagonal blocks -/

/-- Four indices are two and two. -/
def halves : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

/-- Two matrices as the two diagonal blocks of one. -/
def block : SL(2, ℤ) × SL(2, ℤ) →* SL(4, ℤ) where
  toFun p := ⟨Matrix.reindexAlgEquiv ℤ ℤ halves (Matrix.fromBlocks p.1 0 0 p.2), by
    rw [Matrix.det_reindexAlgEquiv, Matrix.det_fromBlocks_zero₂₁, p.1.det_coe, p.2.det_coe,
      one_mul]⟩
  map_one' := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℤ ℤ halves (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one])
  map_mul' p q := Subtype.ext (by
    change Matrix.reindexAlgEquiv ℤ ℤ halves
        (Matrix.fromBlocks (p.1.1 * q.1.1) 0 0 (p.2.1 * q.2.1)) =
      Matrix.reindexAlgEquiv ℤ ℤ halves (Matrix.fromBlocks p.1.1 0 0 p.2.1) *
        Matrix.reindexAlgEquiv ℤ ℤ halves (Matrix.fromBlocks q.1.1 0 0 q.2.1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add])

theorem block_injective : Function.Injective block := by
  intro p q h
  have h1 : Matrix.reindexAlgEquiv ℤ ℤ halves (Matrix.fromBlocks p.1.1 0 0 p.2.1) =
      Matrix.reindexAlgEquiv ℤ ℤ halves (Matrix.fromBlocks q.1.1 0 0 q.2.1) :=
    congrArg Subtype.val h
  have h2 := Matrix.fromBlocks_inj.mp ((Matrix.reindexAlgEquiv ℤ ℤ halves).injective h1)
  exact Prod.ext (Subtype.ext h2.1) (Subtype.ext h2.2.2.2)

/-- The product of two free groups of rank two as a group of integer matrices. -/
def embed : FreeGroup (Fin 2) × FreeGroup (Fin 2) →* SL(4, ℤ) :=
  block.comp ((FreeGroup.lift pair).prodMap (FreeGroup.lift pair))

theorem embed_injective : Function.Injective embed :=
  block_injective.comp (pair_injective.prodMap pair_injective)

end Matrices
end FiniteShadows
end ComputableFiniteQuotients
