/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The block inclusions `M ↦ diag (M, 1)` between matrix algebras over a C-star algebra -/

@[expose] public section

namespace K1Injectivity

universe u

/-- Square matrices of size `n` with entries in `A`, carrying the C-star matrix structure. -/
abbrev CStarMat (n : ℕ) (A : Type u) : Type u := CStarMatrix (Fin n) (Fin n) A

variable {A : Type u} {n m k : ℕ}

/-- A sum over `Fin m` whose terms vanish outside the first `n` indices is a sum over `Fin n`. -/
theorem sum_eq_sum_castLE {B : Type*} [AddCommMonoid B] (h : n ≤ m) (g : Fin m → B)
    (hg : ∀ i : Fin m, ¬ ((i : ℕ) < n) → g i = 0) :
    ∑ i : Fin m, g i = ∑ i : Fin n, g (Fin.castLE h i) := by
  have key : ∑ i ∈ Finset.univ.image (Fin.castLE h), g i = ∑ i : Fin m, g i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    refine hg x fun hlt => hx ?_
    exact Finset.mem_image.mpr ⟨⟨(x : ℕ), hlt⟩, Finset.mem_univ _, rfl⟩
  rw [← key, Finset.sum_image]
  intro a _ b _ hab
  exact (Fin.castLEEmb h).injective hab

/-- Moving an `if` on `Fin n` indices to the corresponding `if` on `Fin m` indices. -/
theorem ite_mk_eq {B : Type*} (i j : Fin m) (hi : (i : ℕ) < n) (hj : (j : ℕ) < n) {a b : B} :
    (if (⟨(i : ℕ), hi⟩ : Fin n) = ⟨(j : ℕ), hj⟩ then a else b) = if i = j then a else b := by
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have h₁ : (⟨(i : ℕ), hi⟩ : Fin n) = ⟨(j : ℕ), hj⟩ := Fin.eq_of_val_eq hij
    have h₂ : i = j := Fin.eq_of_val_eq hij
    rw [ite_eq_left h₁, ite_eq_left h₂]
  · have h₁ : ¬ ((⟨(i : ℕ), hi⟩ : Fin n) = ⟨(j : ℕ), hj⟩) := fun hc =>
      hij (congrArg (Fin.val : Fin n → ℕ) hc)
    have h₂ : ¬ (i = j) := fun hc => hij (congrArg (Fin.val : Fin m → ℕ) hc)
    rw [ite_eq_right h₁, ite_eq_right h₂]

section Algebra

variable [CStarAlgebra A]

/-- The block inclusion `diag (M, 1)`: the `m × m` matrix agreeing with the `n × n` matrix `M`
on the upper-left `n × n` corner and equal to the identity elsewhere.  The definition makes
sense for any `m`; every algebraic property below assumes `n ≤ m`. -/
def blockOne (M : CStarMat n A) (m : ℕ) : CStarMat m A := fun i j =>
  if hi : (i : ℕ) < n then
    (if hj : (j : ℕ) < n then M ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0)
  else
    (if (j : ℕ) < n then 0 else if i = j then 1 else 0)

theorem blockOne_apply (M : CStarMat n A) (i j : Fin m) :
    blockOne M m i j =
      if hi : (i : ℕ) < n then
        (if hj : (j : ℕ) < n then M ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0)
      else
        (if (j : ℕ) < n then 0 else if i = j then 1 else 0) := rfl

theorem blockOne_apply_of_lt_of_lt (M : CStarMat n A) (i j : Fin m)
    (hi : (i : ℕ) < n) (hj : (j : ℕ) < n) :
    blockOne M m i j = M ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ := by
  rw [blockOne_apply, dite_eq_left hi, dite_eq_left hj]

theorem blockOne_apply_of_lt_of_not_lt (M : CStarMat n A) (i j : Fin m)
    (hi : (i : ℕ) < n) (hj : ¬ ((j : ℕ) < n)) : blockOne M m i j = 0 := by
  rw [blockOne_apply, dite_eq_left hi, dite_eq_right hj]

theorem blockOne_apply_of_not_lt_of_lt (M : CStarMat n A) (i j : Fin m)
    (hi : ¬ ((i : ℕ) < n)) (hj : (j : ℕ) < n) : blockOne M m i j = 0 := by
  rw [blockOne_apply, dite_eq_right hi, ite_eq_left hj]

theorem blockOne_apply_of_not_lt_of_not_lt (M : CStarMat n A) (i j : Fin m)
    (hi : ¬ ((i : ℕ) < n)) (hj : ¬ ((j : ℕ) < n)) :
    blockOne M m i j = if i = j then 1 else 0 := by
  rw [blockOne_apply, dite_eq_right hi, ite_eq_right hj]

theorem blockOne_apply_castLE_right (h : n ≤ m) (M : CStarMat n A) (i : Fin m)
    (hi : (i : ℕ) < n) (l : Fin n) :
    blockOne M m i (Fin.castLE h l) = M ⟨(i : ℕ), hi⟩ l :=
  blockOne_apply_of_lt_of_lt M i (Fin.castLE h l) hi l.isLt

theorem blockOne_apply_castLE_left (h : n ≤ m) (M : CStarMat n A) (j : Fin m)
    (hj : (j : ℕ) < n) (l : Fin n) :
    blockOne M m (Fin.castLE h l) j = M l ⟨(j : ℕ), hj⟩ :=
  blockOne_apply_of_lt_of_lt M (Fin.castLE h l) j l.isLt hj

theorem blockOne_one (n m : ℕ) : blockOne (1 : CStarMat n A) m = 1 := by
  ext i j
  by_cases hi : (i : ℕ) < n
  · by_cases hj : (j : ℕ) < n
    · rw [blockOne_apply_of_lt_of_lt (1 : CStarMat n A) i j hi hj, CStarMatrix.one_apply,
        CStarMatrix.one_apply, ite_mk_eq i j hi hj]
    · have h₂ : ¬ (i = j) := by rintro rfl; exact hj hi
      rw [blockOne_apply_of_lt_of_not_lt (1 : CStarMat n A) i j hi hj, CStarMatrix.one_apply,
        ite_eq_right h₂]
  · by_cases hj : (j : ℕ) < n
    · have h₂ : ¬ (i = j) := by rintro rfl; exact hi hj
      rw [blockOne_apply_of_not_lt_of_lt (1 : CStarMat n A) i j hi hj, CStarMatrix.one_apply,
        ite_eq_right h₂]
    · rw [blockOne_apply_of_not_lt_of_not_lt (1 : CStarMat n A) i j hi hj, CStarMatrix.one_apply]

theorem blockOne_mul (h : n ≤ m) (M N : CStarMat n A) :
    blockOne (M * N) m = blockOne M m * blockOne N m := by
  ext i j
  rw [CStarMatrix.mul_apply]
  by_cases hi : (i : ℕ) < n
  · by_cases hj : (j : ℕ) < n
    · rw [blockOne_apply_of_lt_of_lt (M * N) i j hi hj, CStarMatrix.mul_apply,
        sum_eq_sum_castLE h (fun l : Fin m => blockOne M m i l * blockOne N m l j)
          (fun l hl => by rw [blockOne_apply_of_lt_of_not_lt M i l hi hl, zero_mul])]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [blockOne_apply_castLE_right h M i hi l, blockOne_apply_castLE_left h N j hj l]
    · rw [blockOne_apply_of_lt_of_not_lt (M * N) i j hi hj]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      by_cases hl : (l : ℕ) < n
      · rw [blockOne_apply_of_lt_of_not_lt N l j hl hj, mul_zero]
      · rw [blockOne_apply_of_lt_of_not_lt M i l hi hl, zero_mul]
  · by_cases hj : (j : ℕ) < n
    · rw [blockOne_apply_of_not_lt_of_lt (M * N) i j hi hj]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      by_cases hl : (l : ℕ) < n
      · rw [blockOne_apply_of_not_lt_of_lt M i l hi hl, zero_mul]
      · rw [blockOne_apply_of_not_lt_of_lt N l j hl hj, mul_zero]
    · have hsum : (∑ l : Fin m, blockOne M m i l * blockOne N m l j)
          = blockOne M m i i * blockOne N m i j := by
        refine Finset.sum_eq_single i (fun l _ hli => ?_) (fun hc => absurd (Finset.mem_univ i) hc)
        by_cases hl : (l : ℕ) < n
        · rw [blockOne_apply_of_not_lt_of_lt M i l hi hl, zero_mul]
        · rw [blockOne_apply_of_not_lt_of_not_lt M i l hi hl, ite_eq_right (Ne.symm hli), zero_mul]
      rw [blockOne_apply_of_not_lt_of_not_lt (M * N) i j hi hj, hsum,
        blockOne_apply_of_not_lt_of_not_lt M i i hi hi,
        blockOne_apply_of_not_lt_of_not_lt N i j hi hj, ite_eq_left rfl, one_mul]

theorem blockOne_star (M : CStarMat n A) (m : ℕ) :
    blockOne (star M) m = star (blockOne M m) := by
  ext i j
  rw [CStarMatrix.star_apply]
  by_cases hi : (i : ℕ) < n
  · by_cases hj : (j : ℕ) < n
    · rw [blockOne_apply_of_lt_of_lt (star M) i j hi hj,
        blockOne_apply_of_lt_of_lt M j i hj hi, CStarMatrix.star_apply]
    · rw [blockOne_apply_of_lt_of_not_lt (star M) i j hi hj,
        blockOne_apply_of_not_lt_of_lt M j i hj hi, star_zero]
  · by_cases hj : (j : ℕ) < n
    · rw [blockOne_apply_of_not_lt_of_lt (star M) i j hi hj,
        blockOne_apply_of_lt_of_not_lt M j i hj hi, star_zero]
    · rw [blockOne_apply_of_not_lt_of_not_lt (star M) i j hi hj,
        blockOne_apply_of_not_lt_of_not_lt M j i hj hi]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij.symm, star_one]
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), star_zero]

/-- The block inclusion as a unital star monoid homomorphism `M_n(A) →⋆* M_m(A)`. -/
def blockOneHom (h : n ≤ m) : CStarMat n A →⋆* CStarMat m A where
  toFun M := blockOne M m
  map_one' := blockOne_one n m
  map_mul' M N := blockOne_mul h M N
  map_star' M := blockOne_star M m

@[simp] theorem blockOneHom_apply (h : n ≤ m) (M : CStarMat n A) :
    blockOneHom h M = blockOne M m := rfl

/-- The block inclusion of unitary groups, `u ↦ diag (u, 1)`. -/
def blockOneUnitary (h : n ≤ m) : unitary (CStarMat n A) →* unitary (CStarMat m A) :=
  (Unitary.map (blockOneHom h)).toMonoidHom

@[simp] theorem coe_blockOneUnitary (h : n ≤ m) (u : unitary (CStarMat n A)) :
    ((blockOneUnitary h u : unitary (CStarMat m A)) : CStarMat m A)
      = blockOne (u : CStarMat n A) m := rfl

end Algebra

end K1Injectivity
