/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ShiftSimilar.Solution
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Lattice

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, one where it holds
and one where it fails. `sameGerm_iff_finite` and `sameGerm_shiftingMap` justify two choices made in the
definitions. Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace ShiftSimilar

/-- `skipAt 2` leaves out the number `2`. -/
example : skipAt 2 0 = 0 ∧ skipAt 2 1 = 1 ∧ skipAt 2 2 = 3 ∧ skipAt 2 3 = 4 := by decide

example : unskipAt 2 0 = 0 ∧ unskipAt 2 1 = 1 ∧ unskipAt 2 3 = 2 ∧ unskipAt 2 4 = 3 := by decide

theorem skipAt_zero (i : ℕ) : skipAt 0 i = i + 1 := by
  unfold skipAt
  rw [if_neg (Nat.not_lt_zero i)]

theorem shiftingMap_zero_apply (g : Equiv.Perm ℕ) (i : ℕ) :
    shiftingMap 0 g i = unskipAt (g 0) (g (i + 1)) := by
  change unskipAt (g 0) (g (skipAt 0 i)) = unskipAt (g 0) (g (i + 1))
  rw [skipAt_zero]

/-- Figure 1 of the paper, numbered from `0`: if `g` acts on the first six numbers as the permutation
`(0 2)(1 4 5 3)`, then the first shifting map turns it into `(0 3 4 2 1)` on the first five. -/
example (g : Equiv.Perm ℕ) (h0 : g 0 = 2) (h1 : g 1 = 4) (h2 : g 2 = 0) (h3 : g 3 = 1)
    (h4 : g 4 = 5) (h5 : g 5 = 3) :
    shiftingMap 0 g 0 = 3 ∧ shiftingMap 0 g 1 = 0 ∧ shiftingMap 0 g 2 = 1 ∧
      shiftingMap 0 g 3 = 4 ∧ shiftingMap 0 g 4 = 2 := by
  have e0 : shiftingMap 0 g 0 = unskipAt (g 0) (g 1) := shiftingMap_zero_apply g 0
  have e1 : shiftingMap 0 g 1 = unskipAt (g 0) (g 2) := shiftingMap_zero_apply g 1
  have e2 : shiftingMap 0 g 2 = unskipAt (g 0) (g 3) := shiftingMap_zero_apply g 2
  have e3 : shiftingMap 0 g 3 = unskipAt (g 0) (g 4) := shiftingMap_zero_apply g 3
  have e4 : shiftingMap 0 g 4 = unskipAt (g 0) (g 5) := shiftingMap_zero_apply g 4
  rw [h0, h1] at e0
  rw [h0, h2] at e1
  rw [h0, h3] at e2
  rw [h0, h4] at e3
  rw [h0, h5] at e4
  rw [e0, e1, e2, e3, e4]
  decide

/-- The shifting maps fix the identity. -/
theorem shiftingMap_one (j : ℕ) : shiftingMap j 1 = 1 := by
  ext i
  change unskipAt ((1 : Equiv.Perm ℕ) j) ((1 : Equiv.Perm ℕ) (skipAt j i)) = (1 : Equiv.Perm ℕ) i
  simp only [Equiv.Perm.one_apply]
  exact unskipAt_skipAt j i

/-- The trivial group is shift-similar, as the paper says after Corollary 3.5. -/
example : IsShiftSimilar ⊥ := by
  intro g hg j
  rw [Subgroup.mem_bot] at hg ⊢
  rw [hg]
  exact shiftingMap_one j

/-- The permutations that fix `1`. -/
def fixingOne : Subgroup (Equiv.Perm ℕ) where
  carrier := {g | g 1 = 1}
  mul_mem' {g h} hg hh := by
    have hg' : g 1 = 1 := hg
    have hh' : h 1 = 1 := hh
    change (g * h) 1 = 1
    rw [Equiv.Perm.mul_apply, hh', hg']
  one_mem' := by
    change (1 : Equiv.Perm ℕ) 1 = 1
    exact Equiv.Perm.one_apply 1
  inv_mem' {g} hg := by
    have hg' : g 1 = 1 := hg
    change g⁻¹ 1 = 1
    exact Equiv.Perm.inv_eq_iff_eq.mpr hg'.symm

/-- The stabilizer of `1` in the full symmetric group is not shift-similar. -/
example : ¬ IsShiftSimilar fixingOne := by
  intro h
  have hmem : Equiv.swap (0 : ℕ) 2 ∈ fixingOne := by
    change Equiv.swap (0 : ℕ) 2 1 = 1
    exact Equiv.swap_apply_of_ne_of_ne (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) ≠ 2)
  have h1 : shiftingMap 0 (Equiv.swap (0 : ℕ) 2) 1 = 1 := h _ hmem 0
  have h2 : shiftingMap 0 (Equiv.swap (0 : ℕ) 2) 1 =
      unskipAt (Equiv.swap (0 : ℕ) 2 0) (Equiv.swap (0 : ℕ) 2 2) := shiftingMap_zero_apply _ 1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- Add a fixed point in front: a right inverse of the first shifting map. -/
def addFixedPoint (g : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun := fun
    | 0 => 0
    | n + 1 => g n + 1
  invFun := fun
    | 0 => 0
    | n + 1 => g.symm n + 1
  left_inv i := by
    cases i with
    | zero => rfl
    | succ n =>
      change g.symm (g n) + 1 = n + 1
      rw [Equiv.symm_apply_apply]
  right_inv i := by
    cases i with
    | zero => rfl
    | succ n =>
      change g (g.symm n) + 1 = n + 1
      rw [Equiv.apply_symm_apply]

theorem shiftingMap_addFixedPoint (g : Equiv.Perm ℕ) : shiftingMap 0 (addFixedPoint g) = g := by
  ext i
  rw [shiftingMap_zero_apply]
  change unskipAt 0 (g i + 1) = g i
  rw [← skipAt_zero (g i)]
  exact unskipAt_skipAt 0 (g i)

/-- The full symmetric group is strongly shift-similar. -/
example : IsStronglyShiftSimilar ⊤ := by
  refine ⟨?_, fun _ _ _ => Subgroup.mem_top _, fun g _ =>
    ⟨addFixedPoint g, Subgroup.mem_top _, 0, fun i _ => ?_⟩⟩
  · have := infinite_exampleGroup
    refine Infinite.of_injective
      (fun g : exampleGroup =>
        (⟨(g : Equiv.Perm ℕ), Subgroup.mem_top _⟩ : (⊤ : Subgroup (Equiv.Perm ℕ)))) ?_
    intro a b hab
    have h : (a : Equiv.Perm ℕ) = (b : Equiv.Perm ℕ) :=
      congrArg (fun x : (⊤ : Subgroup (Equiv.Perm ℕ)) => (x : Equiv.Perm ℕ)) hab
    exact Subtype.ext h
  · rw [shiftingMap_addFixedPoint]

/-- A transposition has the germ of the identity. -/
example : SameGerm (Equiv.swap (0 : ℕ) 1) 1 :=
  ⟨2, fun i hi => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩

/-- The permutation `exchangePerm` does not have the germ of the identity. -/
example : ¬ SameGerm exchangePerm 1 := by
  rintro ⟨M, hM⟩
  have hc := lt_center M
  obtain ⟨c, hc4, hpos⟩ := center_eq_four_mul M
  obtain ⟨i, hi⟩ : ∃ i, center M = i + 1 := ⟨center M - 1, by omega⟩
  have hcenter : IsCenter (i + 1) := ⟨M, hi.symm⟩
  have e : exchange i = i := hM i (by omega)
  rw [exchange_of_isCenter_succ hcenter] at e
  omega

/-- Agreeing from some point on is the same as agreeing outside a finite set. -/
theorem sameGerm_iff_finite (g h : Equiv.Perm ℕ) : SameGerm g h ↔ {i | g i ≠ h i}.Finite := by
  constructor
  · rintro ⟨m, hm⟩
    refine (Set.finite_lt_nat m).subset fun i hi => ?_
    have hne : g i ≠ h i := hi
    rcases Nat.lt_or_ge i m with h1 | h1
    · exact h1
    · exact absurd (hm i h1) hne
  · intro hf
    obtain ⟨b, hb⟩ := hf.bddAbove
    refine ⟨b + 1, fun i hi => ?_⟩
    by_contra hne
    have hmem : i ∈ {i | g i ≠ h i} := hne
    have hib : i ≤ b := hb hmem
    omega

/-- A permutation of `ℕ` tends to infinity. -/
theorem exists_forall_lt_apply (g : Equiv.Perm ℕ) (b : ℕ) : ∃ M : ℕ, ∀ i : ℕ, M ≤ i → b < g i := by
  refine ⟨(Finset.range (b + 1)).sup (fun y => g.symm y) + 1, fun i hi => ?_⟩
  by_contra hlt
  have hmem : g i ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
  have hle : g.symm (g i) ≤ (Finset.range (b + 1)).sup (fun y => g.symm y) :=
    Finset.le_sup (f := fun y => g.symm y) hmem
  rw [Equiv.symm_apply_apply] at hle
  omega

/-- The germ of `ψ_j(g)` does not depend on `j` (Lemma 3.15 of the paper). -/
theorem sameGerm_shiftingMap (g : Equiv.Perm ℕ) (j k : ℕ) :
    SameGerm (shiftingMap j g) (shiftingMap k g) := by
  obtain ⟨M, hM⟩ := exists_forall_lt_apply g (g j + g k)
  refine ⟨M + j + k, fun i hi => ?_⟩
  have h := hM (i + 1) (by omega)
  have hj : j ≤ i := by omega
  have hk : k ≤ i := by omega
  have hgj : g j < g (i + 1) := by omega
  have hgk : g k < g (i + 1) := by omega
  rw [shiftingMap_apply_of_lt hj hgj, shiftingMap_apply_of_lt hk hgk]

end ShiftSimilar
