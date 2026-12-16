/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib
import Kourovka1759.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on permutations where the answer is known, at least
one where it holds and one where it fails, so that a definition that is accidentally always true
or always false is caught. Nothing here is part of the compared statements.
-/

set_option autoImplicit false

namespace Kourovka1759

/-- The permutation that interchanges `2k` and `2k + 1` for every integer `k`. -/
def evenOdd : Equiv.Perm ℤ :=
  Function.Involutive.toPerm (fun n => if n % 2 = 0 then n + 1 else n - 1) (by
    intro n
    dsimp only
    split_ifs <;> omega)

theorem evenOdd_apply (n : ℤ) : evenOdd n = if n % 2 = 0 then n + 1 else n - 1 := rfl

/-- It is the class transposition of `0 + 2ℤ` and `1 + 2ℤ`. -/
theorem evenOdd_isClassTransposition : IsClassTransposition evenOdd := by
  refine ⟨0, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro k l h
    omega
  · intro k
    rw [evenOdd_apply, evenOdd_apply]
    constructor <;> split_ifs <;> omega
  · intro n h₁ h₂
    have h₁' := h₁ (n / 2)
    have h₂' := h₂ (n / 2)
    omega

/-- The identity is not a class transposition: `r₁` would lie in both classes. -/
example : ¬ IsClassTransposition 1 := by
  rintro ⟨r₁, m₁, r₂, m₂, -, -, -, -, hd, hg, -⟩
  have h := (hg 0).1
  rw [Equiv.Perm.one_apply] at h
  exact hd 0 0 h

/-- `CT(ℤ)` contains the permutation above. -/
example : evenOdd ∈ classTranspositionGroup :=
  Subgroup.subset_closure evenOdd_isClassTransposition

/-- `n ↦ n + 1` is residue-class-wise affine, with modulus `1`. -/
theorem addOne_isResidueClassWiseAffine : IsResidueClassWiseAffine (Equiv.addRight (1 : ℤ)) := by
  refine ⟨1, one_pos, fun r => ⟨1, 1, 1, one_ne_zero, fun k => ?_⟩⟩
  show 1 * (r + k * 1 + 1) = 1 * (r + k * 1) + 1
  ring

/-- `n ↦ n + 1` is not in `CT(ℤ)`: it maps `-1` to `0`. So `CT(ℤ)` is not the group of all
residue-class-wise affine permutations, and the condition on the nonnegative integers in
`kourovka_17_59` cannot be dropped. -/
example : Equiv.addRight (1 : ℤ) ∉ classTranspositionGroup := by
  intro h
  have h1 : Equiv.addRight (1 : ℤ) ∈ (classTranspositionGroup : Set (Equiv.Perm ℤ)) := h
  rw [kourovka_17_59] at h1
  have h2 : Equiv.addRight (1 : ℤ) (-1) ∈ {n : ℤ | 0 ≤ n} := by
    show (0 : ℤ) ≤ -1 + 1
    norm_num
  obtain ⟨-, h3⟩ := h1
  rw [← h3] at h2
  obtain ⟨n, hn, hn1⟩ := h2
  have hn0 : (0 : ℤ) ≤ n := hn
  have h4 := (Equiv.addRight (1 : ℤ)).injective hn1
  omega

/-- Interchanging only `0` and `1` is not residue-class-wise affine: on the multiples of `m` the
map would be affine and fix `2m` and `3m`, so it would fix `0`. -/
example : ¬ IsResidueClassWiseAffine (Equiv.swap (0 : ℤ) 1) := by
  rintro ⟨m, hm, h⟩
  obtain ⟨a, b, c, hc, hk⟩ := h 0
  have h0 := hk 0
  have h2 := hk 2
  have h3 := hk 3
  have e2 : Equiv.swap (0 : ℤ) 1 (0 + 2 * m) = 0 + 2 * m :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e3 : Equiv.swap (0 : ℤ) 1 (0 + 3 * m) = 0 + 3 * m :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [e2] at h2
  rw [e3] at h3
  rw [show (0 : ℤ) + 0 * m = 0 by ring, Equiv.swap_apply_left] at h0
  have h4 : (c - a) * m = 0 := by linear_combination h3 - h2
  have h5 : c - a = 0 := by
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact h5
    · omega
  apply hc
  linear_combination h0 - h2 + 2 * m * h5

/-- `n ↦ n + 1` is the class shift of `0 + 1ℤ`. -/
example : IsClassShift (Equiv.addRight (1 : ℤ)) := by
  refine ⟨0, 1, le_refl 0, one_pos, fun k => ?_, fun n hn => ?_⟩
  · rfl
  · exact (hn n (by ring)).elim

/-- The identity is not a class shift. -/
example : ¬ IsClassShift 1 := by
  rintro ⟨r, m, h0, hm, hg, -⟩
  have h := hg 0
  rw [Equiv.Perm.one_apply] at h
  omega

/-- `n ↦ -n` is the class reflection of `0 + 1ℤ`. -/
example : IsClassReflection (Equiv.neg ℤ) := by
  refine ⟨0, 1, le_refl 0, one_pos, fun k => ?_, fun n hn => ?_⟩
  · rw [Equiv.neg_apply]
    ring
  · exact (hn n (by ring)).elim

/-- The identity is not a class reflection. -/
example : ¬ IsClassReflection 1 := by
  rintro ⟨r, m, h0, hm, hg, -⟩
  have h := hg 1
  rw [Equiv.Perm.one_apply] at h
  omega

end Kourovka1759
