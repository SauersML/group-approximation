/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Sections
import Mathlib.Tactic.Common

/-!
# The group moves every word to every other word of the same length

Fix a letter `(0, t)`. Behind it the marked copy `markAll q` acts like itself. Conjugated by the exchange of the letters `(0, t)`
and `(1, t)` it acts behind `(0, t)` like `root q`. So for every `g` in the group some element of the group keeps the letter
`(0, t)` and acts behind it like `g` (`exists_behind`). Since the first letter can be changed to any other letter, induction on
the length gives the claim (`exists_apply_eq`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace ContractingGroup

variable {A : Type}

theorem root_cons (q : Perm (Fin 5 × A)) (x : Fin 5 × A) (w : List (Fin 5 × A)) : root q (x :: w) = q x :: w := rfl

theorem root_mem_grp (q : Perm (Fin 5 × A)) : root q ∈ grp A := Subgroup.subset_closure (root_mem q)

theorem markAll_zero (q : Perm (Fin 5 × A)) (t : A) (w : List (Fin 5 × A)) :
    markAll q ((0, t) :: w) = (0, t) :: markAll q w := by
  show markFun q ((0, t) :: w) = (0, t) :: markFun q w
  rw [markFun_cons, ite_eq_left rfl]

theorem markAll_one (q : Perm (Fin 5 × A)) (t : A) (w : List (Fin 5 × A)) :
    markAll q ((1, t) :: w) = (1, t) :: root q w := by
  show markFun q ((1, t) :: w) = (1, t) :: root q w
  have h : ¬((1 : Fin 5), t).1 = 0 := by
    show ¬(1 : Fin 5) = 0
    decide
  rw [markFun_cons, ite_eq_right h, ite_eq_left rfl]

/-- For every `g` in the group there is an `h` in the group that keeps the first letter `(0, t)` and does the work of `g`
behind it. -/
theorem exists_behind (t : A) {g : Perm (List (Fin 5 × A))} (hg : g ∈ grp A) :
    ∃ h ∈ grp A, ∀ w, h ((0, t) :: w) = (0, t) :: g w := by
  classical
  refine Subgroup.closure_induction (p := fun g _ => ∃ h ∈ grp A, ∀ w, h ((0, t) :: w) = (0, t) :: g w) ?_ ?_ ?_ ?_ hg
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · refine ⟨root (swap (0, t) (1, t)) * markAll q * root (swap (0, t) (1, t)),
        mul_mem (mul_mem (root_mem_grp _) (Subgroup.subset_closure (markAll_mem q))) (root_mem_grp _), fun w => ?_⟩
      rw [Perm.mul_apply, Perm.mul_apply, root_cons, swap_apply_left, markAll_one, root_cons, swap_apply_right]
    · exact ⟨markAll q, Subgroup.subset_closure (markAll_mem q), markAll_zero q t⟩
  · exact ⟨1, one_mem _, fun _ => rfl⟩
  · rintro g g' _ _ ⟨h, hh, h1⟩ ⟨h', hh', h1'⟩
    refine ⟨h * h', mul_mem hh hh', fun w => ?_⟩
    rw [Perm.mul_apply, h1', h1, Perm.mul_apply]
  · rintro g _ ⟨h, hh, h1⟩
    refine ⟨h⁻¹, inv_mem hh, fun w => Perm.inv_eq_iff_eq.2 ?_⟩
    rw [h1]
    exact congrArg (List.cons (0, t)) (g.apply_symm_apply w).symm

/-- **The group moves every word to every other word of the same length.** -/
theorem exists_apply_eq (t : A) : ∀ v w : List (Fin 5 × A), v.length = w.length → ∃ g ∈ grp A, g v = w
  | [], [], _ => ⟨1, one_mem _, rfl⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x :: v, y :: w, h => by
    classical
    have h' : v.length + 1 = w.length + 1 := h
    obtain ⟨g, hg, h1⟩ := exists_apply_eq t v w (Nat.succ.inj h')
    obtain ⟨k, hk, h2⟩ := exists_behind t hg
    refine ⟨root (swap (0, t) y) * k * root (swap x (0, t)), mul_mem (mul_mem (root_mem_grp _) hk) (root_mem_grp _), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, root_cons, swap_apply_left, h2, h1, root_cons, swap_apply_left]

end ContractingGroup
