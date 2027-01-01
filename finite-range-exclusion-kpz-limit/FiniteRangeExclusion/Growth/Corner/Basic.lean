/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.Statement
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Growth from a corner: steps, parities, and which heights can move

A height function is determined by its first height and by its steps `h.inc j`, which are `1` or `-1`
(`Height.val_eq`).  Whether the height at a site can rise or fall depends on the steps next to it.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Corner

variable {n : ℕ} {p : ℤ}

namespace Height

theorem val_injective : Function.Injective (val : Height n p → Fin (n + 2) → ℤ) :=
  fun _ _ ↦ Height.ext

@[simp]
theorem shift_val (u : ℤ) (h : Height n p) (i : Fin (n + 2)) :
    (h.shift u).val i = h.val i + 2 * u :=
  rfl

/-- The step between the sites `j` and `j + 1`. -/
def inc (h : Height n p) (j : Fin (n + 1)) : ℤ :=
  h.val j.succ - h.val j.castSucc

theorem inc_eq (h : Height n p) (j : Fin (n + 1)) : h.inc j = 1 ∨ h.inc j = -1 :=
  (abs_eq (zero_le_one (α := ℤ))).1 (h.step j)

/-- A sum over the first `k + 1` numbers. -/
theorem sum_lt_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) (k : Fin m) :
    (∑ j : Fin m, if (j : ℕ) < (k : ℕ) + 1 then f j else 0) =
      (∑ j : Fin m, if (j : ℕ) < (k : ℕ) then f j else 0) + f k := by
  have e : ∀ j : Fin m, (if (j : ℕ) < (k : ℕ) + 1 then f j else 0) =
      (if (j : ℕ) < (k : ℕ) then f j else 0) + if j = k then f j else 0 := by
    intro j
    by_cases hj : j = k
    · subst hj
      rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos rfl, zero_add]
    · have hj' : (j : ℕ) ≠ (k : ℕ) := fun e ↦ hj (Fin.ext e)
      rw [if_neg hj, add_zero]
      by_cases hlt : (j : ℕ) < (k : ℕ)
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

/-- The heights from the first height and the steps. -/
theorem val_eq (h : Height n p) (i : Fin (n + 2)) :
    h.val i = h.val 0 + ∑ j : Fin (n + 1), if (j : ℕ) < (i : ℕ) then h.inc j else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have ih' : h.val i.castSucc =
        h.val 0 + ∑ j : Fin (n + 1), if (j : ℕ) < (i : ℕ) then h.inc j else 0 := ih
    have h2 : h.val i.succ = h.val i.castSucc + h.inc i := by
      rw [inc]
      ring
    change h.val i.succ =
      h.val 0 + ∑ j : Fin (n + 1), if (j : ℕ) < (i : ℕ) + 1 then h.inc j else 0
    rw [sum_lt_succ, h2, ih', add_assoc]

/-- The parity of the height at every site. -/
theorem parity_at (h : Height n p) (i : Fin (n + 2)) : Even (h.val i - p - (i : ℕ)) := by
  induction i using Fin.induction with
  | zero => simpa using h.parity
  | succ i ih =>
    have ih' : Even (h.val i.castSucc - p - ((i : ℕ) : ℤ)) := ih
    change Even (h.val i.succ - p - (((i : ℕ) + 1 : ℕ) : ℤ))
    obtain ⟨k, hk⟩ := ih'
    have h2 : h.val i.succ = h.val i.castSucc + h.inc i := by
      rw [inc]
      ring
    push_cast
    rcases h.inc_eq i with e | e
    · exact ⟨k, by omega⟩
    · exact ⟨k - 1, by omega⟩

theorem step_adj (h : Height n p) {i j : Fin (n + 2)} (hij : Adj i j) :
    |h.val j - h.val i| = 1 := by
  rcases hij with e | e
  · have hi : (i : ℕ) < n + 1 := by omega
    have e1 : i = Fin.castSucc ⟨(i : ℕ), hi⟩ := Fin.ext rfl
    have e2 : j = Fin.succ ⟨(i : ℕ), hi⟩ := Fin.ext e.symm
    have h1 := h.step ⟨(i : ℕ), hi⟩
    rwa [← e1, ← e2] at h1
  · have hj : (j : ℕ) < n + 1 := by omega
    have e1 : j = Fin.castSucc ⟨(j : ℕ), hj⟩ := Fin.ext rfl
    have e2 : i = Fin.succ ⟨(j : ℕ), hj⟩ := Fin.ext e.symm
    have h1 := h.step ⟨(j : ℕ), hj⟩
    rw [← e1, ← e2] at h1
    rwa [abs_sub_comm] at h1

theorem abs_sub_two_mul {x d : ℤ} (hx : |x| = 1) (hd : d = 1 ∨ d = -1) :
    |x - 2 * d| = 1 ↔ x = d := by
  rcases (abs_eq (zero_le_one (α := ℤ))).1 hx with rfl | rfl <;> rcases hd with rfl | rfl <;>
    decide

/-- The height at `i` can change by `2 * d` exactly if all neighbours have the height at `i` plus
`d`. -/
theorem fits_iff (h : Height n p) (i : Fin (n + 2)) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    h.Fits i d ↔ ∀ j, Adj i j → h.val j = h.val i + d := by
  refine forall_congr' fun j ↦ forall_congr' fun hij ↦ ?_
  have e : h.val j - (h.val i + 2 * d) = h.val j - h.val i - 2 * d := by ring
  rw [e, abs_sub_two_mul (h.step_adj hij) hd]
  omega

theorem adj_zero (j : Fin (n + 2)) : Adj 0 j ↔ j = Fin.succ 0 := by
  constructor
  · rintro (e | e)
    · refine Fin.ext ?_
      have e' : 0 + 1 = (j : ℕ) := e
      change (j : ℕ) = 0 + 1
      omega
    · have e' : (j : ℕ) + 1 = 0 := e
      omega
  · rintro rfl
    exact Or.inl rfl

theorem adj_last (j : Fin (n + 2)) :
    Adj (Fin.last (n + 1)) j ↔ j = Fin.castSucc (Fin.last n) := by
  constructor
  · rintro (e | e)
    · have e' : n + 1 + 1 = (j : ℕ) := e
      have := j.isLt
      omega
    · refine Fin.ext ?_
      have e' : (j : ℕ) + 1 = n + 1 := e
      change (j : ℕ) = n
      omega
  · rintro rfl
    exact Or.inr rfl

theorem adj_inner (k : Fin n) (j : Fin (n + 2)) :
    Adj (Fin.castSucc (Fin.succ k)) j ↔
      j = Fin.castSucc (Fin.castSucc k) ∨ j = Fin.succ (Fin.succ k) := by
  constructor
  · rintro (e | e)
    · refine Or.inr (Fin.ext ?_)
      have e' : (k : ℕ) + 1 + 1 = (j : ℕ) := e
      exact e'.symm
    · refine Or.inl (Fin.ext ?_)
      have e' : (j : ℕ) + 1 = (k : ℕ) + 1 := e
      change (j : ℕ) = (k : ℕ)
      omega
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem fits_zero (h : Height n p) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    h.Fits 0 d ↔ h.inc 0 = d := by
  rw [h.fits_iff 0 hd]
  have e : h.inc 0 = h.val (Fin.succ 0) - h.val 0 := rfl
  constructor
  · intro H
    have := H _ ((adj_zero _).2 rfl)
    omega
  · intro H j hj
    rw [(adj_zero j).1 hj]
    omega

theorem fits_last (h : Height n p) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    h.Fits (Fin.last (n + 1)) d ↔ h.inc (Fin.last n) = -d := by
  rw [h.fits_iff _ hd]
  have e : h.inc (Fin.last n) = h.val (Fin.last (n + 1)) - h.val (Fin.castSucc (Fin.last n)) := rfl
  constructor
  · intro H
    have := H _ ((adj_last _).2 rfl)
    omega
  · intro H j hj
    rw [(adj_last j).1 hj]
    omega

theorem fits_inner (h : Height n p) (k : Fin n) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    h.Fits (Fin.castSucc (Fin.succ k)) d ↔ h.inc (Fin.castSucc k) = -d ∧ h.inc (Fin.succ k) = d := by
  rw [h.fits_iff _ hd]
  have e1 : h.inc (Fin.castSucc k) =
      h.val (Fin.castSucc (Fin.succ k)) - h.val (Fin.castSucc (Fin.castSucc k)) := rfl
  have e2 : h.inc (Fin.succ k) =
      h.val (Fin.succ (Fin.succ k)) - h.val (Fin.castSucc (Fin.succ k)) := rfl
  constructor
  · intro H
    have h1 := H _ ((adj_inner k _).2 (Or.inl rfl))
    have h2 := H _ ((adj_inner k _).2 (Or.inr rfl))
    constructor <;> omega
  · rintro ⟨h1, h2⟩ j hj
    rcases (adj_inner k j).1 hj with rfl | rfl <;> omega

end Height

end FiniteRangeExclusion.Growth.Corner
