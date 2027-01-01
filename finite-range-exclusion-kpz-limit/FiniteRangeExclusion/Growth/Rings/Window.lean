/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Moves

/-!
# Drawing a window anew gives the uniform law

A uniform permutation of the `m + 1` steps gives each path in the window with the given ends with
the same probability.

* `redraw_eq_iff_stepsUp`: which permutations lead to a given front.
* `sum_redraw_eq`: their number is the same for all fronts that agree outside the window.
* `sum_redraw_symm`: the move is symmetric: from `h` to `g` there are as many permutations as from
  `g` to `h`. -/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth

/-- For a set `P` of `b` places there is a permutation that brings `P` to the first `b` places. -/
theorem exists_perm_lt {n b : ℕ} (P : Fin n → Prop) [DecidablePred P] (hb : #{j | P j} = b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, (σ j : ℕ) < b ↔ P j := by
  have hbn : b ≤ n := by
    rw [← hb]
    exact (card_le_univ _).trans (Fintype.card_fin n).le
  have h1 : #{j : Fin n | (j : ℕ) < b} = b := by
    have h2 : ({j : Fin n | (j : ℕ) < b} : Finset (Fin n)).map Fin.valEmbedding = range b := by
      ext i
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hi
        exact ⟨⟨i, by omega⟩, hi, rfl⟩
    rw [← card_map Fin.valEmbedding, h2, card_range]
  let e : {j // P j} ≃ {j : Fin n // (j : ℕ) < b} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hb, h1])
  refine ⟨e.extendSubtype, fun j ↦ ⟨fun h ↦ ?_, fun h ↦ e.extendSubtype_mem j h⟩⟩
  by_contra h3
  exact e.extendSubtype_not_mem j h3 h

/-- Two sets of the same size are hit by equally many permutations. -/
theorem sum_perm_eq {n b : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : #{j | P j} = b) (hQ : #{j | Q j} = b) (r : ℝ) :
    ∑ σ : Equiv.Perm (Fin n), (if ∀ j, (σ j : ℕ) < b ↔ P j then r else 0) =
      ∑ σ : Equiv.Perm (Fin n), if ∀ j, (σ j : ℕ) < b ↔ Q j then r else 0 := by
  obtain ⟨α, hα⟩ := exists_perm_lt P hP
  obtain ⟨β, hβ⟩ := exists_perm_lt Q hQ
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), ∀ j, τ j = α.symm (β j) :=
    ⟨β.trans α.symm, fun j ↦ rfl⟩
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  have h : (∀ j, (σ j : ℕ) < b ↔ P j) ↔ ∀ j, ((Equiv.mulRight τ σ) j : ℕ) < b ↔ Q j := by
    have e : ∀ j, (Equiv.mulRight τ σ) j = σ (α.symm (β j)) := fun j ↦ congrArg σ (hτ j)
    constructor
    · intro h1 j
      rw [e, h1, ← hα, Equiv.apply_symm_apply, hβ]
    · intro h1 j
      have h2 := h1 (β.symm (α j))
      rw [e, Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← hβ, Equiv.apply_symm_apply,
        hα] at h2
      exact h2
  exact if_congr h rfl rfl

namespace Front

variable {m : ℕ} {x : ℤ} {h g : Front}

/-- `g` agrees with `h` outside the window `{x + 1, ..., x + m}`. -/
def SameOutside (m : ℕ) (x : ℤ) (h g : Front) : Prop :=
  ∀ z, ¬ (x < z ∧ z ≤ x + m) → g z = h z

theorem SameOutside.symm (hg : SameOutside m x h g) : SameOutside m x g h :=
  fun z hz ↦ (hg z hz).symm

theorem sameOutside_redraw (x : ℤ) (σ : Equiv.Perm (Fin (m + 1))) (h : Front) :
    SameOutside m x h (h.redraw x σ) :=
  fun _ hz ↦ redraw_outside x σ h hz

/-- Step `j` from the left end of the window goes up. -/
def StepsUp (x : ℤ) (g : Front) (j : Fin (m + 1)) : Prop :=
  g (x + ((j : ℕ) : ℤ) + 1) = g (x + ((j : ℕ) : ℤ)) + 1

instance (x : ℤ) (g : Front) : DecidablePred (StepsUp (m := m) x g) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

theorem card_stepsUp (m : ℕ) (x : ℤ) (g : Front) :
    #{j : Fin (m + 1) | StepsUp x g j} = g.ups m x := by
  rw [ups, card_filter, card_filter, sum_range]
  rfl

/-- Fronts that agree outside the window have the same number of steps up in it. -/
theorem SameOutside.ups_eq (hg : SameOutside m x h g) : g.ups m x = h.ups m x := by
  have h1 := eq_add_sum h x (m + 1)
  have h2 := eq_add_sum g x (m + 1)
  rw [sum_step] at h1 h2
  have h3 := hg x (by omega)
  have h4 := hg (x + ((m + 1 : ℕ) : ℤ)) (by push_cast; omega)
  omega

theorem newStep_fin (σ : Equiv.Perm (Fin (m + 1))) (b : ℕ) (j : Fin (m + 1)) :
    newStep σ b j = if (σ j : ℕ) < b then 1 else -1 := by
  have e : Fin.ofNat (m + 1) (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [newStep, e]

/-- The permutations that lead from `h` to `g`. -/
theorem redraw_eq_iff_stepsUp (hg : SameOutside m x h g) (σ : Equiv.Perm (Fin (m + 1))) :
    h.redraw x σ = g ↔ ∀ j : Fin (m + 1), (σ j : ℕ) < h.ups m x ↔ StepsUp x g j := by
  constructor
  · rintro rfl j
    have hj := j.isLt
    have h1 := redrawn_inside x σ h (r := (j : ℕ)) (by omega)
    have h2 : redrawn x σ h (x + ((j : ℕ) : ℤ) + 1) =
        h x + ∑ i ∈ range (j : ℕ), newStep σ (h.ups m x) i +
          if (σ j : ℕ) < h.ups m x then 1 else -1 := by
      have h3 := redrawn_inside x σ h (r := (j : ℕ) + 1) (by omega)
      have e : x + (((j : ℕ) + 1 : ℕ) : ℤ) = x + ((j : ℕ) : ℤ) + 1 := by
        push_cast
        ring
      rw [sum_range_succ, newStep_fin, e] at h3
      rw [h3, add_assoc]
    unfold StepsUp
    rw [redraw_apply, redraw_apply, h1, h2]
    split_ifs with h3
    · exact ⟨fun _ ↦ rfl, fun _ ↦ h3⟩
    · exact ⟨fun h4 ↦ absurd h4 h3, fun h4 ↦ by omega⟩
  · intro hσ
    refine ext_iff'.2 fun z ↦ ?_
    by_cases hz : x < z ∧ z ≤ x + m
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = x + r := ⟨(z - x).toNat, by omega⟩
      have hr : r ≤ m + 1 := by omega
      rw [redraw_apply, redrawn_inside x σ h hr, eq_add_sum g x r, hg x (by omega)]
      refine congrArg (h x + ·) (sum_congr rfl fun i hi ↦ ?_)
      have hi' : i < m + 1 := (mem_range.1 hi).trans_le hr
      have h1 := newStep_fin σ (h.ups m x) ⟨i, hi'⟩
      have h2 := hσ ⟨i, hi'⟩
      have h3 := g.step (x + (i : ℕ))
      unfold StepsUp at h2
      dsimp only at h1 h2
      rw [h1]
      split_ifs with h4
      · have h5 := h2.1 h4
        omega
      · have h5 : ¬ g (x + (i : ℕ) + 1) = g (x + (i : ℕ)) + 1 := fun h6 ↦ h4 (h2.2 h6)
        omega
    · rw [redraw_outside x σ h hz, hg z hz]

open Classical in
/-- **The law is uniform**: two fronts that agree with `h` outside the window are reached from `h`
with equally many permutations. -/
theorem sum_redraw_eq {g' : Front} (hg : SameOutside m x h g) (hg' : SameOutside m x h g') (r : ℝ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), (if h.redraw x σ = g then r else 0) =
      ∑ σ : Equiv.Perm (Fin (m + 1)), if h.redraw x σ = g' then r else 0 := by
  have h1 := sum_perm_eq (StepsUp (m := m) x g) (StepsUp (m := m) x g') (b := h.ups m x)
    ((card_stepsUp m x g).trans hg.ups_eq) ((card_stepsUp m x g').trans hg'.ups_eq) r
  have h2 : ∀ (g : Front) (_ : SameOutside m x h g) (σ : Equiv.Perm (Fin (m + 1))),
      (if h.redraw x σ = g then r else 0) =
        if ∀ j : Fin (m + 1), (σ j : ℕ) < h.ups m x ↔ StepsUp x g j then r else 0 :=
    fun g hg σ ↦ if_congr (redraw_eq_iff_stepsUp hg σ) rfl rfl
  rw [sum_congr rfl fun σ _ ↦ h2 g hg σ, sum_congr rfl fun σ _ ↦ h2 g' hg' σ]
  convert h1

open Classical in
/-- **The move is symmetric.** -/
theorem sum_redraw_symm (m : ℕ) (x : ℤ) (h g : Front) (r : ℝ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), (if h.redraw x σ = g then r else 0) =
      ∑ σ : Equiv.Perm (Fin (m + 1)), if g.redraw x σ = h then r else 0 := by
  by_cases hg : SameOutside m x h g
  · rw [sum_redraw_eq hg (fun z _ ↦ rfl : SameOutside m x h h) r]
    refine sum_congr rfl fun σ _ ↦ if_congr ?_ rfl rfl
    rw [redraw_eq_iff_stepsUp (fun z _ ↦ rfl : SameOutside m x h h) σ,
      redraw_eq_iff_stepsUp hg.symm σ, hg.ups_eq]
  · have h1 : ∀ σ : Equiv.Perm (Fin (m + 1)), h.redraw x σ ≠ g := by
      rintro σ rfl
      exact hg (sameOutside_redraw x σ h)
    have h2 : ∀ σ : Equiv.Perm (Fin (m + 1)), g.redraw x σ ≠ h := by
      rintro σ rfl
      exact hg (sameOutside_redraw x σ g).symm
    rw [sum_congr rfl fun σ _ ↦ if_neg (h1 σ), sum_congr rfl fun σ _ ↦ if_neg (h2 σ)]

end Front

end FiniteRangeExclusion.Growth
