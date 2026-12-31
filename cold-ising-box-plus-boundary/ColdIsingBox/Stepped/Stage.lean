/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.Step
public import ColdIsingBox.Stepped.Walls

/-!
# The stepped box has the staircase as its ground state

Only the boundary sites next to the free set matter. There the boundary condition of the stepped
box agrees with `decide (stair a₀ c₀ M (x₁, x₂) ≤ x₀)`, with `M = L + 1` and `a₀`, `c₀` the ends of
the two rays.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open Contours (Site)
open ColdIsing.Stages ColdIsing.Spins
open ColdIsing.Frame (cylinder)
open ColdIsing.Mixing

namespace ColdIsing.Stepped

/-- The boundary condition of the staircase. -/
def stairOut (L i : ℕ) (x : Site 3) : Bool :=
  decide (stair ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ)) ((L : ℤ) + 1 - (i / 2 : ℕ)) ((L : ℤ) + 1)
    (Fin.tail x) ≤ x 0)

/-- The box of heights `-P, …, Q - 1` over the square, with the staircase outside. -/
noncomputable def stairStage (L P Q i : ℕ) : Stage 3 :=
  ⟨cylinder (base 1 L 0) P Q, stairOut L i⟩

/-- **The stages with a staircase ground state**: what is left of Proposition 2 in dimension three.
-/
def StairRelaxes : Prop :=
  ∃ C₁ : ℕ, ∀ C : ℕ, C₁ ≤ C → ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ P Q : ℕ, 2 * (C * Nat.log 2 L) ≤ P → 2 * (C * Nat.log 2 L) ≤ Q →
      P ≤ L + 6 * (C * Nat.log 2 L) + 1 → Q ≤ L + 6 * (C * Nat.log 2 L) + 1 →
      ∀ i, 1 ≤ i → i ≤ 2 * L →
        Relaxes b ((L : ℝ) ^ (c₀ * b)) (err 1 L) (stairStage L P Q i)

theorem mem_square {L : ℕ} {t : Fin 2 → ℤ} :
    t ∈ base 1 L 0 ↔ (1 ≤ t 0 ∧ t 0 ≤ L) ∧ (1 ≤ t 1 ∧ t 1 ≤ L) := by
  rw [mem_base, Fin.forall_fin_two]
  norm_num

theorem side_even (L j : ℕ) (h : j < L) : side L (2 * j) = ((L : ℤ) - j, (L : ℤ) + 1) := by
  unfold side
  rw [if_pos (by omega), if_pos (by omega), show 2 * j / 2 = j by omega]

theorem side_odd (L j : ℕ) (h : j < L) : side L (2 * j + 1) = ((L : ℤ) + 1, (L : ℤ) - j) := by
  unfold side
  rw [if_pos (by omega), if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

/-- The first `i` neighbours of the square are where the staircase is `0`. -/
theorem side_iff_stair {L i : ℕ} (hi : i ≤ 2 * L) {s t : ℤ}
    (hnot : ¬((1 ≤ s ∧ s ≤ L) ∧ (1 ≤ t ∧ t ≤ L)))
    (hnear : (1 ≤ s ∧ s ≤ L) ∧ (t = 0 ∨ t = L + 1) ∨ (1 ≤ t ∧ t ≤ L) ∧ (s = 0 ∨ s = L + 1)) :
    (∃ k < i, (s, t) = side L k) ↔
      stair ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ)) ((L : ℤ) + 1 - (i / 2 : ℕ)) ((L : ℤ) + 1)
        ![s, t] = 0 := by
  have e : stair ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ)) ((L : ℤ) + 1 - (i / 2 : ℕ)) ((L : ℤ) + 1)
        ![s, t] = 0 ↔
      ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ) ≤ s ∧ (L : ℤ) + 1 ≤ t) ∨
        ((L : ℤ) + 1 ≤ s ∧ (L : ℤ) + 1 - (i / 2 : ℕ) ≤ t) := by
    unfold stair
    change (if (L : ℤ) + 1 - ((i + 1) / 2 : ℕ) ≤ s ∧ (L : ℤ) + 1 ≤ t ∨
          (L : ℤ) + 1 ≤ s ∧ (L : ℤ) + 1 - (i / 2 : ℕ) ≤ t then (0 : ℤ) else 1) = 0 ↔
        ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ) ≤ s ∧ (L : ℤ) + 1 ≤ t) ∨
          ((L : ℤ) + 1 ≤ s ∧ (L : ℤ) + 1 - (i / 2 : ℕ) ≤ t)
    by_cases hc : (L : ℤ) + 1 - ((i + 1) / 2 : ℕ) ≤ s ∧ (L : ℤ) + 1 ≤ t ∨
        (L : ℤ) + 1 ≤ s ∧ (L : ℤ) + 1 - (i / 2 : ℕ) ≤ t
    · rw [if_pos hc]
      exact iff_of_true rfl hc
    · rw [if_neg hc]
      exact iff_of_false one_ne_zero hc
  rw [e]
  constructor
  · rintro ⟨k, hk, h⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [side_even L j (by omega), Prod.mk.injEq] at h
      omega
    · rw [side_odd L j (by omega), Prod.mk.injEq] at h
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = L - s := ⟨((L : ℤ) - s).toNat, by omega⟩
      refine ⟨2 * j, by omega, ?_⟩
      rw [side_even L j (by omega), Prod.mk.injEq]
      omega
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = L - t := ⟨((L : ℤ) - t).toNat, by omega⟩
      refine ⟨2 * j + 1, by omega, ?_⟩
      rw [side_odd L j (by omega), Prod.mk.injEq]
      omega

open scoped Classical in
/-- Next to the free set the two boundary conditions agree. -/
theorem stepB_eq_stairOut {L P Q i : ℕ} (hi : i ≤ 2 * L) (hQ : 1 ≤ Q) {u w : Site 3}
    (hu : u ∈ cylinder (base 1 L 0) P Q) (hw : w ∉ cylinder (base 1 L 0) P Q) (hadj : Adj u w) :
    stepB L i w = stairOut L i w := by
  rw [mem_cylinder'] at hu hw
  obtain ⟨⟨hu1, hu2⟩, hub⟩ := hu
  rw [mem_square] at hub
  obtain ⟨j, hj⟩ := hadj
  have hco : ∀ m : Fin 3, m ≠ j → w m = u m := by
    intro m hm
    rcases hj with h | h
    · rw [h, Pi.add_apply, Pi.single_eq_of_ne hm, add_zero]
    · rw [h, Pi.add_apply, Pi.single_eq_of_ne hm, add_zero]
  have hcj : w j = u j + 1 ∨ u j = w j + 1 := by
    rcases hj with h | h
    · left
      rw [h, Pi.add_apply, Pi.single_eq_same]
    · right
      rw [h, Pi.add_apply, Pi.single_eq_same]
  have t0 : Fin.tail w 0 = w 1 := rfl
  have t1 : Fin.tail w 1 = w 2 := rfl
  have u0 : Fin.tail u 0 = u 1 := rfl
  have u1 : Fin.tail u 1 = u 2 := rfl
  rw [u0, u1] at hub
  have hone : ∀ x : Fin 2 → ℤ, ∀ a c M : ℤ, stair a c M x = 0 ∨ stair a c M x = 1 := by
    intro x a c M
    unfold stair
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold stepB stairOut
  refine decide_eq_decide.2 ?_
  have h01 := hone (Fin.tail w) ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ)) ((L : ℤ) + 1 - (i / 2 : ℕ))
    ((L : ℤ) + 1)
  by_cases h0 : w 0 = 0
  swap
  · omega
  -- at the height `0` the neighbour is beside the square
  have hj0 : j ≠ 0 := by
    intro h
    subst h
    have h1 : w 1 = u 1 := hco 1 (by decide)
    have h2 : w 2 = u 2 := hco 2 (by decide)
    refine hw ⟨by omega, ?_⟩
    rw [mem_square, t0, t1, h1, h2]
    exact hub
  have hu0 : w 0 = u 0 := hco 0 (Ne.symm hj0)
  have hnot : ¬((1 ≤ w 1 ∧ w 1 ≤ L) ∧ (1 ≤ w 2 ∧ w 2 ≤ L)) := by
    intro h
    refine hw ⟨by omega, ?_⟩
    rw [mem_square, t0, t1]
    exact h
  have hnear : (1 ≤ w 1 ∧ w 1 ≤ L) ∧ (w 2 = 0 ∨ w 2 = L + 1) ∨
      (1 ≤ w 2 ∧ w 2 ≤ L) ∧ (w 1 = 0 ∨ w 1 = L + 1) := by
    have hj' : j = 1 ∨ j = 2 := by
      have := j.isLt
      have h' : (j : ℕ) ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      rcases (show (j : ℕ) = 1 ∨ (j : ℕ) = 2 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj' with rfl | rfl
    · have h2 : w 2 = u 2 := hco 2 (by decide)
      omega
    · have h1 : w 1 = u 1 := hco 1 (by decide)
      omega
  have key := side_iff_stair hi hnot hnear
  have etail : (![w 1, w 2] : Fin 2 → ℤ) = Fin.tail w := by
    funext m
    fin_cases m <;> rfl
  rw [etail] at key
  rw [h0]
  constructor
  · rintro (h | ⟨_, h⟩)
    · omega
    · exact (key.1 h).le
  · intro h
    exact Or.inr ⟨rfl, key.2 (by omega)⟩

theorem halfStepRelaxes_of_stair (h : StairRelaxes) : HalfStepRelaxes := by
  obtain ⟨C₁, h⟩ := h
  refine ⟨max C₁ 1, fun C hC ↦ ?_⟩
  obtain ⟨b₀, c₀, h⟩ := h C (le_trans (le_max_left _ _) hC)
  refine ⟨b₀, c₀, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h⟩ := h b hb
  refine ⟨max L₀ 2, fun L hL P Q hP hQ hP' hQ' i hi hi' ↦ ?_⟩
  have hK : 1 ≤ C * Nat.log 2 L :=
    Nat.mul_pos (le_trans (le_max_right _ _) hC)
      (Nat.log_pos one_lt_two (le_trans (le_max_right _ _) hL))
  have hr := h L (le_trans (le_max_left _ _) hL) P Q hP hQ hP' hQ' i hi hi'
  refine relaxes_agree (fun u hu w hw hadj ↦ ?_) hr
  exact (stepB_eq_stairOut hi' (by omega) hu hw hadj).symm

end ColdIsing.Stepped
