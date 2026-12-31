/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Contours
public import ColdIsingBox.Stepped.Removal
public import ColdIsingBox.Ising.InterfaceWeight

/-!
# The probability of a stepped interface

The formula for the probability of an interface through its energy and the clusters of contours near
it holds for every boundary condition from whose free set every site escapes, so in particular for
the staircase (`massOf_stair_near`).  The staircase has the properties that `Stepped/Removal` asks
for (`stepData_stair`).  So, up to a constant and a very small error, the probability of a stepped
interface is its `stepWeight`, which splits over the special group and the standard groups.
-/

@[expose] public section

set_option autoImplicit false

open Contours (Site bd spins cost Escapes)
open ColdIsing.Frame (cylinder)
open ColdIsing.Mixing

namespace ColdIsing.Stepped

open scoped Classical in
/-- **The probability of a stepped interface**, written with the clusters near it. -/
theorem massOf_stair_near {L i P Q : ℕ} (hQ : 1 ≤ Q) {β : ℝ} (hβ : 72 ≤ β)
    (U : Finset (Site 3)) (n : ℕ) :
    ∃ t : ℝ, |t| ≤ 12 * (cylinder (base 1 L 0) P Q).card * Real.exp (-(β - 72) * (n + 1)) ∧
      Bubbles.massOf β (stairSpins L i) (cylinder (base 1 L 0) P Q) U =
        InterfaceWeight.scale β (stairSpins L i) (cylinder (base 1 L 0) P Q) *
          Real.exp (-(β * ((cost (stairSpins L i) (cylinder (base 1 L 0) P Q) U : ℝ) -
              cost (stairSpins L i) (cylinder (base 1 L 0) P Q) ∅) +
            InterfaceWeight.nearSum β (cylinder (base 1 L 0) P Q) n
              (bd (spins (stairSpins L i) U)))) * Real.exp t := by
  obtain ⟨t, ht, h⟩ := InterfaceWeight.massOf_near (d := 3) (β := β) (by norm_num)
    (by norm_num; exact hβ) (escapes_stair (L := L) (i := i) (P := P) hQ) U n
  refine ⟨t, ?_, h⟩
  have e1 : (4 : ℝ) * ((3 : ℕ) : ℝ) = 12 := by norm_num
  have e2 : β - 24 * ((3 : ℕ) : ℝ) = β - 72 := by norm_num
  rw [e1, e2] at ht
  exact ht

/-- The staircase of the box with `i` lowered columns. -/
def boxStair (L i : ℕ) : Walls.Cell 2 → ℤ :=
  stair ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ)) ((L : ℤ) + 1 - (i / 2 : ℕ)) ((L : ℤ) + 1)

theorem stairSpins_eq (L i : ℕ) : stairSpins L i = Columns.ground (boxStair L i) := by
  funext x
  have e : Columns.ground (boxStair L i) x =
      ((Walls.flat (boxStair L i (Fin.tail x)) (x 0) : ℤ) : ZMod 2) := rfl
  rw [e]
  unfold stairSpins stairOut boxStair
  by_cases h : stair ((L : ℤ) + 1 - ((i + 1) / 2 : ℕ)) ((L : ℤ) + 1 - (i / 2 : ℕ)) ((L : ℤ) + 1)
      (Fin.tail x) ≤ x 0
  · rw [ite_eq_left (decide_eq_true h), Walls.Compose.flat_of_le h, Int.cast_zero]
  · rw [ite_eq_right (fun h' ↦ h (of_decide_eq_true h')), Walls.Compose.flat_of_lt (not_le.1 h),
      Int.cast_one]

/-- **The staircase has the properties that the removal of groups asks for.** -/
theorem stepData_stair {L i H : ℕ} (hH : 8 ≤ H) : StepData (boxStair L i) (base 1 L 0) H := by
  have ha : (L : ℤ) + 1 - ((i + 1) / 2 : ℕ) ≤ (L : ℤ) + 1 := by omega
  have hc : (L : ℤ) + 1 - (i / 2 : ℕ) ≤ (L : ℤ) + 1 := by omega
  refine ⟨tame ha hc, fun x ↦ ?_, fun x hx ↦ ?_, hH⟩
  · unfold boxStair stair
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  set a : ℤ := (L : ℤ) + 1 - ((i + 1) / 2 : ℕ) with ha'
  set c : ℤ := (L : ℤ) + 1 - (i / 2 : ℕ) with hc'
  set M : ℤ := (L : ℤ) + 1 with hM
  have hval : ∀ y : Walls.Cell 2, boxStair L i y =
      if a ≤ y 0 ∧ M ≤ y 1 ∨ M ≤ y 0 ∧ c ≤ y 1 then 0 else 1 := fun y ↦ rfl
  have hout : ∀ y : Site 2, ¬((1 ≤ y 0 ∧ y 0 ≤ L) ∧ (1 ≤ y 1 ∧ y 1 ≤ L)) →
      y ∉ base 1 L 0 := fun y hy h ↦ hy (mem_square.1 h)
  have hco : ∀ (j m : Fin 2) (v : ℤ),
      (x + Pi.single j v : Site 2) m = x m + if m = j then v else 0 := by
    intro j m v
    rw [Pi.add_apply, Pi.single_apply]
  have hsq : ¬((1 ≤ x 0 ∧ x 0 ≤ L) ∧ (1 ≤ x 1 ∧ x 1 ≤ L)) := fun h ↦ hx (mem_square.2 h)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsame : ∀ y z : Walls.Cell 2, boxStair L i y = boxStair L i z →
      ((boxStair L i y : ℤ) : ZMod 2) = (boxStair L i z : ZMod 2) := fun y z h ↦ by rw [h]
  by_cases hz : a ≤ x 0 ∧ M ≤ x 1 ∨ M ≤ x 0 ∧ c ≤ x 1
  · by_cases hs : 1 ≤ x 0 ∧ x 0 ≤ L
    · refine ⟨0, Or.inl fun n ↦ ⟨hout _ ?_, hsame _ _ ?_⟩⟩
      · rw [hco 0 0, hco 0 1, if_pos rfl, if_neg h10]
        omega
      · rw [hval, hval, hco 0 0, hco 0 1, if_pos rfl, if_neg h10, add_zero, if_pos hz,
          if_pos (by omega)]
    · refine ⟨1, Or.inl fun n ↦ ⟨hout _ ?_, hsame _ _ ?_⟩⟩
      · rw [hco 1 0, hco 1 1, if_pos rfl, if_neg h01]
        omega
      · rw [hval, hval, hco 1 0, hco 1 1, if_pos rfl, if_neg h01, add_zero, if_pos hz,
          if_pos (by omega)]
  · by_cases hs : 1 ≤ x 0 ∧ x 0 ≤ L
    · refine ⟨0, Or.inr fun n ↦ ⟨hout _ ?_, hsame _ _ ?_⟩⟩
      · rw [hco 0 0, hco 0 1, if_pos rfl, if_neg h10]
        omega
      · rw [hval, hval, hco 0 0, hco 0 1, if_pos rfl, if_neg h10, add_zero, if_neg hz,
          if_neg (by omega)]
    · refine ⟨1, Or.inr fun n ↦ ⟨hout _ ?_, hsame _ _ ?_⟩⟩
      · rw [hco 1 0, hco 1 1, if_pos rfl, if_neg h01]
        omega
      · rw [hval, hval, hco 1 0, hco 1 1, if_pos rfl, if_neg h01, add_zero, if_neg hz,
          if_neg (by omega)]

open scoped Classical in
/-- **The probability of a stepped interface in the long cylinder** is a constant times its
`stepWeight`, up to the clusters with more than `H / 4` plaquettes. -/
theorem massOf_stair_stepWeight {L i H : ℕ} (hH : 1 ≤ H) {β : ℝ} (hβ : 72 ≤ β)
    (U : Finset (Site 3)) :
    ∃ t : ℝ, |t| ≤ 12 * (cylinder (base 1 L 0) H H).card *
        Real.exp (-(β - 72) * ((H / 4 : ℕ) + 1)) ∧
      Bubbles.massOf β (stairSpins L i) (cylinder (base 1 L 0) H H) U =
        InterfaceWeight.scale β (stairSpins L i) (cylinder (base 1 L 0) H H) *
          stepWeight (boxStair L i) β (base 1 L 0) H U * Real.exp t := by
  obtain ⟨t, ht, h⟩ := massOf_stair_near (L := L) (i := i) (P := H) hH hβ U (H / 4)
  refine ⟨t, ht, h.trans ?_⟩
  unfold stepWeight stepEnergy
  rw [stairSpins_eq]

end ColdIsing.Stepped
