/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Stage

/-!
# The contours relax for a given stepped interface

The zero set of the staircase is closed upwards, so from each site outside the box a ray leads to
infinity outside the box on which the boundary condition does not change. Hence the general estimate
for the gas of contours applies: the mean of the variance of a function, conditionally on the
interface, is bounded by its energy. This is section 2 of the paper in dimension three (P3 of
PLAN.md).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open Contours (Site Escapes NoBubble bd spins)
open Bubbles (varOf coldFrom flipEnergy)
open ColdIsing.Frame (cylinder)
open ColdIsing.Stages ColdIsing.Spins ColdIsing.Mixing

namespace ColdIsing.Stepped

/-- The boundary condition of the staircase, with `0` for plus and `1` for minus. -/
def stairSpins (L i : ℕ) (x : Site 3) : ZMod 2 :=
  if stairOut L i x then 0 else 1

theorem escapes_stair {L i P Q : ℕ} (hQ : 1 ≤ Q) :
    Escapes (stairSpins L i) (cylinder (base 1 L 0) P Q) := by
  intro x hx
  set a : ℤ := (L : ℤ) + 1 - ((i + 1) / 2 : ℕ) with ha
  set c : ℤ := (L : ℤ) + 1 - (i / 2 : ℕ) with hc
  set M : ℤ := (L : ℤ) + 1 with hM
  have hval : ∀ y : Site 3, stair a c M (Fin.tail y) =
      if a ≤ y 1 ∧ M ≤ y 2 ∨ M ≤ y 1 ∧ c ≤ y 2 then 0 else 1 := fun y ↦ rfl
  have hspin : ∀ y z : Site 3, (stair a c M (Fin.tail y) ≤ y 0 ↔
      stair a c M (Fin.tail z) ≤ z 0) → stairSpins L i y = stairSpins L i z := by
    intro y z h
    have e : stairOut L i y = stairOut L i z := decide_eq_decide.2 h
    unfold stairSpins
    rw [e]
  have hout : ∀ y : Site 3, ¬((1 ≤ y 1 ∧ y 1 ≤ L) ∧ (1 ≤ y 2 ∧ y 2 ≤ L)) →
      y ∉ cylinder (base 1 L 0) P Q := by
    intro y hy h
    rw [mem_cylinder'] at h
    exact hy (mem_square.1 h.2)
  have hheight : ∀ y : Site 3, ¬(-(P : ℤ) ≤ y 0 ∧ y 0 < Q) → y ∉ cylinder (base 1 L 0) P Q := by
    intro y hy h
    rw [mem_cylinder'] at h
    exact hy h.1
  have hco : ∀ (j m : Fin 3) (v : ℤ),
      (x + Pi.single j v : Site 3) m = x m + if m = j then v else 0 := by
    intro j m v
    rw [Pi.add_apply, Pi.single_apply]
  have h01 : ∀ y : Site 3, 0 ≤ stair a c M (Fin.tail y) ∧ stair a c M (Fin.tail y) ≤ 1 := by
    intro y
    rw [hval]
    split_ifs <;> omega
  by_cases htop : (Q : ℤ) ≤ x 0
  · refine ⟨0, Or.inl fun n ↦ ⟨hheight _ ?_, hspin _ _ ?_⟩⟩
    · rw [hco, if_pos rfl]
      omega
    · have := h01 (x + Pi.single 0 (n : ℤ))
      have := h01 x
      rw [hco 0 0, if_pos rfl]
      omega
  by_cases hbot : x 0 < -(P : ℤ)
  · refine ⟨0, Or.inr fun n ↦ ⟨hheight _ ?_, hspin _ _ ?_⟩⟩
    · rw [hco, if_pos rfl]
      omega
    · have := h01 (x + Pi.single 0 (-(n : ℤ)))
      have := h01 x
      rw [hco 0 0, if_pos rfl]
      omega
  have hsq : ¬((1 ≤ x 1 ∧ x 1 ≤ L) ∧ (1 ≤ x 2 ∧ x 2 ≤ L)) := by
    intro h
    refine hx (mem_cylinder'.2 ⟨by omega, ?_⟩)
    exact mem_square.2 h
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  by_cases hz : a ≤ x 1 ∧ M ≤ x 2 ∨ M ≤ x 1 ∧ c ≤ x 2
  · -- the value is `0` here and stays so when a horizontal coordinate grows
    by_cases hs : 1 ≤ x 1 ∧ x 1 ≤ L
    · refine ⟨1, Or.inl fun n ↦ ⟨hout _ ?_, hspin _ _ ?_⟩⟩
      · rw [hco 1 1, hco 1 2, if_pos rfl, if_neg h21]
        omega
      · rw [hval, hval, hco 1 0, hco 1 1, hco 1 2, if_neg h10.symm, if_pos rfl, if_neg h21,
          add_zero, add_zero, if_pos hz, if_pos (by omega)]
    · refine ⟨2, Or.inl fun n ↦ ⟨hout _ ?_, hspin _ _ ?_⟩⟩
      · rw [hco 2 1, hco 2 2, if_pos rfl, if_neg h12]
        omega
      · rw [hval, hval, hco 2 0, hco 2 1, hco 2 2, if_neg h20.symm, if_neg h12, if_pos rfl,
          add_zero, add_zero, if_pos hz, if_pos (by omega)]
  · by_cases hs : 1 ≤ x 1 ∧ x 1 ≤ L
    · refine ⟨1, Or.inr fun n ↦ ⟨hout _ ?_, hspin _ _ ?_⟩⟩
      · rw [hco 1 1, hco 1 2, if_pos rfl, if_neg h21]
        omega
      · rw [hval, hval, hco 1 0, hco 1 1, hco 1 2, if_neg h10.symm, if_pos rfl, if_neg h21,
          add_zero, add_zero, if_neg hz, if_neg (by omega)]
    · refine ⟨2, Or.inr fun n ↦ ⟨hout _ ?_, hspin _ _ ?_⟩⟩
      · rw [hco 2 1, hco 2 2, if_pos rfl, if_neg h12]
        omega
      · rw [hval, hval, hco 2 0, hco 2 1, hco 2 2, if_neg h20.symm, if_neg h12, if_pos rfl,
          add_zero, add_zero, if_neg hz, if_neg (by omega)]

open scoped Classical in
/-- **The contours relax for a given stepped interface.** -/
theorem sum_varOf_stair_le {L i P Q : ℕ} (hQ : 1 ≤ Q) {β : ℝ} (hβ : coldFrom 3 ≤ β)
    {f : Finset (Site 3) → ℝ} {a b : ℝ}
    (hf : ∀ W ⊆ cylinder (base 1 L 0) P Q, a ≤ f W ∧ f W ≤ b) (n : ℕ) :
    ∑ U ∈ (cylinder (base 1 L 0) P Q).powerset.filter
        (fun U ↦ NoBubble (bd (spins (stairSpins L i) U))),
        varOf β (stairSpins L i) (cylinder (base 1 L 0) P Q) f U ≤
      ((cylinder (base 1 L 0) P Q).card : ℝ) ^ 2 * Real.exp (3 * β * n) *
          flipEnergy β (stairSpins L i) (cylinder (base 1 L 0) P Q) f +
        (cylinder (base 1 L 0) P Q).card * Real.exp (-(β - coldFrom 3) * n) * (b - a) ^ 2 :=
  Bubbles.sum_varOf_interfaces_le (by norm_num) hβ (escapes_stair hQ) hf n

end ColdIsing.Stepped
