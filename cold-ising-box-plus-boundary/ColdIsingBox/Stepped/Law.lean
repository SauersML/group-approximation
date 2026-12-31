/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Contours
public import ColdIsingBox.Ising.InterfaceWeight

/-!
# The probability of a stepped interface

The formula for the probability of an interface through its energy and the clusters of contours near
it holds for every boundary condition from whose free set every site escapes, so in particular for
the staircase. This is the first half of P5 of the plan; the second half is to split the energy and
the clusters over the special group and the standard groups.
-/

@[expose] public section

set_option autoImplicit false

open Contours (Site bd spins cost)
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

end ColdIsing.Stepped
