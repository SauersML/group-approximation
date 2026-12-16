/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Sigma1Artin.Solution
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is
known, one where it holds and one where it fails. Nothing here is part of the
compared statement.
-/

set_option autoImplicit false

namespace Sigma1Artin

/-- The half labels of the example do not depend on the order of the two vertices. -/
example (q : ℕ) (x y : Vertex) : halfLabel q x y = halfLabel q y x := by
  cases x <;> cases y <;> rfl

/-- The six half labels of the example, as printed. -/
example : halfLabel 3 .v .s = 1 ∧ halfLabel 3 .u .w = 1 ∧ halfLabel 3 .u .v = 2 ∧
    halfLabel 3 .v .w = 2 ∧ halfLabel 3 .w .s = 2 ∧ halfLabel 3 .s .u = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The label `2` makes two generators commute. -/
example : (PresentedGroup.of Vertex.v * PresentedGroup.of Vertex.s :
      EvenArtinGroup (halfLabel 3)) = PresentedGroup.of Vertex.s * PresentedGroup.of Vertex.v := by
  have h := vertex_rel (q := 3) (n := 1) (x := Vertex.v) (y := Vertex.s)
    (by intro h; cases h) rfl
  rwa [pow_one, pow_one] at h

/-- Two reflections of a square, in the dihedral group of order eight. -/
def reflection : Bool → DihedralGroup 4
  | true => DihedralGroup.sr 0
  | false => DihedralGroup.sr 1

/-- The label `4` does not: two reflections of a square satisfy the relation
`(x y)² = (y x)²` and do not commute. -/
example : (PresentedGroup.of true * PresentedGroup.of false :
      EvenArtinGroup fun _ _ : Bool => 2) ≠ PresentedGroup.of false * PresentedGroup.of true := by
  have hrel : ∀ r ∈ evenArtinRels (fun _ _ : Bool => 2), FreeGroup.lift reflection r = 1 := by
    rintro r ⟨x, y, -, rfl⟩
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    revert x y
    decide
  intro h
  have h1 := congrArg (PresentedGroup.toGroup hrel) h
  simp only [map_mul, PresentedGroup.toGroup.of] at h1
  revert h1
  decide

/-- The group of the example is not trivial: the generator `s` is not `1`. -/
example : (PresentedGroup.of Vertex.s : EvenArtinGroup (halfLabel 3)) ≠ 1 := by
  obtain ⟨χ, hχ, -⟩ := kochloukova_kernel_fg
  intro h
  have h1 := hχ Vertex.s
  rw [h, map_one] at h1
  simpa [weight] using congrArg Multiplicative.toAdd h1

end Sigma1Artin
