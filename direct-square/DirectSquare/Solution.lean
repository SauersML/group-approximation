/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DirectSquare.Main

/-!
# Proof of the statement in `DirectSquare/Challenge.lean`

1. `Relations`, `Letters`: in a group with nine letters and 27 relations, one
   element `y` commutes with all letters, and `y * y = 1`.
2. `PresentedRing`: the ring `R` has these letters as units, an element `1/2`,
   and the same relations with `z = -1`.
3. `Split`: the element `y` cuts `R` into two pieces, and each of them is `R`
   again. So `R` is isomorphic to `R × R`.
4. `Model`: `R` acts on the functions of two real variables, so it is not zero.
5. `Steinberg`, `SteinbergProduct`: the Steinberg group of a product of two
   rings is the product of the Steinberg groups.
6. `WordGroup`, `FreeRing`, `SteinbergQuotient`: the Steinberg group `St_5` of a
   finitely presented ring is finitely presented.
7. `Main`: so `St_5(R)` is the group.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `DirectSquare/Challenge.lean` and `DirectSquare/Solution.lean`)

set_option autoImplicit false

namespace DirectSquare

-- END SHARED BLOCK

/-- There is a finitely presented group, not trivial, that is isomorphic to its
direct square. This answers Problem FP2 of the World of Groups list. -/
theorem exists_group_iso_square :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧ Nontrivial G ∧ Nonempty (G ≃* G × G) := by
  obtain ⟨A, _, hA, _, ⟨e⟩⟩ := exists_ring_iso_square
  exact ⟨SteinbergGroup (Fin 5) A, inferInstance, steinberg_iso_square hA e⟩

/-- The weaker question, Problem 21.47 of the Kourovka Notebook: there is a finitely presented
group `G` that is isomorphic to `G × H` for some nontrivial group `H`. This theorem is not compared
with the Challenge. -/
theorem exists_group_iso_prod :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.IsFinitelyPresented G ∧ Nontrivial H ∧ Nonempty (G ≃* G × H) := by
  obtain ⟨G, _, h1, h2, h3⟩ := exists_group_iso_square
  exact ⟨G, G, inferInstance, inferInstance, h1, h2, h3⟩

end DirectSquare
