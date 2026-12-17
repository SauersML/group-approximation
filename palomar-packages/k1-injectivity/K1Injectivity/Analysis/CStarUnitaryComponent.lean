/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # The identity component of the unitary group of a unital C-star algebra -/

@[expose] public section

namespace K1Injectivity

open Metric selfAdjoint

section Topological

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous group homomorphism carries the identity path component into the identity
path component: transport a path along the homomorphism. -/
theorem mapsTo_pathComponentOne (f : G →* H) (hf : Continuous f) {g : G}
    (hg : g ∈ Subgroup.pathComponentOne G) : f g ∈ Subgroup.pathComponentOne H := by
  have h₁ : Joined (1 : G) g := hg
  obtain ⟨γ⟩ := h₁
  have h₂ : Joined (1 : H) (f g) := ⟨(γ.map hf).cast (map_one f).symm rfl⟩
  exact h₂

end Topological

section CStar

variable {A : Type*} [CStarAlgebra A]

variable (A) in
/-- `U_0(A)`: the identity path component of the unitary group of a unital C-star algebra,
as a subgroup of `U(A)`.  It is normal, and (since the unitary group is locally path connected)
also open and closed. -/
def unitaryComponentOne : Subgroup (unitary A) := Subgroup.pathComponentOne (unitary A)

instance : (unitaryComponentOne A).Normal := Subgroup.Normal.pathComponentOne (unitary A)

theorem mem_unitaryComponentOne_iff {u : unitary A} :
    u ∈ unitaryComponentOne A ↔ Joined (1 : unitary A) u := Iff.rfl

end CStar

end K1Injectivity
