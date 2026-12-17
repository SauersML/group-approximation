/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Spaces whose homotopy groups in degree at least two vanish

`HigherHomotopyTrivial X` says that `π_k(X, x)` has one element for all `k ≥ 2` and all `x`.  A
space is aspherical if it is connected and has this property.

* `HigherHomotopyTrivial.of_isCoveringMap`: if `E → X` is a covering map onto `X` and `E` has the
  property, then `X` has it.
* `HigherHomotopyTrivial.of_isCoveringMap_base`: if `X` has it, then every covering space has it.
* `HigherHomotopyTrivial.of_contractible`, `HigherHomotopyTrivial.of_dominated`,
  `HigherHomotopyTrivial.of_homotopyEquiv`: contractible spaces have the property, and it passes
  along homotopy equivalences.
* `connectedSpace_and_higherHomotopyTrivial`: if a connected covering space of `X` has the property,
  then `X` is aspherical.  `connectedSpace_and_higherHomotopyTrivial_of_action` is the case of the
  quotient by a group action, and `connectedSpace_and_higherHomotopyTrivial_of_contractible` that of
  a contractible covering space.

Mathlib defines the homotopy groups by maps of the cube `N → I` that send the boundary to the base
point.  Two facts about the cube carry the proofs: its boundary is connected if `N` has at least two
elements (`isPreconnected_boundary`), and a map of the cube is null-homotopic relative to the
boundary as soon as it can be deformed to a constant map through maps that are constant on the
boundary (`homotopic_const_of_sweep`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open scoped unitInterval

noncomputable section

variable {N : Type*} {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-! ## The boundary of a cube is connected -/

/-! ## When a homotopy group has one element -/

/-- A homotopy group has one element if and only if every map of the cube is null-homotopic. -/
theorem subsingleton_homotopyGroup_iff {x : X} : Subsingleton (HomotopyGroup N X x) ↔
    ∀ f : GenLoop N X x, GenLoop.Homotopic f GenLoop.const := by
  constructor
  · intro h f
    have e : ∀ a b : HomotopyGroup N X x, a = b := fun a b ↦ Subsingleton.elim a b
    exact Quotient.exact (s := GenLoop.Homotopic.setoid N x)
      (e (Quotient.mk (GenLoop.Homotopic.setoid N x) f)
        (Quotient.mk (GenLoop.Homotopic.setoid N x) GenLoop.const))
  · intro h
    refine ⟨?_⟩
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (s := GenLoop.Homotopic.setoid N x) ((h f).trans (h g).symm)

/-- To give a homotopy relative to `S`, as a function on the product. -/
theorem homotopicRel_mk {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {f₀ f₁ : C(A, Y)}
    {S : Set A} (K : I × A → Y) (hK : Continuous K) (h0 : ∀ a, K (0, a) = f₀ a)
    (h1 : ∀ a, K (1, a) = f₁ a) (hS : ∀ t, ∀ a ∈ S, K (t, a) = f₀ a) : f₀.HomotopicRel f₁ S :=
  ⟨{  toFun := K
      continuous_toFun := hK
      map_zero_left := h0
      map_one_left := h1
      prop' := hS }⟩

/-! ## Covering spaces -/

/-! ## Deformations that move the boundary -/

/-! ## Homotopy equivalences and contractible spaces -/

/-! ## The statements about all degrees -/

/-- The homotopy groups in degree at least two vanish, for every base point. -/
def HigherHomotopyTrivial (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : X, Subsingleton (HomotopyGroup.Pi k X x)

namespace HigherHomotopyTrivial

end HigherHomotopyTrivial

end

end AsphericalHopfQuestion.Aspherical
