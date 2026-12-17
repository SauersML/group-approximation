/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# The definitions

The shared block repeats the five definitions of the statement byte for byte.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LeftOrderableLaw/Challenge.lean` and `LeftOrderableLaw/Defs.lean`)

set_option autoImplicit false

namespace LeftOrderableLaw

/-- A group is left-orderable if it admits a total order that is invariant under multiplication on
the left. -/
def LeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, b ≤ c → a * b ≤ a * c

/-- The same with a total order that is invariant under multiplication on the right. -/
def RightOrderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, b ≤ c → b * a ≤ c * a

/-- A group satisfies a law if some nontrivial element `w` of a free group of finite rank `n`
becomes `1` whenever its `n` letters are replaced by elements of the group. -/
def SatisfiesLaw (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (w : FreeGroup (Fin n)), w ≠ 1 ∧ ∀ f : Fin n → G, FreeGroup.lift f w = 1

/-- A group is `n`-Engel if `[x, y, ..., y] = 1` for all `x` and `y`, with `n` letters `y`.  Here
`[z, y] = z⁻¹ y⁻¹ z y`, and this operation is applied `n` times, beginning with `z = x`. -/
def IsEngel (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ x y : G, (fun z ↦ z⁻¹ * y⁻¹ * z * y)^[n] x = 1

/-- A group is locally indicable if every finitely generated subgroup other than the trivial one
maps onto the integers. -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ

-- END SHARED BLOCK

end LeftOrderableLaw
