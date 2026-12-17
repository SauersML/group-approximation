/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The definitions

The shared block repeats the three definitions of the statement byte for byte.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LeftOrderableLaw/Challenge.lean` and `LeftOrderableLaw/Defs.lean`)

set_option autoImplicit false

namespace LeftOrderableLaw

/-- A group is left-orderable if it admits a total order that is invariant under multiplication on
the left. -/
def LeftOrderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, b ≤ c → a * b ≤ a * c

/-- A group satisfies a law if some nontrivial element `w` of a free group of finite rank `n`
becomes `1` whenever its `n` letters are replaced by elements of the group. -/
def SatisfiesLaw (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (w : FreeGroup (Fin n)), w ≠ 1 ∧ ∀ f : Fin n → G, FreeGroup.lift f w = 1

/-- A group is locally indicable if every finitely generated subgroup other than the trivial one
maps onto the integers. -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ

-- END SHARED BLOCK

end LeftOrderableLaw
