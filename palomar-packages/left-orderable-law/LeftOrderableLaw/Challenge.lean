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
# A left-orderable group that satisfies a law is locally indicable

Andrés Navas asked this in 2007: *On the dynamics of (left) orderable groups*, arXiv:0710.2466,
page 26 of version 1 and page 32 of version 6 ("orderable" means left-orderable there):

> The (apparently easier) question of the local indicability for orderable groups satisfying a
> non-trivial law (or identity) is still interesting.

And again in 2014: *Groups, orders, and laws*, arXiv:1405.0912v1, page 2:

> In our approach, we should stress that even for left-orderable groups satisfying a law, local
> indicability remains an open question.

`main_result` answers this question: these groups are locally indicable.

M. Herzog, P. Longobardi and M. Maj, *Engel conditions on orderable groups and in combinatorial
problems*, slides, Bath, 13 August 2009, page 70 of the file (RO means right-orderable):

> Is every RO k-Engel group locally indicable?

`engel_result` answers it: yes.  For `k ≤ 4` this was known (Longobardi and Maj, 1997).

## Vocabulary
* `LeftOrderable` and `LocallyIndicable` are as on page 2 of the paper of 2014: "it admits a total
  order relation that is invariant under left multiplication", and "every finitely-generated
  subgroup homomorphically surjects into ℤ".
* `SatisfiesLaw` is the usual notion of a nontrivial law `W(a_1, ..., a_n) = id`.  A nontrivial
  element of `FreeGroup (Fin n)` is the same as a nonempty reduced word in `n` letters.
* `RightOrderable` and `IsEngel` are as on pages 70 and 2 of the slides.  The slides do not say
  which commutator `[x, y]` is meant; here it is `x⁻¹ y⁻¹ x y`.
* `Subgroup.FG` means "finitely generated", and `Multiplicative ℤ` is the group of integers.

## Scope, mismatches and limitations
* The trivial subgroup has no homomorphism onto ℤ.  It is left out, as on page 70 of the slides.
* The group may have any cardinality and live in any universe.
* The larger question of Linnell, whether every left-orderable group without non-abelian free
  subgroups is locally indicable, is not answered: such a group need not satisfy a law.
* The axioms are `propext`, `Classical.choice`, `Quot.sound`.  No human expert has reviewed this.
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

/-- **A left-orderable group that satisfies a law is locally indicable.**  This answers a question
of Navas (2007, repeated in 2014). -/
theorem main_result {G : Type*} [Group G] (hG : LeftOrderable G) (hw : SatisfiesLaw G) :
    LocallyIndicable G := by
  sorry

/-- **Every right-orderable `n`-Engel group is locally indicable.**  This answers a question of
Herzog, Longobardi and Maj (2009), which is equivalent to one of Rhemtulla. -/
theorem engel_result {G : Type*} [Group G] (hG : RightOrderable G) (n : ℕ) (h : IsEngel n G) :
    LocallyIndicable G := by
  sorry

end LeftOrderableLaw
