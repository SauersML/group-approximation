/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# A left-orderable group that satisfies a law is locally indicable

Andrés Navas asked this in 2007.  *On the dynamics of (left) orderable groups*, Ann. Inst. Fourier
60 (2010), 1685–1740, arXiv:0710.2466v6, page 32, already in version 1 of October 2007, page 26,
verbatim ("orderable" means left-orderable there):

> The (apparently easier) question of the local indicability for orderable groups satisfying a
> non-trivial law (or identity) is still interesting.

*Groups, orders, and laws*, Groups Geom. Dyn. 8 (2014), 863–882, arXiv:1405.0912v1, page 2,
verbatim:

> In our approach, we should stress that even for left-orderable groups satisfying a law, local
> indicability remains an open question.

The theorem below answers this question: these groups are locally indicable.

## Vocabulary

* `LeftOrderable` and `LocallyIndicable` are the two notions as the second paper recalls them on
  page 2: "a group is said to be *left-orderable* if it admits a total order relation that is
  invariant under left multiplication", and "does every finitely-generated subgroup homomorphically
  surjects into ℤ".
* `SatisfiesLaw` is the usual notion of a nontrivial law `W(a_1, ..., a_n) = id`.  A nontrivial
  element of `FreeGroup (Fin n)` is the same as a nonempty reduced word in `n` letters.
* `Subgroup.FG` is Mathlib's "finitely generated", and `Multiplicative ℤ` is the group of integers,
  written multiplicatively.

## Scope, mismatches and limitations

* The trivial subgroup has no homomorphism onto the integers.  It is left out, as in the slides of
  M. Herzog, P. Longobardi and M. Maj (Bath, 13 August 2009, page 70 of the file): "every non
  trivial finitely generated subgroup of G has an infinite cyclic factor group".
* The group may have any cardinality and live in any universe.
* The larger question of Linnell, whether every left-orderable group without non-abelian free
  subgroups is locally indicable, is not answered: such a group need not satisfy a law.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work.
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

/-- **A left-orderable group that satisfies a law is locally indicable.**  This answers a question
of Navas (2007, repeated in 2014). -/
theorem main_result {G : Type*} [Group G] (hG : LeftOrderable G) (hw : SatisfiesLaw G) :
    LocallyIndicable G := by
  sorry

end LeftOrderableLaw
