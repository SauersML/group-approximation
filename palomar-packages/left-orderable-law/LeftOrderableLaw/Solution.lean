/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.Cuts
public import LeftOrderableLaw.Engel
public import LeftOrderableLaw.TwoLetters

/-!
# Proof of the two theorems

Let `H` be a finitely generated subgroup, not trivial, of a left-orderable group with a law.  Then
`H` has a left order and satisfies the same law.

1. By the law any two elements of `H` satisfy a nontrivial relation of bounded length
   (`TwoLetters.lean`).
2. `H` acts on the complete chain of its lower sets, and no proper lower set that contains `1` is
   fixed by all of `H` (`Cuts.lean`).
3. One element of a group can move finitely many intervals (`Moving.lean`).  So two subgroups
   without common fixed points near the top of the chain would contain two elements without a short
   relation (`Walk.lean`, `NearTop.lean`).
4. Hence the elements with fixed points near the top form a proper normal subgroup, and all others
   move everything near the top up or down.  This is a preorder on `H` that is invariant from both
   sides (`TopOrder.lean`).
5. Such a group maps onto the integers (`Translation.lean`).

The `n`-Engel condition is a law, and a right order becomes a left order by inversion
(`Engel.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

/-- **A left-orderable group that satisfies a law is locally indicable.**  This answers a question
of Navas (2007, repeated in 2014). -/
theorem main_result {G : Type*} [Group G] (hG : LeftOrderable G) (hw : SatisfiesLaw G) :
    LocallyIndicable G := by
  intro H hH hne
  haveI : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  haveI : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hne
  obtain ⟨o, ho⟩ := hG
  letI : LinearOrder H := LinearOrder.lift' (Subtype.val : H → G) Subtype.val_injective
  exact exists_surjective_int_of_leftOrder (fun a b c h ↦ ho a b c h)
    (hw.subgroup H).hasShortRelations

/-- **Every right-orderable `n`-Engel group is locally indicable.**  This answers a question of
Herzog, Longobardi and Maj (2009), which is equivalent to one of Rhemtulla. -/
theorem engel_result {G : Type*} [Group G] (hG : RightOrderable G) (n : ℕ) (h : IsEngel n G) :
    LocallyIndicable G :=
  main_result hG.leftOrderable h.satisfiesLaw

end LeftOrderableLaw
