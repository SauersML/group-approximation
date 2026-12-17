/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Compare
public import LocallyIndicableNonsofic.Defs
public import LocallyIndicableNonsofic.FirstGroup.Main

/-!
# Proofs of the two statements in `LocallyIndicableNonsofic/Challenge.lean`

`FreeCopies.central_to_one` says that the central element goes close to `1` in every good enough approximate representation by
unitary matrices.  `Compare.lean` translates this into the definitions of the statement, and the test follows.

`FirstGroup.exists_group` gives a finitely generated, left-orderable, locally indicable group with the data `FreeCopies` and a
central element that is not `1`.  By the test it is not hyperlinear.
-/

@[expose] public section

set_option autoImplicit false

namespace LocallyIndicableNonsofic

/-- **A test for groups that are not hyperlinear.** A group with the data `FreeCopies` is not
hyperlinear, and so not sofic, unless its central element is `1`. -/
theorem not_isHyperlinear_of_freeCopies (G : Type) [Group G] (H : FreeCopies G)
    (hc : H.central ≠ 1) : ¬ IsHyperlinear G ∧ ¬ IsSofic G := by
  have hG : ¬ IsHyperlinear G := not_isHyperlinear_of_central hc fun ε hε => H.central_to_one hε
  exact ⟨hG, fun hs => hG (isHyperlinear_of_isSofic hs)⟩

/-- There is a finitely generated group that is left-orderable and locally indicable, but not
hyperlinear, and so not sofic. -/
theorem main_result :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsLeftOrderable G ∧ IsLocallyIndicable G ∧
      ¬ IsHyperlinear G ∧ ¬ IsSofic G := by
  obtain ⟨G, inst, H, hfg, hord, hind, hc⟩ := FirstGroup.exists_group
  refine ⟨G, inst, hfg, hord, fun K h1 h2 => ?_, not_isHyperlinear_of_freeCopies G H hc⟩
  obtain ⟨χ, hχ⟩ := hind K h1 h2
  exact exists_surjective χ hχ

end LocallyIndicableNonsofic
