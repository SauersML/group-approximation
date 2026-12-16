/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Compare
public import LocallyIndicableNonsofic.Defs
public import LocallyIndicableNonsofic.FirstGroup.Main

/-!
# Proof of the statement in `LocallyIndicableNonsofic/Challenge.lean`

`FirstGroup.exists_group` gives a finitely generated group that is locally indicable, with an element `c ≠ 1` that goes close to
`1` in every good enough approximate representation by unitary matrices. `Compare.lean` translates this into the definitions of
the statement, which are repeated in `Defs.lean` byte for byte.
-/

@[expose] public section

set_option autoImplicit false

namespace LocallyIndicableNonsofic

/-- There is a finitely generated locally indicable group that is not hyperlinear, and so not
sofic. In particular, locally indicable groups need not be sofic. -/
theorem main_result :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ IsLocallyIndicable G ∧ ¬ IsHyperlinear G ∧ ¬ IsSofic G := by
  obtain ⟨G, _, c, hfg, -, hind, hc, h⟩ := FirstGroup.exists_group
  have hG : ¬ IsHyperlinear G := not_isHyperlinear_of_central hc h
  refine ⟨G, inferInstance, hfg, fun H h1 h2 => ?_, hG, fun hs => hG (isHyperlinear_of_isSofic hs)⟩
  obtain ⟨χ, hχ⟩ := hind H h1 h2
  exact exists_surjective χ hχ

end LocallyIndicableNonsofic
