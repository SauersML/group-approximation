/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernTotalRing
public import K1Injectivity.CharClass.CohomologyDegreeZero

/-! # The cohomology ring of a nonempty space is nontrivial -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

noncomputable section

/-- **The mod-2 cohomology ring of a nonempty space is nontrivial.**  `1` sits in
degree zero, where it is the unit class, and that is nonzero as soon as the space
has a point. -/
theorem nontrivial_totalH (X : TopCat.{0}) [Nonempty X] : Nontrivial (TotalH X) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  rw [← TotalH.of_one X] at h
  exact one_ne_zero_cohZero X ((TotalH.of_eq_zero_iff X 0 (one X)).mp h)

/-- The instance form.  Stated at a general `TopCat` so that instance search
reaches it through `TopCat.of` as well. -/
instance nontrivial_totalH_inst (X : TopCat.{0}) [Nonempty X] :
    Nontrivial (TotalH X) :=
  nontrivial_totalH X

end

end K1Injectivity.CharClass
