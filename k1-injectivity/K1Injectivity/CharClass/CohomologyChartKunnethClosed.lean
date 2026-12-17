/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartInduction
public import K1Injectivity.CharClass.ProjectiveSpaceRingClosed

/-! # The projective-factor Künneth, unconditionally -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.CharClass.CPn

namespace K1Injectivity.CharClass

noncomputable section

namespace KnCP

/-- **The product form, unconditionally.**  Every class of degree `2 + m` on
`U × ℂP^d` is a pullback from `U` plus the degree-two generator cupped with a
class of degree `m`, for every base `U` and every rank. -/
theorem cpSplit_closed (d : ℕ) (hd : 1 ≤ d) : CPSplit d :=
  cpSplit_of_cpGenHyp (fun e _ => CPn.cpGenHyp e) d hd

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-- **Uniqueness of the `cpTop`-coefficient, unconditionally.**  With the previous
theorem: the restriction to the punctured piece is a split surjection whose kernel
is free of rank one on `cpTop`, at every rank and over an arbitrary base. -/
theorem cpTop_cup_injective_closed (hd : 1 ≤ d) (m : ℕ) (b : Hmod2 (TopCat.of U) m)
    (h : cup (cpTop U d) (pull (cpPrU U d) m b) = 0) : b = 0 :=
  cpTop_cup_injective U d hd (cpSplit_closed d hd) m b h

end KnCP

end

end K1Injectivity.CharClass
