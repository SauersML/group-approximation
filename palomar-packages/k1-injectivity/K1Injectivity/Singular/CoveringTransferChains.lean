/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.RealProjectiveSpace
public import K1Injectivity.Singular.SingularCohomology

/-! # The mod-2 transfer of the double cover `Sⁿ → RPⁿ` on singular chains -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory AlgebraicTopology Limits

namespace K1Injectivity.Singular

/-- The mod-2 coefficient module `ZMod 2` as a `ModuleCat (ZMod 2)` object. -/
abbrev transferCoeff : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

end K1Injectivity.Singular
