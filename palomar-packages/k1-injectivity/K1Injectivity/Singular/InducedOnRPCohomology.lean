/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.CohomologyCupProduct
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.RealProjectiveSpace
public import K1Injectivity.Singular.SingularCohomology
public import K1Injectivity.Singular.SingularCohomologyHomotopyInvariance

/-! # Pullback on singular cohomology of the descended odd map -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory AlgebraicTopology

namespace K1Injectivity.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The `k`-th singular cohomology of `S^n` with `ZMod 2` coefficients, as an
object of `ModuleCat (ZMod 2)`. -/
noncomputable def sphereCohomology (n k : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (singularCohomologyZMod2 k).obj (Opposite.op (TopCat.of (Sphere n)))

end K1Injectivity.Singular
