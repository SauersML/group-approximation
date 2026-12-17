/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.MonodromyNontrivial
public import K1Injectivity.Singular.SmallChainsMore
public import K1Injectivity.Singular.SphereModTwoHomologyVanishingMore
public import K1Injectivity.Singular.SphereModTwoOneBase
public import K1Injectivity.Singular.Spheres

/-! # Mod-two top homology class of the sphere (Branch 2 construction) -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace K1Injectivity.Singular

/-- **Base case:** `H₁(S¹; F₂) ≅ F₂`. -/
def sphereModTwo_one_iso :
    homologyZMod2 (TopCat.of (Sphere 1)) 1 ≅ ModuleCat.of (ZMod 2) (ZMod 2) :=
  sphereModTwo_one_iso'

/-
**Top mod-two homology of `Sⁿ`:** `Hₙ(Sⁿ; F₂) ≅ F₂` for `n ≥ 1`.
-/
def sphereModTwoTop_iso :
    (n : ℕ) → 1 ≤ n →
      (homologyZMod2 (TopCat.of (Sphere n)) n ≅ ModuleCat.of (ZMod 2) (ZMod 2))
  | 0, h => absurd h (by omega)
  | 1, _ => sphereModTwo_one_iso
  | (m + 2), _ =>
      (sphereModTwoSuspension (m + 1) (m + 1) (by omega)) ≪≫
        sphereModTwoTop_iso (m + 1) (by omega)

end K1Injectivity.Singular
