/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.Homotopy
public import K1Injectivity.Singular.InducedOnRPCohomology
public import K1Injectivity.Singular.KroneckerNaturality
public import K1Injectivity.Singular.MonodromyNontrivial
public import K1Injectivity.Singular.SmallChainsMore
public import K1Injectivity.Singular.SphereModTwoHomologyVanishingMore
public import K1Injectivity.Singular.SphereModTwoTopClass
public import K1Injectivity.Singular.Spheres

/-! # Prompt 04 Lean target: construct sphere mod-two top homology generator data -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace K1Injectivity.Singular

/-- The generator-only part of the sphere top `F_2`-homology datum.

This deliberately omits the degree-action field of `SphereModTwoTopData e`.
That action is Prompt 05. -/
structure SphereModTwoTopGeneratorData (n : Nat) where
  /-- A chosen top class in `H_n(S^n; F_2)`. -/
  g : homologyZMod2 (TopCat.of (Sphere n)) n
  /-- The chosen class is nonzero. -/
  g_ne : g ≠ 0
  /-- The chosen class spans the whole top `F_2`-homology group. -/
  spans : forall z : homologyZMod2 (TopCat.of (Sphere n)) n,
    exists a : ZMod 2, z = a • g

/-! ## Transport from an explicit top homology iso -/

/-- A temporary explicit iso package for the top `F_2` homology of the sphere. -/
def SphereModTwoTopHomologyIso (n : Nat) : Type :=
  homologyZMod2 (TopCat.of (Sphere n)) n ≅ ModuleCat.of (ZMod 2) (ZMod 2)

/-- The underlying `ZMod 2`-linear equivalence of an explicit top `F_2`
homology iso. -/
def sphereModTwoTopLinearEquiv {n : Nat} (E : SphereModTwoTopHomologyIso n) :
    homologyZMod2 (TopCat.of (Sphere n)) n ≃ₗ[ZMod 2] (ZMod 2) :=
  Iso.toLinearEquiv E

/-- The generator induced by an explicit top `F_2` homology iso. -/
def sphereModTwoTopGeneratorOfIso {n : Nat} (E : SphereModTwoTopHomologyIso n) :
    homologyZMod2 (TopCat.of (Sphere n)) n :=
  (sphereModTwoTopLinearEquiv E).symm (1 : ZMod 2)

/-- The generator induced by an explicit top `F_2` homology iso is nonzero. -/
theorem sphereModTwoTopGeneratorOfIso_ne_zero {n : Nat}
    (E : SphereModTwoTopHomologyIso n) :
    sphereModTwoTopGeneratorOfIso E ≠ 0 := by
  intro h
  have h2 := congrArg (sphereModTwoTopLinearEquiv E) h
  simp only [sphereModTwoTopGeneratorOfIso, LinearEquiv.apply_symm_apply,
    map_zero] at h2
  exact one_ne_zero h2

/-- Every class is a scalar multiple of the generator induced by an explicit top
`F_2` homology iso. -/
theorem sphereModTwoTopGeneratorOfIso_spans {n : Nat}
    (E : SphereModTwoTopHomologyIso n) :
    forall z : homologyZMod2 (TopCat.of (Sphere n)) n,
      exists a : ZMod 2, z = a • sphereModTwoTopGeneratorOfIso E := by
  intro z
  refine ⟨(sphereModTwoTopLinearEquiv E) z, ?_⟩
  show z = (sphereModTwoTopLinearEquiv E) z •
    (sphereModTwoTopLinearEquiv E).symm (1 : ZMod 2)
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- Generator data induced by an explicit top `F_2` homology iso. -/
def sphereModTwoTopGeneratorDataOfIso {n : Nat}
    (E : SphereModTwoTopHomologyIso n) : SphereModTwoTopGeneratorData n where
  g := sphereModTwoTopGeneratorOfIso E
  g_ne := sphereModTwoTopGeneratorOfIso_ne_zero E
  spans := sphereModTwoTopGeneratorOfIso_spans E

/-! ## Main Prompt 04 target -/

/-- Main theorem of Prompt 04: construct the explicit top `F_2` homology iso.

This reuses the already-constructed mod-two top homology iso `sphereModTwoTop_iso`,
obtained from the mod-two Mayer--Vietoris suspension tower (`sphereModTwoSuspension`)
with the base case `H_1(S^1; F_2) ≅ F_2`. -/
def construct_sphereModTwoTopHomologyIso (n : Nat) (hn : 1 <= n) :
    SphereModTwoTopHomologyIso n :=
  sphereModTwoTop_iso n hn

/-- Main theorem of Prompt 04: the top `F_2` homology of `S^n`, for `n >= 1`, has
one nonzero spanning generator. -/
def construct_SphereModTwoTopGeneratorData (n : Nat) (hn : 1 <= n) :
    SphereModTwoTopGeneratorData n :=
  sphereModTwoTopGeneratorDataOfIso (construct_sphereModTwoTopHomologyIso n hn)

end K1Injectivity.Singular
