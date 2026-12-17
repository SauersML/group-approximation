/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Chains

/-! # Singular cohomology functor (dualization of the singular chain complex) -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology

namespace K1Injectivity.Singular

/-- The **singular cochain complex functor** with coefficients in a module
`M : ModuleCat R`, obtained by dualizing the singular chain complex functor.

It sends a space `X` (as an object of `TopCatᵒᵖ`) to the cochain complex
`Hom(C_•(X), M)` and is contravariant in `X`: a continuous map induces a cochain
map in the opposite direction. The codomain `CochainComplex (ModuleCat R) ℕ` is
definitionally `HomologicalComplex (ModuleCat R) (ComplexShape.down ℕ).symm`,
since `(ComplexShape.down ℕ).symm = ComplexShape.up ℕ`. -/
noncomputable def singularCochainComplexFunctor (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) :
    TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).op
    ⋙ HomologicalComplex.opFunctor _ _
    ⋙ ((linearYoneda R (ModuleCat.{0} R)).obj M).mapHomologicalComplex _

/-- The **`n`-th singular cohomology functor** `Hⁿ(-; M) : TopCatᵒᵖ ⥤ ModuleCat R`
with coefficients in a module `M : ModuleCat R`, obtained by taking `n`-th
homology of the singular cochain complex `Hom(C_•(X), M)`.

Contravariance in the space is structural: a continuous map `f` induces the
pullback `f^* : Hⁿ(Y; M) → Hⁿ(X; M)` via the functor's action on `(TopCat.ofHom
f).op`. -/
noncomputable def singularCohomologyFunctor (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} R :=
  singularCochainComplexFunctor R M ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Functoriality: the singular cohomology functor preserves identities. -/
@[simp]
theorem singularCohomologyFunctor_map_id (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) (X : TopCat.{0}ᵒᵖ) :
    (singularCohomologyFunctor R M n).map (𝟙 X) = 𝟙 _ :=
  (singularCohomologyFunctor R M n).map_id X

/-- Functoriality: the singular cochain complex functor preserves identities. -/
@[simp]
theorem singularCochainComplexFunctor_map_id (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    (singularCochainComplexFunctor R M).map (𝟙 X) = 𝟙 _ :=
  (singularCochainComplexFunctor R M).map_id X

/-- The `n`-th singular cohomology functor with `ZMod 2` coefficients,
`Hⁿ(-; ZMod 2) : TopCatᵒᵖ ⥤ ModuleCat (ZMod 2)`. This is the coefficient target
needed for the downstream odd-degree / real projective space work. -/
noncomputable abbrev singularCohomologyZMod2 (n : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} (ZMod 2) :=
  singularCohomologyFunctor (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n

/-- The singular cochain complex functor with `ZMod 2` coefficients. -/
noncomputable abbrev singularCochainComplexZMod2 :
    TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singularCochainComplexFunctor (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))

end K1Injectivity.Singular
