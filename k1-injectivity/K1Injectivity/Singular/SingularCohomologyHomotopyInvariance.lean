/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Chains
public import K1Injectivity.Singular.SingularCohomology

/-! # Homotopy invariance of singular cohomology — UNCONDITIONAL -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits

namespace K1Injectivity.Singular

universe u v w

/--
**Op of a chain homotopy.** A homotopy between two parallel maps `φ, ψ` of
homological complexes in `V` (shape `c`) dualizes to a homotopy between the
images `(opFunctor V c).map φ.op`, `(opFunctor V c).map ψ.op` of complexes in
`Vᵒᵖ` (shape `c.symm`). The dualized homotopy datum is `i j ↦ (H.hom j i).op`;
the `dNext`/`prevD` terms swap roles under `op`.
-/
noncomputable def homotopyOpFunctorMap {ι : Type w} {V : Type u} [Category.{v} V]
    [Preadditive V] {c : ComplexShape ι} {K L : HomologicalComplex V c} {φ ψ : K ⟶ L}
    (H : Homotopy φ ψ) :
    Homotopy ((opFunctor V c).map φ.op) ((opFunctor V c).map ψ.op) :=
  H.op

/--
**Unconditional dualization step.** If the singular chain maps (with
coefficients in `M : ModuleCat R`) induced by two continuous maps `f, g : X ⟶ Y`
are chain-homotopic, then the induced pullbacks on the `n`-th singular cohomology
`Hⁿ(-; M)` are equal.

This is the genuine cohomology consumer of a chain homotopy: it requires no prism
operator.
-/
theorem singularCohomologyMap_eq_of_chainHomotopy
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map f)
                  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map g)) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op := by
  have cochainH := ((linearYoneda R (ModuleCat R)).obj M).mapHomotopy (homotopyOpFunctorMap H)
  change HomologicalComplex.homologyMap _ n = HomologicalComplex.homologyMap _ n
  exact cochainH.homologyMap_eq n

/-- **Homotopy invariance of cohomology (topological homotopy form), unconditional.**

A topological homotopy between two `TopCat` maps `f, g : X ⟶ Y` induces equal
pullbacks on the `n`-th singular cohomology `Hⁿ(-; M)`. -/
theorem singularCohomologyMap_eq_of_homotopy
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op :=
  singularCohomologyMap_eq_of_chainHomotopy R M n
    ((show TopCat.Homotopy _ _ from H).singularChainComplexFunctorObjMap M)

/-- **Homotopy invariance of cohomology (`Homotopic` form), unconditional.** -/
theorem singularCohomologyMap_eq_of_homotopic
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op := by
  obtain ⟨H⟩ := h
  exact singularCohomologyMap_eq_of_homotopy R M n H

/-! ## `ZMod 2` specializations -/

/-- **`ZMod 2` homotopy invariance (`Homotopic` form), unconditional.** -/
theorem singularCohomologyZMod2_map_eq_of_homotopic (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (singularCohomologyZMod2 n).map f.op = (singularCohomologyZMod2 n).map g.op :=
  singularCohomologyMap_eq_of_homotopic (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n h

end K1Injectivity.Singular
