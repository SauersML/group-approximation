/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.RelativeCochains
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.H1ClassifierZMod2
public import K1Injectivity.Singular.SubdivisionBoundary

/-! # Dualization of chain complexes over a field, and quasi-isomorphisms -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology
open K1Injectivity.Singular
open K1Injectivity.Singular.AffineBarycentricSubdivision

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 1. The dualizing functor is exact over `ZMod 2` -/

abbrev dualFunctor (R : Type) [CommRing R] :
    (ModuleCat.{0} R)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)

instance dualFunctor_preservesLimits (R : Type) [CommRing R] :
    PreservesLimits (dualFunctor R) :=
  have : PreservesLimits (dualFunctor R ⋙ forget (ModuleCat.{0} R)) :=
    (inferInstance : PreservesLimits (yoneda.obj (ModuleCat.of R R)))
  preservesLimits_of_reflects_of_preserves _ (forget _)

/-- `Hom(-, ZMod 2)` turns monomorphisms into epimorphisms: `ZMod 2` is an injective
module over itself (it is a field). -/
instance dualFunctorZMod2_preservesEpimorphisms :
    (dualFunctor (ZMod 2)).PreservesEpimorphisms where
  preserves {A B} f hf := by
    have := hf
    have : Mono f.unop := inferInstance
    have : Module.Injective (ZMod 2) (ZMod 2) := moduleInjective_ZMod2 (ZMod 2)
    rw [ModuleCat.epi_iff_surjective]
    intro ψ
    obtain ⟨h, hh⟩ := Module.Injective.out (R := ZMod 2) (Q := ZMod 2)
      (f.unop).hom ((ModuleCat.mono_iff_injective f.unop).1 inferInstance) ψ.hom
    refine ⟨ModuleCat.ofHom h, ?_⟩
    show f.unop ≫ ModuleCat.ofHom h = ψ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hh x

instance dualFunctorZMod2_preservesHomology :
    (dualFunctor (ZMod 2)).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-! ## 2. The dual complex -/

/-- The dual cochain complex of a chain complex. -/
abbrev dualCx (R : Type) [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  ((dualFunctor R).mapHomologicalComplex _).obj
    ((HomologicalComplex.opFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)).obj
      (Opposite.op K))

/-- The dual of a chain map. -/
abbrev dualMap (R : Type) [CommRing R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) : dualCx R L ⟶ dualCx R K :=
  ((dualFunctor R).mapHomologicalComplex _).map
    ((HomologicalComplex.opFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)).map f.op)

/-- **The dual of a quasi-isomorphism is a quasi-isomorphism** over `ZMod 2`. -/
instance dualMap_quasiIso {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} (f : K ⟶ L)
    [QuasiIso f] : QuasiIso (dualMap (ZMod 2) f) :=
  inferInstanceAs (QuasiIso (((dualFunctor (ZMod 2)).mapHomologicalComplex _).map
    ((HomologicalComplex.opFunctor (ModuleCat.{0} (ZMod 2))
      (ComplexShape.down ℕ)).map f.op)))

end

end K1Injectivity.CharClass
