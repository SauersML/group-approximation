/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisElement
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.SubdivisionHomotopy

/-! # The Mayer–Vietoris restrictions are restrictions: the chain-level half -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-- The singular chain complex functor with `F₂` coefficients.  `singularChainMap R f n`
is its degree-`n` component; the naturality square below is an equality of chain
*complex* maps, so it is this functor that appears rather than `singularChainMap`. -/
abbrev chainCxFun : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The inclusion `↥S ⟶ ↥T` of subspaces of `X`, for `S ⊆ T`. -/
def subInclusion {S T : Set X} (h : S ⊆ T) : TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨fun x => ⟨(x : X), h x.2⟩, continuous_subtypeVal.subtype_mk _⟩

/-- The inclusion of subspaces followed by the inclusion of the bigger subspace into the
ambient space is the inclusion of the smaller one. -/
theorem subInclusion_comp_sInclusion {S T : Set X} (h : S ⊆ T) :
    subInclusion h ≫ sInclusion T = sInclusion S := rfl

/-- **`subChainCorestrict` is natural for inclusions of subspaces.**  This is the whole
mathematical content of "the Mayer–Vietoris restrictions are the honest restrictions":
both composites push a chain of `↥S` into the chains of `X` along the same map. -/
theorem subChainCorestrict_naturality {S T : Set X} (h : S ⊆ T) :
    subChainCorestrict (ZMod 2) X S ≫ subChainInclusion S T h
      = chainCxFun.map (subInclusion h) ≫ subChainCorestrict (ZMod 2) X T := by
  have hc : chainCxFun.map (subInclusion h) ≫ chainCxFun.map (sInclusion T)
      = chainCxFun.map (sInclusion S) := by
    rw [← CategoryTheory.Functor.map_comp, subInclusion_comp_sInclusion]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  have hn : (chainCxFun.map (subInclusion h)).f n ≫ (chainCxFun.map (sInclusion T)).f n
      = (chainCxFun.map (sInclusion S)).f n := by
    rw [← HomologicalComplex.comp_f, hc]
  exact (hom_apply_of_comp_eq hn c).symm

end

end K1Injectivity.CharClass
