/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisElement

/-! # The left end of Mayer–Vietoris: the pair of restrictions is injective in degree zero -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-- **A degreewise monomorphism of cochain complexes is a monomorphism on `H⁰`.**
There are no coboundaries into degree zero, so `H⁰` is the cycles and the map on `H⁰` is
the restriction of the degree-zero component. -/
theorem mono_homologyMap_zero {K L : CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (φ : K ⟶ L) [Mono (φ.f 0)] : Mono (HomologicalComplex.homologyMap φ 0) := by
  have hcyc : Mono (HomologicalComplex.cyclesMap φ 0) := by
    have : Mono (HomologicalComplex.cyclesMap φ 0 ≫ L.iCycles 0) := by
      rw [HomologicalComplex.cyclesMap_i]
      infer_instance
    exact mono_of_mono _ (L.iCycles 0)
  have : Mono (K.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0) := by
    rw [HomologicalComplex.homologyπ_naturality]
    infer_instance
  have hfac : HomologicalComplex.homologyMap φ 0
      = inv (K.homologyπ 0) ≫ (K.homologyπ 0 ≫ HomologicalComplex.homologyMap φ 0) := by
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [hfac]
  infer_instance

/-- **Exactness at the left end of Mayer–Vietoris.**  A degree-zero class of the ambient
space restricting to zero on both pieces of the cover is zero. -/
theorem mvExactZero (U V : Opens X) (hUV : U ⊔ V = ⊤) {x : Hmod2 X 0}
    (hU : (mvResU U V hUV 0).hom x = 0) (hV : (mvResV U V hUV 0).hom x = 0) : x = 0 := by
  have : Mono ((mvCoSC U V hUV).f.f 0) := (mvCoSC_degreewise_shortExact U V hUV 0).mono_f
  have := mono_homologyMap_zero (mvCoSC U V hUV).f
  have h1 : (HomologicalComplex.homologyMap (mvCoSC U V hUV).f 0).hom
      ((mvAmbientIso U V hUV 0).inv.hom x) = 0 :=
    (mvPhi_eq_zero_iff U V hUV 0 x).2 ⟨hU, hV⟩
  have h2 : (mvAmbientIso U V hUV 0).inv.hom x = 0 := by
    have hinj := (ModuleCat.mono_iff_injective
      (HomologicalComplex.homologyMap (mvCoSC U V hUV).f 0)).1 inferInstance
    apply hinj
    rw [h1, map_zero]
  exact eq_zero_of_iso_hom_eq_zero (mvAmbientIso U V hUV 0).symm h2

end

end K1Injectivity.CharClass
