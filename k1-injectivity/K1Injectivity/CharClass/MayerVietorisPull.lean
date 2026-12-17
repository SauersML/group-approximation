/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisRestriction

/-! # The Mayer–Vietoris restrictions are the honest pullbacks -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-- The `U`-inclusion of the dual biproduct, followed by the second map of the dual
Mayer–Vietoris sequence, is the dual of the inclusion of subordinate chains. -/
theorem mvCxInclU_comp_g (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    mvCxInclU U V ≫ (mvCoSC U V hUV).g
      = dualMap2 (subChainInclusion ((U : Set X) ∩ (V : Set X)) (U : Set X)
          Set.inter_subset_left) := by
  have hlift : mvLeftChainMap (ZMod 2) U V hUV ≫ biprod.fst
      = subChainInclusion ((U : Set X) ∩ (V : Set X)) (U : Set X) Set.inter_subset_left := by
    show biprod.lift (mvInclUV_U (ZMod 2) U V) (-(mvInclUV_V (ZMod 2) U V)) ≫ biprod.fst = _
    rw [biprod.lift_fst]
    rfl
  show dualMap2 (biprod.fst (X := mvCx U) (Y := mvCx V))
      ≫ dualMap2 (mvLeftChainMap (ZMod 2) U V hUV) = _
  rw [mvDualMap_comp, hlift]

/-- The dual of the naturality square of `subChainCorestrict`. -/
theorem dualMap2_subChainCorestrict_naturality {S T : Set X} (h : S ⊆ T) :
    dualMap2 (subChainInclusion S T h) ≫ dualMap2 (subChainCorestrict (ZMod 2) X S)
      = dualMap2 (subChainCorestrict (ZMod 2) X T)
          ≫ dualMap2 (chainCxFun.map (subInclusion h)) := by
  rw [mvDualMap_comp, mvDualMap_comp, subChainCorestrict_naturality h]

/-- **The Mayer–Vietoris restriction to the intersection is the honest pullback** along
the inclusion of the intersection into the piece. -/
theorem mvResWU_eq_pull (U V : Opens X) (hUV : U ⊔ V = ⊤) (n : ℕ) :
    mvResWU U V hUV n
      = cohPullback (subInclusion (Set.inter_subset_left (s := (U : Set X))
          (t := (V : Set X)))) n := by
  have key : mvHInclU U V n ≫ mvPsi U V hUV n
      = (subCxDualHomologyIso (U : Set X) n).hom
          ≫ cohPullback (subInclusion (Set.inter_subset_left (s := (U : Set X))
              (t := (V : Set X)))) n := by
    have h2 : mvHInclU U V n ≫ HomologicalComplex.homologyMap (mvCoSC U V hUV).g n
        = HomologicalComplex.homologyMap
            (dualMap2 (subChainInclusion ((U : Set X) ∩ (V : Set X)) (U : Set X)
              Set.inter_subset_left)) n := by
      have hc := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
        (mvCxInclU_comp_g U V hUV)
      simp only [HomologicalComplex.homologyMap_comp] at hc
      exact hc
    show mvHInclU U V n ≫ HomologicalComplex.homologyMap (mvCoSC U V hUV).g n
        ≫ HomologicalComplex.homologyMap
            (dualMap2 (subChainCorestrict (ZMod 2) X ((U : Set X) ∩ (V : Set X)))) n
      = HomologicalComplex.homologyMap
            (dualMap2 (subChainCorestrict (ZMod 2) X (U : Set X))) n
        ≫ HomologicalComplex.homologyMap
            (dualMap2 (chainCxFun.map (subInclusion (Set.inter_subset_left
              (s := (U : Set X)) (t := (V : Set X)))))) n
    rw [← Category.assoc, h2]
    have hnat := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (dualMap2_subChainCorestrict_naturality
        (Set.inter_subset_left (s := (U : Set X)) (t := (V : Set X))))
    simp only [HomologicalComplex.homologyMap_comp] at hnat
    exact hnat
  show (subCxDualHomologyIso (U : Set X) n).inv ≫ mvHInclU U V n ≫ mvPsi U V hUV n = _
  rw [key, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-! ## The `V` twin, where the sign lives -/

/-- **A morphism of chain complexes of `F₂`-modules is its own negative.** -/
theorem neg_eq_self_chainHom {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} (φ : K ⟶ L) :
    -φ = φ := by
  have h : φ + φ = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show (φ.f n).hom x + (φ.f n).hom x = 0
    exact add_self_eq_zero_two _
  have h2 : -φ + (φ + φ) = -φ + 0 := by rw [h]
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

/-- The `V` twin of `mvCxInclU_comp_g`; the minus of `mvLeftChainMap` disappears. -/
theorem mvCxInclV_comp_g (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    mvCxInclV U V ≫ (mvCoSC U V hUV).g
      = dualMap2 (subChainInclusion ((U : Set X) ∩ (V : Set X)) (V : Set X)
          Set.inter_subset_right) := by
  have hlift : mvLeftChainMap (ZMod 2) U V hUV ≫ biprod.snd
      = subChainInclusion ((U : Set X) ∩ (V : Set X)) (V : Set X) Set.inter_subset_right := by
    show biprod.lift (mvInclUV_U (ZMod 2) U V) (-(mvInclUV_V (ZMod 2) U V)) ≫ biprod.snd = _
    rw [biprod.lift_snd, neg_eq_self_chainHom]
    rfl
  show dualMap2 (biprod.snd (X := mvCx U) (Y := mvCx V))
      ≫ dualMap2 (mvLeftChainMap (ZMod 2) U V hUV) = _
  rw [mvDualMap_comp, hlift]

/-- **The Mayer–Vietoris restriction of the second piece to the intersection is the
honest pullback.**  The last of the four restriction identifications. -/
theorem mvResWV_eq_pull (U V : Opens X) (hUV : U ⊔ V = ⊤) (n : ℕ) :
    mvResWV U V hUV n
      = cohPullback (subInclusion (Set.inter_subset_right (s := (U : Set X))
          (t := (V : Set X)))) n := by
  have key : mvHInclV U V n ≫ mvPsi U V hUV n
      = (subCxDualHomologyIso (V : Set X) n).hom
          ≫ cohPullback (subInclusion (Set.inter_subset_right (s := (U : Set X))
              (t := (V : Set X)))) n := by
    have h2 : mvHInclV U V n ≫ HomologicalComplex.homologyMap (mvCoSC U V hUV).g n
        = HomologicalComplex.homologyMap
            (dualMap2 (subChainInclusion ((U : Set X) ∩ (V : Set X)) (V : Set X)
              Set.inter_subset_right)) n := by
      have hc := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
        (mvCxInclV_comp_g U V hUV)
      simp only [HomologicalComplex.homologyMap_comp] at hc
      exact hc
    show mvHInclV U V n ≫ HomologicalComplex.homologyMap (mvCoSC U V hUV).g n
        ≫ HomologicalComplex.homologyMap
            (dualMap2 (subChainCorestrict (ZMod 2) X ((U : Set X) ∩ (V : Set X)))) n
      = HomologicalComplex.homologyMap
            (dualMap2 (subChainCorestrict (ZMod 2) X (V : Set X))) n
        ≫ HomologicalComplex.homologyMap
            (dualMap2 (chainCxFun.map (subInclusion (Set.inter_subset_right
              (s := (U : Set X)) (t := (V : Set X)))))) n
    rw [← Category.assoc, h2]
    have hnat := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (dualMap2_subChainCorestrict_naturality
        (Set.inter_subset_right (s := (U : Set X)) (t := (V : Set X))))
    simp only [HomologicalComplex.homologyMap_comp] at hnat
    exact hnat
  show (subCxDualHomologyIso (V : Set X) n).inv ≫ mvHInclV U V n ≫ mvPsi U V hUV n = _
  rw [key, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end

end K1Injectivity.CharClass
