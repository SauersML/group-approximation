/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyMayerVietoris
public import K1Injectivity.CharClass.ThomEulerNaturality

/-! # The middle term of cohomological Mayer–Vietoris, as a sum of two pieces -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

noncomputable section

variable {X : TopCat.{0}}

/-! ## 1. Signs are invisible over `F₂` -/

/-- In a module over `ZMod 2` every element is its own additive inverse. -/
theorem add_self_eq_zero_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have hs : ((1 : ZMod 2) + 1) = 0 := by decide
  have h : ((1 : ZMod 2) + 1) • x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := add_smul _ _ _
  rw [hs, zero_smul, one_smul] at h
  exact h.symm

theorem neg_eq_self_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x := by
  have h := add_self_eq_zero_two x
  have h2 : -x + (x + x) = -x + 0 := by rw [h]
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

/-- Over `F₂`, `x + y = 0` says `x = y`. -/
theorem eq_of_add_eq_zero_two {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {x y : M}
    (h : x + y = 0) : x = y := by
  have h2 : x + y + y = 0 + y := by rw [h]
  rw [add_assoc, add_self_eq_zero_two, add_zero, zero_add] at h2
  exact h2

/-! ## 2. Contravariant functoriality of the dualization -/

theorem mvDualMap_comp {K L M : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (f : K ⟶ L) (g : L ⟶ M) : dualMap2 g ≫ dualMap2 f = dualMap2 (f ≫ g) := by
  show dualCxFunctor.map g.op ≫ dualCxFunctor.map f.op = dualCxFunctor.map (f ≫ g).op
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp]

theorem mvDualMap_id (K : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) :
    dualMap2 (𝟙 K) = 𝟙 (dualCx2 K) := by
  show dualCxFunctor.map (𝟙 K).op = 𝟙 _
  rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id]

theorem mvDualMap_add {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} (f g : K ⟶ L) :
    dualMap2 (f + g) = dualMap2 f + dualMap2 g := by
  show dualCxFunctor.map (f + g).op = _
  rw [CategoryTheory.op_add, CategoryTheory.Functor.map_add]

theorem mvDualMap_zero {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ} :
    dualMap2 (0 : K ⟶ L) = 0 := by
  have h := mvDualMap_add (0 : K ⟶ L) 0
  rw [add_zero] at h
  have h3 : (0 : dualCx2 L ⟶ dualCx2 K) + dualMap2 (0 : K ⟶ L)
      = dualMap2 (0 : K ⟶ L) + dualMap2 (0 : K ⟶ L) := by rw [zero_add, ← h]
  exact ((add_left_inj (dualMap2 (0 : K ⟶ L))).mp h3).symm

/-! ## 3. The two pieces of the cover, and the four maps -/

/-- The subordinate-chain complex of an open of the cover. -/
abbrev mvCx (U : Opens X) : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  subChainComplex (ZMod 2) X (U : Set X)

/-- The `U`-component of the dual of `C_*(U) ⊞ C_*(V)` (the dual of `biprod.inl`). -/
def mvCxProjU (U V : Opens X) : dualCx2 (mvCx U ⊞ mvCx V) ⟶ dualCx2 (mvCx U) :=
  dualMap2 (biprod.inl (X := mvCx U) (Y := mvCx V))

/-- The `V`-component of the dual of `C_*(U) ⊞ C_*(V)`. -/
def mvCxProjV (U V : Opens X) : dualCx2 (mvCx U ⊞ mvCx V) ⟶ dualCx2 (mvCx V) :=
  dualMap2 (biprod.inr (X := mvCx U) (Y := mvCx V))

/-- The `U`-inclusion into the dual of `C_*(U) ⊞ C_*(V)` (the dual of `biprod.fst`). -/
def mvCxInclU (U V : Opens X) : dualCx2 (mvCx U) ⟶ dualCx2 (mvCx U ⊞ mvCx V) :=
  dualMap2 (biprod.fst (X := mvCx U) (Y := mvCx V))

/-- The `V`-inclusion into the dual of `C_*(U) ⊞ C_*(V)`. -/
def mvCxInclV (U V : Opens X) : dualCx2 (mvCx V) ⟶ dualCx2 (mvCx U ⊞ mvCx V) :=
  dualMap2 (biprod.snd (X := mvCx U) (Y := mvCx V))

theorem mvCxInclU_projU (U V : Opens X) :
    mvCxInclU U V ≫ mvCxProjU U V = 𝟙 (dualCx2 (mvCx U)) := by
  rw [mvCxInclU, mvCxProjU, mvDualMap_comp, biprod.inl_fst, mvDualMap_id]

theorem mvCxInclV_projV (U V : Opens X) :
    mvCxInclV U V ≫ mvCxProjV U V = 𝟙 (dualCx2 (mvCx V)) := by
  rw [mvCxInclV, mvCxProjV, mvDualMap_comp, biprod.inr_snd, mvDualMap_id]

theorem mvCxInclU_projV (U V : Opens X) : mvCxInclU U V ≫ mvCxProjV U V = 0 := by
  rw [mvCxInclU, mvCxProjV, mvDualMap_comp, biprod.inr_fst, mvDualMap_zero]

theorem mvCxInclV_projU (U V : Opens X) : mvCxInclV U V ≫ mvCxProjU U V = 0 := by
  rw [mvCxInclV, mvCxProjU, mvDualMap_comp, biprod.inl_snd, mvDualMap_zero]

/-- **The middle term is the sum of its two pieces**, at the level of cochain
complexes: `biprod.total` carried through the additive dualizing functor. -/
theorem mvCx_total (U V : Opens X) :
    mvCxProjU U V ≫ mvCxInclU U V + mvCxProjV U V ≫ mvCxInclV U V
      = 𝟙 (dualCx2 (mvCx U ⊞ mvCx V)) := by
  rw [mvCxProjU, mvCxInclU, mvCxProjV, mvCxInclV, mvDualMap_comp, mvDualMap_comp,
    ← mvDualMap_add, biprod.total, mvDualMap_id]

/-! ## 4. The same four maps on homology -/

/-- The `U`-component on the homology of the middle term. -/
def mvHProjU (U V : Opens X) (n : ℕ) :
    (dualCx2 (mvCx U ⊞ mvCx V)).homology n ⟶ (dualCx2 (mvCx U)).homology n :=
  HomologicalComplex.homologyMap (mvCxProjU U V) n

/-- The `V`-component on the homology of the middle term. -/
def mvHProjV (U V : Opens X) (n : ℕ) :
    (dualCx2 (mvCx U ⊞ mvCx V)).homology n ⟶ (dualCx2 (mvCx V)).homology n :=
  HomologicalComplex.homologyMap (mvCxProjV U V) n

/-- The `U`-inclusion on the homology of the middle term. -/
def mvHInclU (U V : Opens X) (n : ℕ) :
    (dualCx2 (mvCx U)).homology n ⟶ (dualCx2 (mvCx U ⊞ mvCx V)).homology n :=
  HomologicalComplex.homologyMap (mvCxInclU U V) n

/-- The `V`-inclusion on the homology of the middle term. -/
def mvHInclV (U V : Opens X) (n : ℕ) :
    (dualCx2 (mvCx V)).homology n ⟶ (dualCx2 (mvCx U ⊞ mvCx V)).homology n :=
  HomologicalComplex.homologyMap (mvCxInclV U V) n

theorem mvH_inclU_projU (U V : Opens X) (n : ℕ) (x : (dualCx2 (mvCx U)).homology n) :
    (mvHProjU U V n).hom ((mvHInclU U V n).hom x) = x := by
  refine hom_apply_of_comp_eq_id ?_ x
  rw [mvHInclU, mvHProjU, ← HomologicalComplex.homologyMap_comp, mvCxInclU_projU,
    HomologicalComplex.homologyMap_id]

theorem mvH_inclV_projV (U V : Opens X) (n : ℕ) (x : (dualCx2 (mvCx V)).homology n) :
    (mvHProjV U V n).hom ((mvHInclV U V n).hom x) = x := by
  refine hom_apply_of_comp_eq_id ?_ x
  rw [mvHInclV, mvHProjV, ← HomologicalComplex.homologyMap_comp, mvCxInclV_projV,
    HomologicalComplex.homologyMap_id]

theorem mvH_inclU_projV (U V : Opens X) (n : ℕ) (x : (dualCx2 (mvCx U)).homology n) :
    (mvHProjV U V n).hom ((mvHInclU U V n).hom x) = 0 := by
  have h : mvHInclU U V n ≫ mvHProjV U V n = 0 := by
    rw [mvHInclU, mvHProjV, ← HomologicalComplex.homologyMap_comp, mvCxInclU_projV,
      HomologicalComplex.homologyMap_zero]
  have := hom_apply_of_comp_eq h x
  rw [this]; rfl

theorem mvH_inclV_projU (U V : Opens X) (n : ℕ) (x : (dualCx2 (mvCx V)).homology n) :
    (mvHProjU U V n).hom ((mvHInclV U V n).hom x) = 0 := by
  have h : mvHInclV U V n ≫ mvHProjU U V n = 0 := by
    rw [mvHInclV, mvHProjU, ← HomologicalComplex.homologyMap_comp, mvCxInclV_projU,
      HomologicalComplex.homologyMap_zero]
  have := hom_apply_of_comp_eq h x
  rw [this]; rfl

/-- **Every class in the middle term is the sum of its two components.** -/
theorem mvH_decompose (U V : Opens X) (n : ℕ) (m : (dualCx2 (mvCx U ⊞ mvCx V)).homology n) :
    (mvHInclU U V n).hom ((mvHProjU U V n).hom m)
      + (mvHInclV U V n).hom ((mvHProjV U V n).hom m) = m := by
  have h : mvHProjU U V n ≫ mvHInclU U V n + mvHProjV U V n ≫ mvHInclV U V n
      = 𝟙 ((dualCx2 (mvCx U ⊞ mvCx V)).homology n) := by
    rw [mvHProjU, mvHInclU, mvHProjV, mvHInclV, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add,
      mvCx_total, HomologicalComplex.homologyMap_id]
  have h2 := congrArg (fun f : (dualCx2 (mvCx U ⊞ mvCx V)).homology n
      ⟶ (dualCx2 (mvCx U ⊞ mvCx V)).homology n => f.hom m) h
  simpa using h2

/-- **A class in the middle term vanishes iff both of its components do.**  This is the
only consequence of the biproduct structure that the long exact sequence needs. -/
theorem mvH_eq_zero_iff (U V : Opens X) (n : ℕ)
    (m : (dualCx2 (mvCx U ⊞ mvCx V)).homology n) :
    m = 0 ↔ (mvHProjU U V n).hom m = 0 ∧ (mvHProjV U V n).hom m = 0 := by
  constructor
  · rintro rfl
    exact ⟨map_zero _, map_zero _⟩
  · rintro ⟨hU, hV⟩
    rw [← mvH_decompose U V n m, hU, hV, map_zero, map_zero, add_zero]

end

end K1Injectivity.CharClass
