/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyBasic
public import K1Injectivity.Singular.SingularCohomologyHomotopyInvariance

/-! # Bridging concrete spaces into `TopCat.{0}`, and homotopy invariance -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 1. Concrete spaces and maps as `TopCat` data -/

/-- A continuous map between concrete spaces, as a morphism of `TopCat.{0}`. -/
abbrev cmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom f

/-- The pullback along a continuous map of concrete spaces. -/
def pullMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (a : Hmod2 (TopCat.of Y) n) : Hmod2 (TopCat.of X) n :=
  pull (cmap f) n a

@[simp] theorem pullMap_id {X : Type} [TopologicalSpace X] (n : ℕ)
    (a : Hmod2 (TopCat.of X) n) : pullMap (ContinuousMap.id X) n a = a :=
  pull_id n a

@[simp] theorem pullMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : pullMap f 0 (one (TopCat.of Y)) = one (TopCat.of X) :=
  pull_one (cmap f)

/-! ## 2. Homotopy invariance -/

/-- **Homotopy invariance.**  Homotopic maps have equal pullbacks. -/
theorem pull_eq_of_homotopic {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) (a : Hmod2 Y n) :
    pull f n a = pull g n a := by
  have hm := singularCohomologyZMod2_map_eq_of_homotopic n h
  show ((singularCohomologyZMod2 n).map f.op).hom a = ((singularCohomologyZMod2 n).map g.op).hom a
  rw [hm]

/-- A homotopy equivalence induces a linear isomorphism on `H^n`, given by the
pullback along it. -/
def pullEquivOfHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Hmod2 (TopCat.of Y) n ≃ₗ[ZMod 2] Hmod2 (TopCat.of X) n :=
  LinearEquiv.ofLinear (pullLinear (cmap e.toFun) n) (pullLinear (cmap e.invFun) n)
    (by
      ext b
      show pull (cmap e.toFun) n (pull (cmap e.invFun) n b) = b
      rw [← pull_comp,
        show (cmap e.toFun ≫ cmap e.invFun) = cmap (e.invFun.comp e.toFun) from rfl,
        pull_eq_of_homotopic (f := cmap (e.invFun.comp e.toFun)) (g := 𝟙 (TopCat.of X))
          e.left_inv n b, pull_id])
    (by
      ext a
      show pull (cmap e.invFun) n (pull (cmap e.toFun) n a) = a
      rw [← pull_comp,
        show (cmap e.invFun ≫ cmap e.toFun) = cmap (e.toFun.comp e.invFun) from rfl,
        pull_eq_of_homotopic (f := cmap (e.toFun.comp e.invFun)) (g := 𝟙 (TopCat.of Y))
          e.right_inv n a, pull_id])

@[simp] theorem pullEquivOfHomotopyEquiv_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    (a : Hmod2 (TopCat.of Y) n) :
    pullEquivOfHomotopyEquiv e n a = pullMap e.toFun n a := rfl

/-- A homeomorphism induces a linear isomorphism on `H^n`. -/
def pullEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (n : ℕ) : Hmod2 (TopCat.of Y) n ≃ₗ[ZMod 2] Hmod2 (TopCat.of X) n :=
  pullEquivOfHomotopyEquiv e.toHomotopyEquiv n

/-! ## 3. Subspaces -/

/-- The inclusion of a subspace, as a `TopCat` morphism. -/
def inclSubtype {X : Type} [TopologicalSpace X] (S : Set X) : TopCat.of S ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-! ## 4. Products -/

/-- The first projection of a product, as a `TopCat` morphism. -/
abbrev fstMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of (X × Y) ⟶ TopCat.of X :=
  cmap ContinuousMap.fst

/-- The second projection of a product, as a `TopCat` morphism. -/
abbrev sndMap (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    TopCat.of (X × Y) ⟶ TopCat.of Y :=
  cmap ContinuousMap.snd

/-! ## 5. Contractible factors -/

/-- Projection is a homotopy equivalence off a contractible factor. -/
def prodContractibleEquiv (X C : Type) [TopologicalSpace X] [TopologicalSpace C]
    [ContractibleSpace C] : ContinuousMap.HomotopyEquiv (X × C) X :=
  ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
      (ContractibleSpace.hequiv_unit C).some).trans
    (Homeomorph.prodPUnit X).toHomotopyEquiv

/-- The homotopy equivalence `X × C ≃ X` of `prodContractibleEquiv` **is** the
first projection; so the induced isomorphism on `H^*` is `pr₁^*`. -/
theorem prodContractibleEquiv_toFun (X C : Type) [TopologicalSpace X] [TopologicalSpace C]
    [ContractibleSpace C] :
    (prodContractibleEquiv X C).toFun = (ContinuousMap.fst : C(X × C, X)) := by
  ext x
  rfl

/-- **`H^n(X × C) ≅ H^n(X)` for contractible `C`**, realized by `pr₁^*`. -/
def cohProdContractible (X C : Type) [TopologicalSpace X] [TopologicalSpace C]
    [ContractibleSpace C] (n : ℕ) :
    Hmod2 (TopCat.of X) n ≃ₗ[ZMod 2] Hmod2 (TopCat.of (X × C)) n :=
  pullEquivOfHomotopyEquiv (prodContractibleEquiv X C) n

theorem cohProdContractible_apply (X C : Type) [TopologicalSpace X] [TopologicalSpace C]
    [ContractibleSpace C] (n : ℕ) (a : Hmod2 (TopCat.of X) n) :
    cohProdContractible X C n a = pull (fstMap X C) n a := by
  show pullMap (prodContractibleEquiv X C).toFun n a = _
  rw [prodContractibleEquiv_toFun]
  rfl

end

end K1Injectivity.CharClass
