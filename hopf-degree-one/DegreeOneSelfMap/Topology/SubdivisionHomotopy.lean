/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Topology.Cone

/-!
# Subdivision is homotopic to the identity

The chain homotopy between barycentric subdivision, its iterates, and the identity.

Adapted from `akopjan/HamSandwich` (Apache License 2.0, written for Lean 4.28), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. Changed first for Lean and Mathlib 4.32 and then for 4.37;
shortened to what is used here, renamed and merged.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 1. Pushforward of singular chains along a continuous map -/

/-- **Pushforward of singular chains.** The degree-`n` component of the chain map
induced by a continuous map `f : X ⟶ Y` via the singular chain complex functor. -/
noncomputable def singularChainMap (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    singularChainGroup R X n ⟶ singularChainGroup R Y n :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).f n

/-- The pushforward of a singular simplex `σ` along `f`, at the level of
singular simplices. -/
noncomputable def pushSimplex {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : singularSimplices X n) : singularSimplices Y n :=
  (TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n)) σ

/-- **Pushforward on a generator.** `singularChainMap` sends the basis chain of a
simplex `σ` to the basis chain of its pushforward `pushSimplex f n σ`. -/
theorem singularChainMap_generator (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f n).hom (chainGenerator R X n σ)
      = chainGenerator R Y n (pushSimplex f n σ) := by
  unfold singularChainMap chainGenerator pushSimplex
  change
    ((SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of R R)).f n).hom
        ((Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ).hom 1)
      = (Sigma.ι (fun (_ : singularSimplices Y n) => ModuleCat.of R R)
          ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n)) σ)).hom 1
  have key := SSet.ι_chainComplexMap_f
    (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
    (f := TopCat.toSSet.map f) (R := ModuleCat.of R R) σ
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (1 : R)

/-- **Naturality of the boundary.** The pushforward is a chain map, so it commutes
with the singular boundary:
`∂ ∘ f_# = f_# ∘ ∂`. -/
theorem singularChainMap_boundary (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    singularChainMap R f (n + 1) ≫ singularBoundary R Y n
      = singularBoundary R X n ≫ singularChainMap R f n := by
  have h := ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).map f)).comm (n + 1) n
  simp [singularChainMap, singularBoundary, h]

/-! ## 2. The barycenter and the identity singular simplex of `Δⁿ` -/

/-- The barycenter of the standard `n`-simplex `Δⁿ`. -/
noncomputable def deltaBarycenter (n : ℕ) : Delta n :=
  stdSimplex.barycenter (X := Fin (n + 1)) (𝕜 := ℝ)

/-- The identity singular `n`-simplex `ι_n` of `Δⁿ`, i.e. the singular simplex
corresponding to the identity continuous map of `Δⁿ`. -/
noncomputable def stdSimplexIdSingularSimplex (n : ℕ) :
    singularSimplices (TopCat.of (Delta n)) n :=
  continuousMapAsSingularSimplex (TopCat.of (Delta n)) n (ContinuousMap.id (Delta n))

/-! ## 3. The homotopy operator built from a universal chain -/

/-- The `R`-linear map `R → C_{n+1}(X; R)` sending `1` to the pushforward of a
universal degree-`(n+1)` chain `T` along the singular simplex `σ`. -/
noncomputable def pushUniversalHom (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (T : singularChainGroup R (TopCat.of (Delta n)) (n + 1))
    (σ : singularSimplices X n) :
    ModuleCat.of R R ⟶ singularChainGroup R X (n + 1) :=
  ModuleCat.ofHom
    { toFun := fun r =>
        r • (singularChainMap R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom T
      map_add' := by
        intro r s
        exact add_smul r s _
      map_smul' := by
        intro a r
        exact mul_smul a r _ }

/-- The degree-`n` homotopy operator on singular chains of `X` determined by a
universal chain `T` on `Δⁿ`: it pushes `T` forward along each singular simplex
and extends linearly. -/
noncomputable def homotopyFromUniversal (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (T : singularChainGroup R (TopCat.of (Delta n)) (n + 1)) :
    singularChainGroup R X n ⟶ singularChainGroup R X (n + 1) :=
  Sigma.desc (pushUniversalHom R X n T)

/-- The homotopy operator built from `T` has the prescribed value on a basis
generator: the pushforward of `T` along `σ`. -/
theorem homotopyFromUniversal_generator (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (T : singularChainGroup R (TopCat.of (Delta n)) (n + 1))
    (σ : singularSimplices X n) :
    (homotopyFromUniversal R X n T).hom (chainGenerator R X n σ)
      = (singularChainMap R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom T := by
  have h : Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ
        ≫ homotopyFromUniversal R X n T
      = pushUniversalHom R X n T σ := Sigma.ι_comp_desc _ _
  have h2 := congrArg
    (fun f : ModuleCat.of R R ⟶ singularChainGroup R X (n + 1) => f.hom (1 : R)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  refine h2.trans ?_
  rw [pushUniversalHom]
  show (1 : R) •
    (singularChainMap R
      (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom T = _
  rw [one_smul]

/-! ## 4. The universal homotopy chain `T_n(ι_n)` -/

/-- **The universal homotopy chain** `T_n(ι_n) : C_{n+1}(Δⁿ; R)`, defined
recursively by coning from the barycenter:

```text
T_n = Cone_{b_n}(ι_n - sd(ι_n) - H(∂ι_n)),
```

where the term `H(∂ι_n)` (present only for `n ≥ 1`) applies the homotopy operator
built from the previous universal chain `T_{n-1}` to the boundary of `ι_n`. -/
noncomputable def barycentricHomotopyUniversal (R : Type) [CommRing R] (n : ℕ) :
    singularChainGroup R (TopCat.of (Delta n)) (n + 1) :=
  match n with
  | 0 =>
      (coneLinearMap R 0 0 (deltaBarycenter 0)).hom
        (chainGenerator R (TopCat.of (Delta 0)) 0 (stdSimplexIdSingularSimplex 0)
          - (barycentricSubdivisionLinearMap R (TopCat.of (Delta 0)) 0).hom
              (chainGenerator R (TopCat.of (Delta 0)) 0 (stdSimplexIdSingularSimplex 0)))
  | m + 1 =>
      (coneLinearMap R (m + 1) (m + 1) (deltaBarycenter (m + 1))).hom
        (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1) (stdSimplexIdSingularSimplex (m + 1))
          - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m + 1))) (m + 1)).hom
              (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                (stdSimplexIdSingularSimplex (m + 1)))
          - (homotopyFromUniversal R (TopCat.of (Delta (m + 1))) m
                (barycentricHomotopyUniversal R m)).hom
              ((singularBoundary R (TopCat.of (Delta (m + 1))) m).hom
                (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                  (stdSimplexIdSingularSimplex (m + 1)))))

/-! ## 5. The degree-wise homotopy operator -/

/-- **The barycentric subdivision homotopy operator** `H : C_n(X; R) → C_{n+1}(X; R)`,
obtained by pushing the universal chain `T_n` forward along each singular simplex
and extending linearly. -/
noncomputable def barycentricSubdivisionHomotopyLinearMap (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup R X n ⟶ singularChainGroup R X (n + 1) :=
  homotopyFromUniversal R X n (barycentricHomotopyUniversal R n)

/-- **Generator formula.** On a singular simplex `σ`, the homotopy operator is the
pushforward of the universal chain `T_n` along `σ`. -/
theorem barycentricSubdivisionHomotopyLinearMap_apply_generator (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ)
      = (singularChainMap R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom
          (barycentricHomotopyUniversal R n) := by
  rw [barycentricSubdivisionHomotopyLinearMap, homotopyFromUniversal_generator]

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 0. Functoriality of the pushforward on singular chains -/

/-- The pushforward is functorial in the continuous map. -/
theorem singularChainMap_comp (R : Type) [CommRing R] {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    singularChainMap R (f ≫ g) n = singularChainMap R f n ≫ singularChainMap R g n := by
  unfold singularChainMap
  rw [Functor.map_comp, HomologicalComplex.comp_f]

/-- **Post-composition naturality of `toSSetObjEquiv`.** The pushforward of a
singular simplex along `f`, viewed as a continuous map, is the post-composition
with the continuous map underlying `f`. -/
theorem pushSimplex_continuousMap {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : singularSimplices X n) :
    singularSimplexAsContinuousMap Y n (pushSimplex f n σ)
      = (ConcreteCategory.hom f).comp (singularSimplexAsContinuousMap X n σ) := by
  apply ContinuousMap.ext
  intro x
  first
    | rfl
    | (simp only [pushSimplex, singularSimplexAsContinuousMap, TopCat.toSSetObjEquiv,
        TopCat.toSSet, ContinuousMap.comp_apply]; rfl)

/-! ## 1. `∂∂ = 0` -/

/-- The square of the singular boundary vanishes. -/
theorem singularBoundary_boundary_zero (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X (n + 2)) :
    (singularBoundary R X n).hom ((singularBoundary R X (n + 1)).hom c) = 0 := by
  have h := ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj
      (ModuleCat.of R R)).obj X)).d_comp_d (n + 2) (n + 1) n
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h2
  exact h2

/-! ## 2. Subdivision in degree `0` is the identity -/

/-- The standard `0`-simplex `Δ⁰` is a subsingleton. -/
theorem delta0_subsingleton (a b : Delta 0) : a = b := by
  apply Subtype.ext; funext i
  have ha := a.2.2; have hb := b.2.2
  have hi : i = 0 := by omega
  subst hi; rw [Fin.sum_univ_one] at ha hb; rw [ha, hb]

/-- Barycentric subdivision in degree `0` is the identity on a basis generator. -/
theorem barycentricSubdivisionGenerator_zero (R : Type) [CommRing R] (X : TopCat.{0})
    (σ : singularSimplices X 0) :
    barycentricSubdivisionGenerator R X 0 σ = chainGenerator R X 0 σ := by
  rw [barycentricSubdivisionGenerator]
  have hsimp : ∀ π : Equiv.Perm (Fin 1), barycentricSubdivSimplex X 0 π σ = σ := by
    intro π
    apply singularSimplices_ext
    rw [barycentricSubdivSimplex_continuousMap]
    ext x
    show singularSimplexAsContinuousMap X 0 σ (affineSubdivContinuousMap 0 π x)
       = singularSimplexAsContinuousMap X 0 σ x
    rw [delta0_subsingleton (affineSubdivContinuousMap 0 π x) x]
  have huniq : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} :=
    (Finset.eq_univ_iff_forall.mpr fun π ↦
      Finset.mem_singleton.mpr (Subsingleton.elim π 1)).symm
  rw [huniq, Finset.sum_singleton, hsimp, permSignCoeff, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_smul]

/-- The universal homotopy chain in degree `0` is zero. -/
theorem barycentricHomotopyUniversal_zero (R : Type) [CommRing R] :
    barycentricHomotopyUniversal R 0 = 0 := by
  rw [barycentricHomotopyUniversal, barycentricSubdivisionLinearMap_generator,
      barycentricSubdivisionGenerator_zero, sub_self, map_zero]

/-! ## 3. Naturality of subdivision and homotopy under pushforward -/

/-- The pushforward of the identity singular simplex along `σ` is `σ` itself. -/
theorem pushSimplex_stdSimplexId (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    pushSimplex (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) n
        (stdSimplexIdSingularSimplex n) = σ := by
  apply singularSimplices_ext
  rw [pushSimplex_continuousMap]
  exact (congrArg (fun g : C(Delta n, Delta n) ↦ (singularSimplexAsContinuousMap X n σ).comp g)
    (asContinuousMap_asSimplex (TopCat.of (Delta n)) n (ContinuousMap.id (Delta n)))).trans
      (ContinuousMap.comp_id _)

/-- The pushforward of a subdivision summand simplex. -/
theorem pushSimplex_barycentricSubdivSimplex {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    pushSimplex f n (barycentricSubdivSimplex X n π σ)
      = barycentricSubdivSimplex Y n π (pushSimplex f n σ) := by
  apply singularSimplices_ext
  rw [pushSimplex_continuousMap, barycentricSubdivSimplex_continuousMap,
    barycentricSubdivSimplex_continuousMap, pushSimplex_continuousMap]
  rfl

/-- **Naturality of subdivision on a generator.** -/
theorem singularChainMap_barycentricSubdivision_generator (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f n).hom (barycentricSubdivisionGenerator R X n σ)
      = barycentricSubdivisionGenerator R Y n (pushSimplex f n σ) := by
  simp only [barycentricSubdivisionGenerator, map_sum, map_smul, singularChainMap_generator,
    pushSimplex_barycentricSubdivSimplex]

/-- **Naturality of subdivision on chains.** -/
theorem singularChainMap_barycentricSubdivision (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (c : singularChainGroup R X n) :
    (singularChainMap R f n).hom ((barycentricSubdivisionLinearMap R X n).hom c)
      = (barycentricSubdivisionLinearMap R Y n).hom ((singularChainMap R f n).hom c) := by
  have key : barycentricSubdivisionLinearMap R X n ≫ singularChainMap R f n
       = singularChainMap R f n ≫ barycentricSubdivisionLinearMap R Y n := by
    apply Sigma.hom_ext; intro σ; ext
    show (singularChainMap R f n).hom ((barycentricSubdivisionLinearMap R X n).hom
        (chainGenerator R X n σ))
       = (barycentricSubdivisionLinearMap R Y n).hom
          ((singularChainMap R f n).hom (chainGenerator R X n σ))
    rw [singularChainMap_generator, barycentricSubdivisionLinearMap_generator,
        barycentricSubdivisionLinearMap_generator,
        singularChainMap_barycentricSubdivision_generator]
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c
  exact h2

/-- **Naturality of the homotopy operator on a generator.** -/
theorem singularChainMap_barycentricHomotopy_generator (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (σ : singularSimplices X n) :
    (singularChainMap R f (n + 1)).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom (chainGenerator R X n σ))
      = (barycentricSubdivisionHomotopyLinearMap R Y n).hom
          (chainGenerator R Y n (pushSimplex f n σ)) := by
  rw [barycentricSubdivisionHomotopyLinearMap_apply_generator,
      barycentricSubdivisionHomotopyLinearMap_apply_generator]
  have h : (TopCat.ofHom (singularSimplexAsContinuousMap Y n (pushSimplex f n σ)) :
      TopCat.of (Delta n) ⟶ Y)
        = TopCat.ofHom (singularSimplexAsContinuousMap X n σ) ≫ f :=
    congrArg TopCat.ofHom (pushSimplex_continuousMap f n σ)
  have h1 := congrArg (fun g : TopCat.of (Delta n) ⟶ Y ↦
    (singularChainMap R g (n + 1)).hom (barycentricHomotopyUniversal R n)) h
  have h2 := congrArg (fun φ : singularChainGroup R (TopCat.of (Delta n)) (n + 1) ⟶
      singularChainGroup R Y (n + 1) ↦ φ.hom (barycentricHomotopyUniversal R n))
    (singularChainMap_comp R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) f (n + 1))
  exact (h1.trans h2).symm

/-- **Naturality of the homotopy operator on chains.** -/
theorem singularChainMap_barycentricHomotopy (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (c : singularChainGroup R X n) :
    (singularChainMap R f (n + 1)).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
      = (barycentricSubdivisionHomotopyLinearMap R Y n).hom ((singularChainMap R f n).hom c) := by
  have key : barycentricSubdivisionHomotopyLinearMap R X n ≫ singularChainMap R f (n+1)
       = singularChainMap R f n ≫ barycentricSubdivisionHomotopyLinearMap R Y n := by
    apply Sigma.hom_ext; intro σ; ext
    show (singularChainMap R f (n+1)).hom ((barycentricSubdivisionHomotopyLinearMap R X n).hom
        (chainGenerator R X n σ))
       = (barycentricSubdivisionHomotopyLinearMap R Y n).hom
          ((singularChainMap R f n).hom (chainGenerator R X n σ))
    rw [singularChainMap_generator, singularChainMap_barycentricHomotopy_generator]
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c
  exact h2

/-! ## 4. The recursion equation for the universal chain -/

/-- The defining recursion of the universal homotopy chain in positive degree. -/
theorem barycentricHomotopyUniversal_succ_eq (R : Type) [CommRing R] (m : ℕ) :
    barycentricHomotopyUniversal R (m+1)
      = (coneLinearMap R (m + 1) (m + 1) (deltaBarycenter (m + 1))).hom
          (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1) (stdSimplexIdSingularSimplex (m + 1))
            - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m + 1))) (m + 1)).hom
                (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                  (stdSimplexIdSingularSimplex (m + 1)))
            - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m + 1))) m).hom
                ((singularBoundary R (TopCat.of (Delta (m + 1))) m).hom
                  (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                    (stdSimplexIdSingularSimplex (m + 1))))) := by
  rw [barycentricHomotopyUniversal]
  rfl

/-! ## 5. The boundary term and the chain-homotopy formula -/

/-- The degree-`n` "`H ∘ ∂`" term of the homotopy formula.  In degree `0` it is `0`
(there is no boundary out of degree `0`); in degree `m+1` it is
`H_m(∂_m c)`, i.e. `barycentricSubdivisionHomotopyLinearMap R X m` applied to
`singularBoundary R X m c`.  This is exactly `H_{n-1}(∂_{n-1} c)` with the
indices used here. -/
noncomputable def homotopyBoundaryTerm (R : Type) [CommRing R] (X : TopCat.{0})
    (n : ℕ) : singularChainGroup R X n → singularChainGroup R X n :=
  match n with
  | 0 => fun _ => 0
  | m + 1 => fun c => (barycentricSubdivisionHomotopyLinearMap R X m).hom
      ((singularBoundary R X m).hom c)

/-- Value of `homotopyBoundaryTerm` in positive degree. -/
theorem homotopyBoundaryTerm_succ (R : Type) [CommRing R] (X : TopCat.{0}) (m : ℕ)
    (c : singularChainGroup R X (m+1)) :
    homotopyBoundaryTerm R X (m+1) c
      = (barycentricSubdivisionHomotopyLinearMap R X m).hom
          ((singularBoundary R X m).hom c) := rfl

/-- Value of `homotopyBoundaryTerm` in degree `0`. -/
theorem homotopyBoundaryTerm_zero (R : Type) [CommRing R] (X : TopCat.{0})
    (c : singularChainGroup R X 0) :
    homotopyBoundaryTerm R X 0 c = 0 := rfl

/-- **Naturality of the boundary, pointwise.** -/
theorem singularChainMap_boundary_apply (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (c : singularChainGroup R X (n+1)) :
    (singularBoundary R Y n).hom ((singularChainMap R f (n+1)).hom c)
      = (singularChainMap R f n).hom ((singularBoundary R X n).hom c) := by
  have h := singularChainMap_boundary R f n
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c
  exact h2

/-- The boundary term applied to a boundary vanishes (via `∂∂ = 0`). -/
theorem homotopyBoundaryTerm_singularBoundary_eq_zero (R : Type) [CommRing R] (X : TopCat.{0})
    (n : ℕ) (c : singularChainGroup R X (n+1)) :
    homotopyBoundaryTerm R X n ((singularBoundary R X n).hom c) = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [homotopyBoundaryTerm_succ, singularBoundary_boundary_zero, map_zero]

/-! ## 6. The chain-homotopy formula `∂H + H∂ = id - sd` -/

/-- **The barycentric subdivision chain-homotopy formula, on all chains.**

For every singular chain `c ∈ C_n(X; R)`,
```text
∂ H(c) + H(∂ c) = c - sd(c),
```
where `H = barycentricSubdivisionHomotopyLinearMap`, `sd =
barycentricSubdivisionLinearMap`, `∂ = singularBoundary`, and the term `H(∂ c)` is
`homotopyBoundaryTerm R X n c` (which is `H_{n-1}(∂_{n-1} c)` in positive degree and
`0` in degree `0`, matching the index convention `∂ : C_{n+1} → C_n =
singularBoundary R X n`). -/
theorem barycentricSubdivisionHomotopy_boundary_formula (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (c : singularChainGroup R X n) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionHomotopyLinearMap R X n).hom c)
      + homotopyBoundaryTerm R X n c
    = c - (barycentricSubdivisionLinearMap R X n).hom c := by
  induction n generalizing X with
  | zero =>
    have gen : ∀ (X : TopCat.{0}) (σ : singularSimplices X 0),
        (singularBoundary R X 0).hom
            ((barycentricSubdivisionHomotopyLinearMap R X 0).hom (chainGenerator R X 0 σ))
          = chainGenerator R X 0 σ
            - (barycentricSubdivisionLinearMap R X 0).hom (chainGenerator R X 0 σ) := by
      intro X σ
      rw [barycentricSubdivisionHomotopyLinearMap_apply_generator,
          barycentricHomotopyUniversal_zero, map_zero, map_zero,
          barycentricSubdivisionLinearMap_generator, barycentricSubdivisionGenerator_zero,
          sub_self]
    rw [homotopyBoundaryTerm_zero, add_zero]
    have key : barycentricSubdivisionHomotopyLinearMap R X 0 ≫ singularBoundary R X 0
        = 𝟙 _ - barycentricSubdivisionLinearMap R X 0 := by
      apply Sigma.hom_ext; intro σ; ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact gen X σ
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using h2
  | succ m IH =>
    have univ : (singularBoundary R (TopCat.of (Delta (m+1))) (m+1)).hom
          (barycentricHomotopyUniversal R (m+1))
        = chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))
          - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m+1))) (m+1)).hom
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))
          - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m+1))) m).hom
              ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
                (chainGenerator R (TopCat.of (Delta (m+1))) (m+1)
                  (stdSimplexIdSingularSimplex (m+1)))) := by
      rw [barycentricHomotopyUniversal_succ_eq]
      set z := chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))
                - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m+1))) (m+1)).hom
                    (chainGenerator R (TopCat.of (Delta (m+1))) (m+1)
                      (stdSimplexIdSingularSimplex (m+1)))
                - (barycentricSubdivisionHomotopyLinearMap R (TopCat.of (Delta (m+1))) m).hom
                    ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
                      (chainGenerator R (TopCat.of (Delta (m+1))) (m+1)
                        (stdSimplexIdSingularSimplex (m+1)))) with hz
      have hboundaryz : (singularBoundary R (TopCat.of (Delta (m+1))) m).hom z = 0 := by
        rw [hz, map_sub, map_sub,
            boundary_barycentricSubdivision_apply R (TopCat.of (Delta (m+1))) m
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))]
        have hIH := IH (TopCat.of (Delta (m+1)))
          ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
            (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))))
        rw [homotopyBoundaryTerm_singularBoundary_eq_zero R (TopCat.of (Delta (m+1))) m
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))),
            add_zero] at hIH
        rw [hIH]; abel
      have hcone := DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom
          (singularBoundary_coneLinearMap R (m+1) m (deltaBarycenter (m+1)))) z
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
        ModuleCat.hom_id, LinearMap.id_apply] at hcone
      rw [hboundaryz, map_zero, add_zero] at hcone
      exact hcone
    have gen : ∀ (X : TopCat.{0}) (σ : singularSimplices X (m+1)),
        (singularBoundary R X (m+1)).hom
            ((barycentricSubdivisionHomotopyLinearMap R X (m+1)).hom (chainGenerator R X (m+1) σ))
          + (barycentricSubdivisionHomotopyLinearMap R X m).hom
              ((singularBoundary R X m).hom (chainGenerator R X (m+1) σ))
        = chainGenerator R X (m+1) σ
          - (barycentricSubdivisionLinearMap R X (m+1)).hom (chainGenerator R X (m+1) σ) := by
      intro X σ
      rw [barycentricSubdivisionHomotopyLinearMap_apply_generator]
      set f := TopCat.ofHom (singularSimplexAsContinuousMap X (m+1) σ)
      have hpush : pushSimplex f (m+1) (stdSimplexIdSingularSimplex (m+1)) = σ :=
        pushSimplex_stdSimplexId X (m+1) σ
      have hι : (singularChainMap R f (m+1)).hom
          (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))
          = chainGenerator R X (m+1) σ := by
        rw [singularChainMap_generator, hpush]
      rw [singularChainMap_boundary_apply R f (m+1) (barycentricHomotopyUniversal R (m+1)), univ,
          map_sub, map_sub, hι,
          singularChainMap_barycentricSubdivision R f (m+1)
            (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))),
          hι,
          singularChainMap_barycentricHomotopy R f m
            ((singularBoundary R (TopCat.of (Delta (m+1))) m).hom
              (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1)))),
          ← singularChainMap_boundary_apply R f m
            (chainGenerator R (TopCat.of (Delta (m+1))) (m+1) (stdSimplexIdSingularSimplex (m+1))),
          hι]
      abel
    rw [homotopyBoundaryTerm_succ]
    have key : barycentricSubdivisionHomotopyLinearMap R X (m+1) ≫ singularBoundary R X (m+1)
        + singularBoundary R X m ≫ barycentricSubdivisionHomotopyLinearMap R X m
        = 𝟙 _ - barycentricSubdivisionLinearMap R X (m+1) := by
      apply Sigma.hom_ext; intro σ; ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact gen X σ
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) c
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id, LinearMap.id_apply] using h2

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-- The components of the chain homotopy between barycentric subdivision and the
identity: in the slot `(p, q)` it is `-H_p` when `q = p + 1` and `0` otherwise. -/
noncomputable def barycentricSubdivisionChainHomotopyHom
    (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ) :
    (singularChainComplex R X).X p ⟶ (singularChainComplex R X).X q :=
  if h : p + 1 = q then
    -((barycentricSubdivisionHomotopyLinearMap R X p) ≫ eqToHom (by rw [h]))
  else 0

/-- Outside the relevant slot, the homotopy component vanishes. -/
theorem barycentricSubdivisionChainHomotopyHom_zero
    (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ) (h : p + 1 ≠ q) :
    barycentricSubdivisionChainHomotopyHom R X p q = 0 := by
  rw [barycentricSubdivisionChainHomotopyHom, dite_eq_right h]

/-- In the relevant slot, the homotopy component is `-H_p`. -/
theorem barycentricSubdivisionChainHomotopyHom_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (p : ℕ) :
    barycentricSubdivisionChainHomotopyHom R X p (p + 1)
      = -(barycentricSubdivisionHomotopyLinearMap R X p) := by
  rw [barycentricSubdivisionChainHomotopyHom, dite_eq_left (show p + 1 = p + 1 from rfl)]
  first
    | rw [eqToHom_refl, Category.comp_id]
    | exact congrArg Neg.neg (Category.comp_id _)

/-- **The chain-homotopy identity in Mathlib's sign convention.** For every degree
`n`, the degree-`n` component of the subdivision chain map equals
`dNext + prevD` of the homotopy operator plus the identity component.  This is the
`comm` field of the `Homotopy` structure, isolated as a theorem. -/
theorem barycentricSubdivisionChainHomotopy_comm
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    (barycentricSubdivisionChainMap R X).f n
      = dNext n (barycentricSubdivisionChainHomotopyHom R X)
        + prevD n (barycentricSubdivisionChainHomotopyHom R X)
        + HomologicalComplex.Hom.f (𝟙 (singularChainComplex R X)) n := by
  rw [Homotopy.prevD_chainComplex, barycentricSubdivisionChainHomotopyHom_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  have h := barycentricSubdivisionHomotopy_boundary_formula R X n c
  cases n with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex]
    rw [homotopyBoundaryTerm_zero, add_zero] at h
    show (barycentricSubdivisionLinearMap R X 0).hom c
      = (0 : singularChainGroup R X 0)
        + (singularBoundary R X 0).hom
            (-((barycentricSubdivisionHomotopyLinearMap R X 0).hom c)) + c
    rw [map_neg, h]
    abel
  | succ m =>
    rw [Homotopy.dNext_succ_chainComplex, barycentricSubdivisionChainHomotopyHom_succ]
    rw [homotopyBoundaryTerm_succ] at h
    show (barycentricSubdivisionLinearMap R X (m + 1)).hom c
      = -((barycentricSubdivisionHomotopyLinearMap R X m).hom ((singularBoundary R X m).hom c))
        + (singularBoundary R X (m + 1)).hom
            (-((barycentricSubdivisionHomotopyLinearMap R X (m + 1)).hom c)) + c
    rw [map_neg]
    have key : ∀ a b s x : singularChainGroup R X (m + 1), a + b = x - s → s = -b + -a + x := by
      intro a b s x hab
      have hx : x = a + b + s := by
        rw [hab]
        abel
      rw [hx]
      abel
    exact key _ _ _ _ h

/-- **Barycentric subdivision is chain-homotopic to the identity.**

A `Homotopy` between the barycentric subdivision chain map and the identity chain
map of the singular chain complex, built from the homotopy operator `-H`. -/
noncomputable def barycentricSubdivision_chainHomotopic_id
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    Homotopy (barycentricSubdivisionChainMap R X) (𝟙 (singularChainComplex R X)) where
  hom := barycentricSubdivisionChainHomotopyHom R X
  zero i j hij := by
    apply barycentricSubdivisionChainHomotopyHom_zero
    rw [ComplexShape.down_Rel] at hij; omega
  comm := barycentricSubdivisionChainHomotopy_comm R X

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits

namespace DegreeOneSelfMap.Singular

namespace AffineBarycentricSubdivision

/-! ## 1. The iterated subdivision chain map -/

/-- The `N`-fold barycentric subdivision chain map `sd^N`, defined by
`sd^0 = 𝟙` and `sd^(N+1) = sd ≫ sd^N`. -/
noncomputable def barycentricSubdivisionIterChainMap
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) :
    singularChainComplex R X ⟶ singularChainComplex R X :=
  match N with
  | 0 => 𝟙 _
  | N + 1 => barycentricSubdivisionChainMap R X ≫ barycentricSubdivisionIterChainMap R X N

@[simp] theorem barycentricSubdivisionIterChainMap_zero
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    barycentricSubdivisionIterChainMap R X 0 = 𝟙 _ := rfl

theorem barycentricSubdivisionIterChainMap_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) :
    barycentricSubdivisionIterChainMap R X (N+1)
      = barycentricSubdivisionChainMap R X ≫ barycentricSubdivisionIterChainMap R X N := rfl

/-- The degree-`n` component of `sd^N` as an `R`-linear map. -/
noncomputable def barycentricSubdivisionIterLinearMap
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    singularChainGroup R X n →ₗ[R] singularChainGroup R X n :=
  ((barycentricSubdivisionIterChainMap R X N).f n).hom

/-- In iterate `0`, the degree-wise map is the identity. -/
theorem barycentricSubdivisionIterLinearMap_zero
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X 0 n c = c := rfl

/-- The degree-wise successor formula `(sd^(N+1))_n c = (sd^N)_n (sd_n c)`. -/
theorem barycentricSubdivisionIterLinearMap_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X (N+1) n c
      = barycentricSubdivisionIterLinearMap R X N n
          ((barycentricSubdivisionLinearMap R X n).hom c) := rfl

/-- **`sd^N` commutes with the boundary** (degree-wise, pointwise form).  This is
the chain-map condition of `barycentricSubdivisionIterChainMap`. -/
theorem barycentricSubdivisionIterLinearMap_commutes_boundary
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X (n+1)) :
    (singularBoundary R X n).hom (barycentricSubdivisionIterLinearMap R X N (n+1) c)
      = barycentricSubdivisionIterLinearMap R X N n ((singularBoundary R X n).hom c) := by
  have h := (barycentricSubdivisionIterChainMap R X N).comm (n+1) n
  have h3 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) c
  exact h3

/-! ## 2. The accumulated homotopy operator -/

/-- The explicit accumulated homotopy operator
`H^(N) = Σ_{r=0}^{N-1} (sd^r) ∘ H`, defined by `H^(0) = 0` and
`H^(N+1)_n = H^(N)_n + (sd^N)_{n+1} ∘ H_n`. -/
noncomputable def barycentricSubdivisionIterHomotopyLinearMap
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    singularChainGroup R X n →ₗ[R] singularChainGroup R X (n + 1) :=
  match N with
  | 0 => 0
  | N + 1 => barycentricSubdivisionIterHomotopyLinearMap R X N n
      + (barycentricSubdivisionIterLinearMap R X N (n+1)) ∘ₗ
          (barycentricSubdivisionHomotopyLinearMap R X n).hom

@[simp] theorem barycentricSubdivisionIterHomotopyLinearMap_zero
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyLinearMap R X 0 n c = 0 := rfl

theorem barycentricSubdivisionIterHomotopyLinearMap_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyLinearMap R X (N+1) n c
      = barycentricSubdivisionIterHomotopyLinearMap R X N n c
        + barycentricSubdivisionIterLinearMap R X N (n+1)
            ((barycentricSubdivisionHomotopyLinearMap R X n).hom c) := rfl

/-- The degree-wise "`H ∘ ∂`" term of the iterated homotopy formula.  In degree
`0` it is `0`; in degree `m+1` it is `H^(N)_m (∂_m c)`.  This matches the
index convention `∂ : C_{n+1} → C_n = singularBoundary R X n`, exactly as
`homotopyBoundaryTerm` did for the one-step formula. -/
noncomputable def barycentricSubdivisionIterHomotopyBoundaryTerm
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    singularChainGroup R X n → singularChainGroup R X n :=
  match n with
  | 0 => fun _ => 0
  | m + 1 => fun c => barycentricSubdivisionIterHomotopyLinearMap R X N m
      ((singularBoundary R X m).hom c)

theorem barycentricSubdivisionIterHomotopyBoundaryTerm_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N m : ℕ) (c : singularChainGroup R X (m+1)) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N (m+1) c
      = barycentricSubdivisionIterHomotopyLinearMap R X N m
          ((singularBoundary R X m).hom c) := rfl

/-- **Recursion for the boundary term.**  Increasing the iterate by one adds the
contribution `(sd^N)_n (H(∂ c))` from the one-step boundary term. -/
theorem barycentricSubdivisionIterHomotopyBoundaryTerm_succ_iter
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X (N+1) n c
      = barycentricSubdivisionIterHomotopyBoundaryTerm R X N n c
        + barycentricSubdivisionIterLinearMap R X N n (homotopyBoundaryTerm R X n c) := by
  cases n with
  | zero =>
    show (0 : singularChainGroup R X 0)
      = 0 + barycentricSubdivisionIterLinearMap R X N 0 0
    rw [map_zero, add_zero]
  | succ m =>
    simp only [barycentricSubdivisionIterHomotopyBoundaryTerm_succ,
      barycentricSubdivisionIterHomotopyLinearMap_succ, homotopyBoundaryTerm_succ]

/-! ## 3. The chain homotopy `sd^N ≃ 𝟙` -/

/-- **Every iterate of barycentric subdivision is chain-homotopic to the
identity.** -/
noncomputable def barycentricSubdivisionIter_chainHomotopic_id
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) :
    Homotopy (barycentricSubdivisionIterChainMap R X N)
      (𝟙 (singularChainComplex R X)) := by
  induction N with
  | zero => exact Homotopy.refl _
  | succ N ih =>
    exact (Homotopy.comp (barycentricSubdivision_chainHomotopic_id R X) ih).trans
      (Homotopy.ofEq (Category.id_comp _))

/-- **`sd^N` induces the identity on homology.** -/
theorem barycentricSubdivisionIter_induces_identity_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    HomologicalComplex.homologyMap (barycentricSubdivisionIterChainMap R X N) n
      = 𝟙 ((singularChainComplex R X).homology n) := by
  rw [(barycentricSubdivisionIter_chainHomotopic_id R X N).homologyMap_eq n,
    HomologicalComplex.homologyMap_id]

/-! ## 4. The explicit accumulated boundary formula -/

/-
**The iterated barycentric subdivision boundary formula.**

For every singular chain `c ∈ C_n(X; R)` and every `N`,
```text
c - sd^N(c) = ∂ (H^(N) c) + H^(N)(∂ c),
```
where `sd^N = barycentricSubdivisionIterLinearMap`, `H^(N) =
barycentricSubdivisionIterHomotopyLinearMap` is the explicit accumulated
homotopy, `∂ = singularBoundary`, and the term `H^(N)(∂ c)` is packaged degree-wise
as `barycentricSubdivisionIterHomotopyBoundaryTerm` (which is `H^(N)_{n-1}(∂_{n-1} c)`
in positive degree and `0` in degree `0`, matching the index convention
`∂ : C_{n+1} → C_n = singularBoundary R X n`).
-/
theorem barycentricSubdivisionIter_boundary_formula
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ)
    (c : singularChainGroup R X n) :
    c - barycentricSubdivisionIterLinearMap R X N n c
      = (singularBoundary R X n).hom
          (barycentricSubdivisionIterHomotopyLinearMap R X N n c)
        + barycentricSubdivisionIterHomotopyBoundaryTerm R X N n c := by
  induction N generalizing n c with
  | zero =>
    rw [barycentricSubdivisionIterLinearMap_zero, sub_self,
      barycentricSubdivisionIterHomotopyLinearMap_zero, map_zero, zero_add]
    cases n with
    | zero => rfl
    | succ m => rfl
  | succ N ih =>
    have hlin : c - barycentricSubdivisionIterLinearMap R X (N + 1) n c
        = (c - barycentricSubdivisionIterLinearMap R X N n c)
          + barycentricSubdivisionIterLinearMap R X N n
              (c - (barycentricSubdivisionLinearMap R X n).hom c) := by
      rw [barycentricSubdivisionIterLinearMap_succ, map_sub]
      abel
    rw [hlin, ih, barycentricSubdivisionIterHomotopyBoundaryTerm_succ_iter,
      ← barycentricSubdivisionHomotopy_boundary_formula R X n c, map_add,
      barycentricSubdivisionIterHomotopyLinearMap_succ, map_add,
      barycentricSubdivisionIterLinearMap_commutes_boundary]
    abel

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end
