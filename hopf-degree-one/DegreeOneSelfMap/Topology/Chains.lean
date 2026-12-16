/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Singular chains and affine simplices

Generators of the singular chain groups, faces, and the affine simplices of the barycentric
subdivision.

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

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

/-- The integral singular-chain-complex functor. -/
noncomputable abbrev singularChainℤ :
    TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- The `n`-th integral singular-homology functor. -/
noncomputable abbrev singularHomologyℤ (n : ℕ) :
    TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

/-- Chain-homotopic integral singular-chain maps induce equal maps on
singular homology. -/
theorem singularHomologyMap_eq_of_singularChainHomotopy
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by
  change HomologicalComplex.homologyMap (singularChainℤ.map f) n =
    HomologicalComplex.homologyMap (singularChainℤ.map g) n
  exact H.homologyMap_eq n

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

/-- Functoriality: the integral singular homology functor preserves identities. -/
@[simp]
theorem singularHomologyℤ_map_id (X : TopCat.{0}) (n : ℕ) :
    (singularHomologyℤ n).map (𝟙 X) = 𝟙 _ :=
  (singularHomologyℤ n).map_id X

/-- Functoriality: the integral singular homology functor preserves composition. -/
theorem singularHomologyℤ_map_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (singularHomologyℤ n).map (f ≫ g)
      = (singularHomologyℤ n).map f ≫ (singularHomologyℤ n).map g :=
  (singularHomologyℤ n).map_comp f g

/-- Functoriality: the integral singular chain complex functor preserves
identities. -/
@[simp]
theorem singularChainℤ_map_id (X : TopCat.{0}) :
    singularChainℤ.map (𝟙 X) = 𝟙 _ :=
  singularChainℤ.map_id X

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology Limits DegreeOneSelfMap.Singular.AlexanderWhitney

namespace DegreeOneSelfMap.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! ## 0. Singular simplices and cochains as concrete objects -/

/-- The set of singular `n`-simplices of a space `Z` (an element of the singular
simplicial set in degree `n`). -/
abbrev singularSimplices (Z : TopCat.{0}) (n : ℕ) :=
  (TopCat.toSSet.obj Z).obj (Opposite.op (SimplexCategory.mk n))

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory

namespace DegreeOneSelfMap.Singular.AlexanderWhitney

/-! ## The faces of a singular simplex -/

/-- The **`k`-th boundary face** of a singular `(n+1)`-simplex `σ`, obtained by
restricting `σ` along `SimplexCategory.δ k`. -/
noncomputable def faceSimplex (X : TopCat.{0}) (n : ℕ) (k : Fin (n + 2))
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋n + 1⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋n⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (SimplexCategory.δ k).op σ

end DegreeOneSelfMap.Singular.AlexanderWhitney

end

section

open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open DegreeOneSelfMap.Singular.AlexanderWhitney

namespace DegreeOneSelfMap.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! ## 0. The underlying simplicial module of the singular chain complex -/

/-- The free `R`-module simplicial object whose alternating face map complex is
the singular chain complex `C_•(Z; R)`. Its value in degree `n` is the coproduct
`∐_{σ : n-simplex} R`. -/
noncomputable def singularChainSimplicialModule (R : Type) [CommRing R] (Z : TopCat.{0}) :
    SimplicialObject (ModuleCat.{0} R) :=
  ((Limits.sigmaConst ⋙ SimplicialObject.whiskering (Type 0) (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).obj (TopCat.toSSet.obj Z)

end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open Finset

namespace DegreeOneSelfMap.Singular
namespace AffineBarycentricSubdivision

/-- The ambient topological `n`-simplex. -/
abbrev Delta (n : ℕ) := ↑(stdSimplex ℝ (Fin (n + 1)))

/-- The ordered prefix map associated to a permutation of the vertices. -/
def prefixVertex (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    Fin (k.val + 1) → Fin (n + 1) :=
  fun i ↦ π ⟨i.val, by
    have hi : i.val < k.val + 1 := i.isLt
    have hk : k.val < n + 1 := k.isLt
    omega⟩

/-- The barycenter of the first `k+1` vertices in the order given by `π`. -/
noncomputable def prefixBarycenter (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : Delta n :=
  stdSimplex.map (S := ℝ) (prefixVertex n π k)
    (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ))

/-- The coordinate function of the affine subdivision map. -/
noncomputable def affineSubdivMapFun (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) : Fin (n + 1) → ℝ :=
  fun j ↦ ∑ k : Fin (n + 1), (x k) * (prefixBarycenter n π k j)

/-- Every coordinate of `affineSubdivMapFun` is nonnegative. -/
theorem affineSubdivMapFun_nonneg (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (j : Fin (n + 1)) :
    0 ≤ affineSubdivMapFun n π x j := by
  unfold affineSubdivMapFun
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (stdSimplex.zero_le x k) (stdSimplex.zero_le (prefixBarycenter n π k) j)

/-- The coordinates of `affineSubdivMapFun` sum to one. -/
theorem affineSubdivMapFun_sum_eq_one (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) :
    (∑ j : Fin (n + 1), affineSubdivMapFun n π x j) = 1 := by
  unfold affineSubdivMapFun
  rw [Finset.sum_comm]
  have hk : ∀ k : Fin (n + 1),
      (∑ j : Fin (n + 1), x k * prefixBarycenter n π k j) = x k := by
    intro k
    rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
  rw [Finset.sum_congr rfl (fun k _ ↦ hk k)]
  exact stdSimplex.sum_eq_one x

/-- The affine self-map of the standard simplex associated to `π`. -/
noncomputable def affineSubdivMap (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    Delta n → Delta n :=
  fun x ↦ ⟨affineSubdivMapFun n π x,
    ⟨affineSubdivMapFun_nonneg n π x, affineSubdivMapFun_sum_eq_one n π x⟩⟩

@[simp] theorem affineSubdivMap_apply (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (j : Fin (n + 1)) :
    affineSubdivMap n π x j =
      ∑ k : Fin (n + 1), x k * prefixBarycenter n π k j := rfl

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end

section

open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset

namespace DegreeOneSelfMap.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace AffineBarycentricSubdivision

/-! ## 1. Continuous affine subdivision maps -/

/-- Coordinate continuity for the affine subdivision map. -/
theorem continuous_affineSubdivMapFun_coord (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Continuous fun x : Delta n => affineSubdivMapFun n π x j := by
  unfold affineSubdivMapFun
  apply continuous_finsetSum
  intro k _
  exact (((continuous_apply k).comp continuous_subtypeVal).mul continuous_const)

/-- The affine subdivision map is continuous. -/
theorem continuous_affineSubdivMap (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    Continuous (affineSubdivMap n π) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => continuous_affineSubdivMapFun_coord n π j

/-- The affine subdivision simplex as a bundled continuous self-map of `Δⁿ`. -/
noncomputable def affineSubdivContinuousMap (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) : C(Delta n, Delta n) :=
  ⟨affineSubdivMap n π, continuous_affineSubdivMap n π⟩

@[simp] theorem affineSubdivContinuousMap_apply (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (x : Delta n) :
    affineSubdivContinuousMap n π x = affineSubdivMap n π x := rfl

/-! ## 2. Singular-simplex summands -/

/-- A point of the standard simplex, given by its coordinates, as a family of weights. -/
noncomputable def toWeights (n : ℕ) (x : Delta n) : Convexity.StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (x : Fin (n + 1) → ℝ)
  nonneg i := stdSimplex.zero_le x i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact stdSimplex.sum_eq_one x

/-- The two descriptions of the standard simplex in Mathlib, by coordinates and by weights, are
homeomorphic. Singular simplices are defined with weights, the affine formulas with coordinates. -/
noncomputable def bridge (n : ℕ) : Delta n ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) where
  toFun := toWeights n
  invFun w := ⟨fun i ↦ w.weights i, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Convexity.StdSimplex.ext (Finsupp.ext fun _ ↦ rfl)
  continuous_toFun := by
    refine (Convexity.StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ)
      (Fin (n + 1))).continuous_iff.mpr ?_
    exact continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i) _

/-- The two descriptions agree on the affine map given by a map of vertices. -/
theorem bridge_map {n m : ℕ} (g : Fin (n + 1) → Fin (m + 1)) (x : Delta n) :
    bridge m (stdSimplex.map (S := ℝ) g x) = Convexity.StdSimplex.map g (bridge n x) := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro j
  rfl

/-- Convert a singular simplex, represented as a simplex of `TopCat.toSSet.obj X`,
to the corresponding bundled continuous map out of the topological standard
simplex. -/
noncomputable def singularSimplexAsContinuousMap (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X n) : C(Delta n, X) :=
  (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory)) σ).comp
    ⟨bridge n, (bridge n).continuous⟩

/-- Convert a bundled continuous map out of the standard simplex into the
corresponding simplex of the singular simplicial set. -/
noncomputable def continuousMapAsSingularSimplex (X : TopCat.{0}) (n : ℕ)
    (σ : C(Delta n, X)) : singularSimplices X n :=
  (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory))).symm
    (σ.comp ⟨(bridge n).symm, (bridge n).symm.continuous⟩)

/-- The continuous map of the singular simplex of a continuous map is that map. -/
@[simp] theorem asContinuousMap_asSimplex (X : TopCat.{0}) (n : ℕ) (f : C(Delta n, X)) :
    singularSimplexAsContinuousMap X n (continuousMapAsSingularSimplex X n f) = f := by
  apply ContinuousMap.ext
  intro x
  have h := (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory))).apply_symm_apply
    (f.comp ⟨(bridge n).symm, (bridge n).symm.continuous⟩)
  exact (congrArg (fun q : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) ↦ q (bridge n x)) h).trans
    (congrArg f ((bridge n).symm_apply_apply x))

/-- Two singular simplices coincide as soon as their associated continuous maps do. -/
theorem singularSimplices_ext {X : TopCat.{0}} {n : ℕ} {a b : singularSimplices X n}
    (h : singularSimplexAsContinuousMap X n a = singularSimplexAsContinuousMap X n b) : a = b := by
  apply (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory))).injective
  apply ContinuousMap.ext
  intro w
  have e : ∀ c : singularSimplices X n,
      singularSimplexAsContinuousMap X n c ((bridge n).symm w)
        = X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory)) c w := fun c ↦
    congrArg (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory)) c)
      ((bridge n).apply_symm_apply w)
  exact (e a).symm.trans
    ((congrArg (fun f : C(Delta n, X) ↦ f ((bridge n).symm w)) h).trans (e b))

/-- The `π`-summand of barycentric subdivision of a singular simplex: precompose
`σ : Δⁿ → X` with the affine subdivision simplex `a_π : Δⁿ → Δⁿ`. -/
noncomputable def barycentricSubdivSimplex (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    singularSimplices X n :=
  continuousMapAsSingularSimplex X n
    ((singularSimplexAsContinuousMap X n σ).comp (affineSubdivContinuousMap n π))

/-! ## 3. Degree-wise chain groups and generators -/

/-- The singular chain group `C_n(X; R)` with coefficients in `R`, specialized to
coefficients `R` as a module over itself. -/
noncomputable abbrev singularChainGroup (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X).X n

/-- The basis chain associated to a singular simplex. -/
noncomputable def chainGenerator (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X n) : singularChainGroup R X n :=
  ((Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ).hom (1 : R))

/-- The sign of a finite permutation, interpreted in a coefficient ring.  For
`R = ℤ` this is `±1`; for `R = ZMod 2` both signs become `1`. -/
noncomputable def permSignCoeff (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) : R :=
  ((Equiv.Perm.sign π : ℤ) : R)

/-- The barycentric subdivision of a basis singular simplex as a chain in the
same degree. -/
noncomputable def barycentricSubdivisionGenerator (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) : singularChainGroup R X n :=
  ∑ π : Equiv.Perm (Fin (n + 1)),
    permSignCoeff R π • chainGenerator R X n (barycentricSubdivSimplex X n π σ)

/-- The `R`-linear map `R → C_n(X; R)` sending `1` to the barycentric subdivision
of a fixed basis simplex. -/
noncomputable def barycentricSubdivisionGeneratorHom (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    ModuleCat.of R R ⟶ singularChainGroup R X n :=
  ModuleCat.ofHom
    { toFun := fun r => r • barycentricSubdivisionGenerator R X n σ
      map_add' := by
        intro r s
        simp [add_smul]
      map_smul' := by
        intro a r
        simp [mul_smul] }

/-- The degree-`n` barycentric subdivision operator on singular chains.  It is
obtained from the coproduct universal property by prescribing its value on each
basis simplex. -/
noncomputable def barycentricSubdivisionLinearMap (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup R X n ⟶ singularChainGroup R X n :=
  Sigma.desc fun σ : singularSimplices X n =>
    barycentricSubdivisionGeneratorHom R X n σ

/-- The degree-wise subdivision operator has the prescribed value on basis
simplices. -/
theorem barycentricSubdivisionLinearMap_generator (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ)
      = barycentricSubdivisionGenerator R X n σ := by
  have h : Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ
        ≫ barycentricSubdivisionLinearMap R X n
      = barycentricSubdivisionGeneratorHom R X n σ := Sigma.ι_comp_desc _ _
  have h2 := congrArg
    (fun f : ModuleCat.of R R ⟶ singularChainGroup R X n => f.hom (1 : R)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  refine h2.trans ?_
  rw [barycentricSubdivisionGeneratorHom]
  show (1 : R) • barycentricSubdivisionGenerator R X n σ = _
  rw [one_smul]

/-! ## 4. Explicit formulas useful for later boundary computations -/

/-- Expanding the value of the degree-wise operator on a basis simplex. -/
theorem barycentricSubdivisionLinearMap_generator_sum (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ)
      = ∑ π : Equiv.Perm (Fin (n + 1)),
          permSignCoeff R π • chainGenerator R X n (barycentricSubdivSimplex X n π σ) := by
  rw [barycentricSubdivisionLinearMap_generator]
  rfl

/-! ## 5. The singular boundary on generators -/

/-- The singular boundary map `∂ : C_{n+1}(X; R) → C_n(X; R)`, i.e. the
differential of the singular chain complex with coefficients in `R`. -/
noncomputable def singularBoundary (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup R X (n + 1) ⟶ singularChainGroup R X n :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X).d (n + 1) n

/-- **Coproduct-injection boundary formula.** Pre-composing the coproduct
injection of a basis simplex `σ` with the singular differential yields the
alternating sum of the coproduct injections of the boundary faces of `σ`:
`Sigma.ι σ ≫ ∂ = ∑ i (-1)^i • Sigma.ι (faceSimplex … i σ)`. -/
theorem singularBoundary_sigma_ι_formula (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    Sigma.ι (fun (_ : singularSimplices X (n + 1)) => ModuleCat.of R R) σ
        ≫ singularBoundary R X n
      = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R)
            (AlexanderWhitney.faceSimplex X n i σ) := by
  rw [singularBoundary,
    show (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X).d (n + 1) n
        = (AlternatingFaceMapComplex.obj (singularChainSimplicialModule R X)).d (n + 1) n from rfl,
    AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.comp_zsmul]
  congr 1
  have key : Sigma.ι (fun (_ : singularSimplices X (n + 1)) => ModuleCat.of R R) σ
      ≫ (singularChainSimplicialModule R X).δ i
      = Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R)
        (AlexanderWhitney.faceSimplex X n i σ) := by
    first
      | (simp [singularChainSimplicialModule, SimplicialObject.whiskering, Limits.sigmaConst,
          AlexanderWhitney.faceSimplex, SimplicialObject.δ]; done)
      | exact (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
  exact key

/-- **Singular boundary on a generator.** The differential `∂` of the singular
chain complex acts on a basis chain `[σ]` by the classical alternating sum over
boundary faces:
```text
∂[σ] = ∑_i (-1)^i [σ ∘ δ_i].
```
This is the concrete face/sign formula for the singular chain complex of Mathlib; it is `AlternatingFaceMapComplex.obj_d_eq` specialised to the singular
simplicial module, with the integer signs `(-1)^i` interpreted in `R`. -/
theorem singularBoundary_chainGenerator_formula (R : Type) [CommRing R] (X : TopCat.{0})
    (n : ℕ) (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)
      = ∑ i : Fin (n + 2),
          ((-1 : R) ^ i.val) • chainGenerator R X n (AlexanderWhitney.faceSimplex X n i σ) := by
  unfold chainGenerator
  have h := singularBoundary_sigma_ι_formula R X n σ
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : R)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at h2
  refine h2.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (i : ℕ))]
  congr 1
  push_cast
  ring

end AffineBarycentricSubdivision
end DegreeOneSelfMap.Singular

end
