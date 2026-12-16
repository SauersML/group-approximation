/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Topology.Cone
public import DegreeOneSelfMap.Topology.Homotopy

/-!
# Singular homology in degree zero

The zeroth homology of a path-connected space.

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

open CategoryTheory AlgebraicTopology Limits

noncomputable section
namespace DegreeOneSelfMap.Singular

open AffineBarycentricSubdivision

variable {X : TopCat.{0}}

/-- The `0`-simplex of `X` sitting at the point `x`. -/
noncomputable def pointSimplex (X : TopCat.{0}) (x : X) : singularSimplices X 0 :=
  continuousMapAsSingularSimplex X 0 (ContinuousMap.const (Delta 0) x)

/-- The boundary of a `1`-simplex is the difference of its two faces. -/
theorem singularBoundary_one (R : Type) [CommRing R] (X : TopCat.{0})
    (σ : singularSimplices X 1) :
    (singularBoundary R X 0).hom (chainGenerator R X 1 σ)
      = chainGenerator R X 0 (AlexanderWhitney.faceSimplex X 0 0 σ)
        - chainGenerator R X 0 (AlexanderWhitney.faceSimplex X 0 1 σ) := by
  rw [singularBoundary_chainGenerator_formula, Fin.sum_univ_two]
  show ((-1 : R) ^ 0) • chainGenerator R X 0 (AlexanderWhitney.faceSimplex X 0 0 σ)
    + ((-1 : R) ^ 1) • chainGenerator R X 0 (AlexanderWhitney.faceSimplex X 0 1 σ) = _
  rw [pow_zero, pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]

/-! ## The augmentation -/

/-- The augmentation `ε : C₀(X; ℤ) → ℤ` summing the coefficients (each `0`-simplex
generator maps to `1`). -/
noncomputable def aug (X : TopCat.{0}) : singularChainGroup ℤ X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ))

@[simp] theorem aug_generator (σ : singularSimplices X 0) :
    (aug X).hom (chainGenerator ℤ X 0 σ) = 1 := by
  have h :
      (Limits.Sigma.ι (fun _ : singularSimplices X 0 => ModuleCat.of ℤ ℤ) σ ≫
        Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ)) :
          ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 𝟙 (ModuleCat.of ℤ ℤ) :=
    Limits.Sigma.ι_comp_desc _ _
  change
    (ModuleCat.Hom.hom
      (Limits.Sigma.ι (fun _ : singularSimplices X 0 => ModuleCat.of ℤ ℤ) σ ≫
        Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℤ ℤ)))) 1 =
      (ModuleCat.Hom.hom (𝟙 (ModuleCat.of ℤ ℤ))) 1
  exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) h

theorem aug_boundary (c : singularChainGroup ℤ X 1) :
    (aug X).hom ((singularBoundary ℤ X 0).hom c) = 0 := by
  have hle : Submodule.span ℤ (Set.range (chainGenerator ℤ X 1))
      ≤ LinearMap.ker (singularBoundary ℤ X 0 ≫ aug X).hom := by
    rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    refine SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr ?_)
    show (aug X).hom ((singularBoundary ℤ X 0).hom (chainGenerator ℤ X 1 τ)) = 0
    rw [singularBoundary_one, map_sub, aug_generator, aug_generator]
    exact sub_self (1 : ℤ)
  rw [chainGenerator_span_top] at hle
  exact hle (Submodule.mem_top : c ∈ (⊤ : Submodule ℤ (singularChainGroup ℤ X 1)))

end DegreeOneSelfMap.Singular

end

end

section

open CategoryTheory AlgebraicTopology Limits

noncomputable section
namespace DegreeOneSelfMap.Singular

open AffineBarycentricSubdivision

variable {X : TopCat.{0}}

theorem prev_zero : (ComplexShape.down ℕ).prev 0 = 1 :=
  ChainComplex.prev ℕ 0

/-
The boundary `∂₁` composed with the augmentation is zero (as a morphism).
-/
theorem aug_comp_boundary_eq_zero (Y : TopCat.{0}) :
    (singularChainComplex ℤ Y).d 1 0 ≫ aug Y = 0 := by
  change singularBoundary ℤ Y 0 ≫ aug Y = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact aug_boundary c

/-- The augmentation descended to degree-0 homology `H₀(Y;ℤ) → ℤ`. -/
def H0aug (Y : TopCat.{0}) : (singularChainComplex ℤ Y).homology 0 ⟶ ModuleCat.of ℤ ℤ :=
  (singularChainComplex ℤ Y).homologyι 0 ≫
    (singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)

/-
**Naturality of the augmentation.** For a continuous map `f : Y ⟶ Z`, the
augmentation commutes with the induced map on `H₀`.
-/
theorem H0aug_natural {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    HomologicalComplex.homologyMap (singularChainℤ.map f) 0 ≫ H0aug Z = H0aug Y := by
  have h_comm : (singularChainℤ.map f).f 0 ≫ aug Z = aug Y := by
    refine Limits.Sigma.hom_ext (f := fun _ : singularSimplices Y 0 ↦ ModuleCat.of ℤ ℤ) _ _
      fun σ ↦ ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (aug Z).hom ((singularChainMap ℤ f 0).hom
      (chainGenerator ℤ Y 0 σ)) = (aug Y).hom (chainGenerator ℤ Y 0 σ)
    rw [singularChainMap_generator, aug_generator, aug_generator]
  unfold H0aug
  rw [HomologicalComplex.homologyι_naturality_assoc]
  rw [HomologicalComplex.opcyclesMap_comp_descOpcycles]
  simp only [h_comm]

/-- `homologyι` at degree `0` of a chain complex is an isomorphism (no outgoing
differential at the bottom). -/
instance isIso_homologyι_zero (Y : TopCat.{0}) :
    IsIso ((singularChainComplex ℤ Y).homologyι 0) :=
  HomologicalComplex.isIso_homologyι (singularChainComplex ℤ Y) 0 ((ComplexShape.down ℕ).next 0)
    rfl ((singularChainComplex ℤ Y).shape _ _ (by
      rw [ChainComplex.next_nat_zero]
      exact Nat.succ_ne_zero 0))

/-- The augmentation factored through the opcycles, on the class of a chain. -/
theorem descOpcycles_aug_apply (Y : TopCat.{0}) (c : singularChainGroup ℤ Y 0) :
    ((singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y)).hom (((singularChainComplex ℤ Y).pOpcycles 0).hom c)
        = (aug Y).hom c :=
  congrArg (fun g : singularChainGroup ℤ Y 0 ⟶ ModuleCat.of ℤ ℤ ↦ g.hom c)
    (HomologicalComplex.p_descOpcycles (singularChainComplex ℤ Y) (aug Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y))

/-- The augmentation factored through the opcycles is surjective for a nonempty space. -/
theorem surjective_descOpcycles_aug (Y : TopCat.{0}) [Nonempty Y] :
    Function.Surjective ((singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y)).hom := by
  intro n
  let g := chainGenerator ℤ Y 0 (pointSimplex Y (Classical.arbitrary Y))
  refine ⟨((singularChainComplex ℤ Y).pOpcycles 0).hom (n • g), ?_⟩
  refine (descOpcycles_aug_apply Y (n • g)).trans ?_
  rw [map_zsmul, aug_generator]
  exact (zsmul_one (R := ℤ) n).trans Int.cast_id

/-
The augmentation on `H₀` is surjective for any nonempty space.
-/
theorem surjective_H0aug (Y : TopCat.{0}) [Nonempty Y] :
    Function.Surjective (H0aug Y).hom := by
  intro n
  obtain ⟨z, hz⟩ := surjective_descOpcycles_aug Y n
  obtain ⟨x, hx⟩ :=
    ((ConcreteCategory.isIso_iff_bijective ((singularChainComplex ℤ Y).homologyι 0)).mp
      (isIso_homologyι_zero Y)).2 z
  exact ⟨x, (congrArg ((singularChainComplex ℤ Y).descOpcycles (aug Y) 1 prev_zero
    (aug_comp_boundary_eq_zero Y)).hom hx).trans hz⟩

/-- **The augmentation is an isomorphism on `H₀` of a nonempty path-connected space.** By Mathlib
`H₀` is isomorphic to `ℤ`, and a surjective endomorphism of `ℤ` is injective. -/
instance isIso_H0aug (Y : TopCat.{0}) [Nonempty Y] [PathConnectedSpace Y] :
    IsIso (H0aug Y) := by
  let e : (singularChainComplex ℤ Y).homology 0 ⟶ ModuleCat.of ℤ ℤ :=
    TopCat.singularHomology₀ε Y (ModuleCat.of ℤ ℤ)
  have he : IsIso e :=
    inferInstanceAs (IsIso (TopCat.singularHomology₀ε Y (ModuleCat.of ℤ ℤ)))
  let f : ℤ →ₗ[ℤ] ℤ := (inv e ≫ H0aug Y).hom
  have hs : Function.Surjective f := by
    intro n
    obtain ⟨x, hx⟩ := surjective_H0aug Y n
    obtain ⟨m, hm⟩ := ((ConcreteCategory.isIso_iff_bijective (inv e)).mp inferInstance).2 x
    exact ⟨m, (congrArg (H0aug Y).hom hm).trans hx⟩
  have hi : Function.Injective f := OrzechProperty.injective_of_surjective_endomorphism f hs
  have : IsIso (inv e ≫ H0aug Y) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi, hs⟩
  exact IsIso.of_isIso_comp_left (inv e) (H0aug Y)

/-! ## The subspace augmentation -/

/-- The augmentation on the degree-0 homology of the subordinate-chain complex of
a subspace `S ⊆ X`, transported via the subspace bridge. -/
def subH0aug (X : TopCat.{0}) (S : Set X) :
    (subChainComplex ℤ X S).homology 0 ⟶ ModuleCat.of ℤ ℤ :=
  (subspaceHomologyIsoℤ X S 0).hom ≫ H0aug (TopCat.of S)

/-
`subH0aug` is an isomorphism for a nonempty path-connected subspace.
-/
theorem isIso_subH0aug (X : TopCat.{0}) (S : Set X) [Nonempty S] [PathConnectedSpace S] :
    IsIso (subH0aug X S) :=
  CategoryTheory.IsIso.comp_isIso' (Iso.isIso_hom (subspaceHomologyIsoℤ X S 0))
    (isIso_H0aug (TopCat.of S))

/-- The inclusion `S ⊆ T` of subspaces as a morphism of topological spaces. -/
def setInclusionTopCat (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

/-
**Chain-level naturality square for the corestriction bridge under inclusion.**
The corestriction chain map intertwines the subspace inclusion `S ⊆ T` (at the
space level) with the chain inclusion `subChainInclusion`.
-/
theorem subChainCorestrict_inclusion_square (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    subChainCorestrict ℤ X S ≫ subChainInclusion S T h
      = singularChainℤ.map (setInclusionTopCat X S T h) ≫ subChainCorestrict ℤ X T := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change (singularChainMap ℤ (sInclusion S) n).hom c =
    ((singularChainMap ℤ (setInclusionTopCat X S T h) n ≫
      singularChainMap ℤ (sInclusion T) n).hom c)
  rw [← singularChainMap_comp]
  exact congrArg (fun φ : TopCat.of S ⟶ X ↦ (singularChainMap ℤ φ n).hom c)
    (rfl : sInclusion S = setInclusionTopCat X S T h ≫ sInclusion T)

/-
**Naturality of the subspace augmentation under inclusion `S ⊆ T`.**
-/
theorem subH0aug_natural_inclusion (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫ subH0aug X T
      = subH0aug X S := by
  have h_chain :
      subChainInclusion S T h ≫ inv (subChainCorestrict ℤ X T) =
        inv (subChainCorestrict ℤ X S) ≫ singularChainℤ.map (setInclusionTopCat X S T h) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact subChainCorestrict_inclusion_square X S T h
  change
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫
          HomologicalComplex.homologyMap (inv (subChainCorestrict ℤ X T)) 0 ≫
        H0aug (TopCat.of T) =
      HomologicalComplex.homologyMap (inv (subChainCorestrict ℤ X S)) 0 ≫
        H0aug (TopCat.of S)
  have h_aug := H0aug_natural (setInclusionTopCat X S T h)
  rw [← CategoryTheory.Category.assoc, ← HomologicalComplex.homologyMap_comp,
    h_chain, HomologicalComplex.homologyMap_comp, CategoryTheory.Category.assoc,
    h_aug]

end DegreeOneSelfMap.Singular

end

end
