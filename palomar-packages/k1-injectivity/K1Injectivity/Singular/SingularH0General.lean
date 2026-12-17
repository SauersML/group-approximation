/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.Degree0
public import K1Injectivity.Singular.SmallChainsMore

/-! # Zeroth singular homology of path-connected spaces, general coefficients

The same argument as in `K1Injectivity.Singular.Degree0`, over a commutative ring instead of `ℤ`. -/

@[expose] public section

set_option autoImplicit false

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology Limits

noncomputable section
namespace K1Injectivity.Singular

open AffineBarycentricSubdivision
namespace H0Gen

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- The augmentation `ε : C₀(X; R) → R` summing the coefficients. -/
noncomputable def aug (R : Type) [CommRing R] (X : TopCat.{0}) :
    singularChainGroup R X 0 ⟶ ModuleCat.of R R :=
  Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of R R))

@[simp] theorem aug_generator (σ : singularSimplices X 0) :
    (aug R X).hom (chainGenerator R X 0 σ) = 1 := by
  have h :
      (Limits.Sigma.ι (fun _ : singularSimplices X 0 => ModuleCat.of R R) σ ≫
        Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of R R)) :
          ModuleCat.of R R ⟶ ModuleCat.of R R) = 𝟙 (ModuleCat.of R R) :=
    Limits.Sigma.ι_comp_desc _ _
  change
    (ModuleCat.Hom.hom
      (Limits.Sigma.ι (fun _ : singularSimplices X 0 => ModuleCat.of R R) σ ≫
        Limits.Sigma.desc (fun _ => 𝟙 (ModuleCat.of R R)))) 1 =
      (ModuleCat.Hom.hom (𝟙 (ModuleCat.of R R))) 1
  exact congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R => g.hom 1) h

theorem aug_boundary (c : singularChainGroup R X 1) :
    (aug R X).hom ((singularBoundary R X 0).hom c) = 0 := by
  have hle : Submodule.span R (Set.range (chainGenerator R X 1))
      ≤ LinearMap.ker (singularBoundary R X 0 ≫ aug R X).hom := by
    rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    refine SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr ?_)
    show (aug R X).hom ((singularBoundary R X 0).hom (chainGenerator R X 1 τ)) = 0
    rw [singularBoundary_one, map_sub, aug_generator, aug_generator]
    exact sub_self (1 : R)
  rw [chainGenerator_span_top] at hle
  exact hle (Submodule.mem_top : c ∈ (⊤ : Submodule R (singularChainGroup R X 1)))

theorem prev_zero : (ComplexShape.down ℕ).prev 0 = 1 :=
  ChainComplex.prev ℕ 0

theorem aug_comp_boundary_eq_zero (Y : TopCat.{0}) :
    (singularChainComplex R Y).d 1 0 ≫ aug R Y = 0 := by
  change singularBoundary R Y 0 ≫ aug R Y = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact aug_boundary c

/-- The augmentation descended to degree-0 homology `H₀(Y; R) → R`. -/
def H0aug (R : Type) [CommRing R] (Y : TopCat.{0}) :
    (singularChainComplex R Y).homology 0 ⟶ ModuleCat.of R R :=
  (singularChainComplex R Y).homologyι 0 ≫
    (singularChainComplex R Y).descOpcycles (aug R Y) 1 prev_zero (aug_comp_boundary_eq_zero Y)

theorem H0aug_natural {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    HomologicalComplex.homologyMap
        (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f) 0
        ≫ H0aug R Z
      = H0aug R Y := by
  have h_comm :
      ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).map f).f 0) ≫ aug R Z = aug R Y := by
    refine Limits.Sigma.hom_ext (f := fun _ : singularSimplices Y 0 ↦ ModuleCat.of R R) _ _
      fun σ ↦ ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (aug R Z).hom ((singularChainMap R f 0).hom
      (chainGenerator R Y 0 σ)) = (aug R Y).hom (chainGenerator R Y 0 σ)
    rw [singularChainMap_generator, aug_generator, aug_generator]
  unfold H0aug
  rw [HomologicalComplex.homologyι_naturality_assoc]
  rw [HomologicalComplex.opcyclesMap_comp_descOpcycles]
  simp only [h_comm]

instance isIso_homologyι_zero (Y : TopCat.{0}) :
    IsIso ((singularChainComplex R Y).homologyι 0) :=
  HomologicalComplex.isIso_homologyι (singularChainComplex R Y) 0 ((ComplexShape.down ℕ).next 0)
    rfl ((singularChainComplex R Y).shape _ _ (by
      rw [ChainComplex.next_nat_zero]
      exact Nat.succ_ne_zero 0))

/-- The augmentation factored through the opcycles, on the class of a chain. -/
theorem descOpcycles_aug_apply (Y : TopCat.{0}) (c : singularChainGroup R Y 0) :
    ((singularChainComplex R Y).descOpcycles (aug R Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y)).hom (((singularChainComplex R Y).pOpcycles 0).hom c)
        = (aug R Y).hom c :=
  congrArg (fun g : singularChainGroup R Y 0 ⟶ ModuleCat.of R R ↦ g.hom c)
    (HomologicalComplex.p_descOpcycles (singularChainComplex R Y) (aug R Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y))

/-- The augmentation factored through the opcycles is surjective for a nonempty space. -/
theorem surjective_descOpcycles_aug (Y : TopCat.{0}) [Nonempty Y] :
    Function.Surjective ((singularChainComplex R Y).descOpcycles (aug R Y) 1 prev_zero
      (aug_comp_boundary_eq_zero Y)).hom := by
  intro r
  let g := chainGenerator R Y 0 (pointSimplex Y (Classical.arbitrary Y))
  refine ⟨((singularChainComplex R Y).pOpcycles 0).hom (r • g), ?_⟩
  refine (descOpcycles_aug_apply Y (r • g)).trans ?_
  rw [map_smul, aug_generator]
  exact mul_one r

/-- The augmentation on `H₀` is surjective for a nonempty space. -/
theorem surjective_H0aug (Y : TopCat.{0}) [Nonempty Y] :
    Function.Surjective (H0aug R Y).hom := by
  intro r
  obtain ⟨z, hz⟩ := surjective_descOpcycles_aug (R := R) Y r
  obtain ⟨x, hx⟩ :=
    ((ConcreteCategory.isIso_iff_bijective ((singularChainComplex R Y).homologyι 0)).mp
      (isIso_homologyι_zero Y)).2 z
  exact ⟨x, (congrArg ((singularChainComplex R Y).descOpcycles (aug R Y) 1 prev_zero
    (aug_comp_boundary_eq_zero Y)).hom hx).trans hz⟩

/-- **The augmentation is an isomorphism on `H₀` of a nonempty path-connected space.** By Mathlib
`H₀` is isomorphic to `R`, and a surjective endomorphism of the module `R` is injective. -/
instance isIso_H0aug (Y : TopCat.{0}) [Nonempty Y] [PathConnectedSpace Y] :
    IsIso (H0aug R Y) := by
  let e : (singularChainComplex R Y).homology 0 ⟶ ModuleCat.of R R :=
    TopCat.singularHomology₀ε Y (ModuleCat.of R R)
  have he : IsIso e :=
    inferInstanceAs (IsIso (TopCat.singularHomology₀ε Y (ModuleCat.of R R)))
  let f : R →ₗ[R] R := (inv e ≫ H0aug R Y).hom
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨x, hx⟩ := surjective_H0aug (R := R) Y r
    obtain ⟨m, hm⟩ := ((ConcreteCategory.isIso_iff_bijective (inv e)).mp inferInstance).2 x
    exact ⟨m, (congrArg (H0aug R Y).hom hm).trans hx⟩
  have hi : Function.Injective f := OrzechProperty.injective_of_surjective_endomorphism f hs
  have : IsIso (inv e ≫ H0aug R Y) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi, hs⟩
  exact IsIso.of_isIso_comp_left (inv e) (H0aug R Y)

/-- The subspace augmentation on `H₀` of a subordinate-chain complex. -/
def subH0aug (R : Type) [CommRing R] (X : TopCat.{0}) (S : Set X) :
    (subChainComplex R X S).homology 0 ⟶ ModuleCat.of R R :=
  (subspaceHomologyIso S 0).hom ≫ H0aug R (TopCat.of S)

instance isIso_subH0aug (X : TopCat.{0}) (S : Set X) [Nonempty S] [PathConnectedSpace S] :
    IsIso (subH0aug R X S) :=
  CategoryTheory.IsIso.comp_isIso' (Iso.isIso_hom (subspaceHomologyIso S 0))
    (isIso_H0aug (TopCat.of S))

theorem subChainCorestrict_inclusion_square (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    subChainCorestrict R X S ≫ subChainInclusion S T h
      = ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map
          (setInclusionTopCat X S T h) ≫ subChainCorestrict R X T := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change (singularChainMap R (sInclusion S) n).hom c =
    ((singularChainMap R (setInclusionTopCat X S T h) n ≫
      singularChainMap R (sInclusion T) n).hom c)
  rw [← singularChainMap_comp]
  exact congrArg (fun φ : TopCat.of S ⟶ X ↦ (singularChainMap R φ n).hom c)
    (rfl : sInclusion S = setInclusionTopCat X S T h ≫ sInclusion T)

theorem subH0aug_natural_inclusion (X : TopCat.{0}) (S T : Set X) (h : S ⊆ T) :
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫ subH0aug R X T
      = subH0aug R X S := by
  have h_chain :
      subChainInclusion S T h ≫ inv (subChainCorestrict R X T) =
        inv (subChainCorestrict R X S) ≫
          ((singularChainComplexFunctor (ModuleCat.{0} R)).obj
            (ModuleCat.of R R)).map (setInclusionTopCat X S T h) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact subChainCorestrict_inclusion_square X S T h
  change
    HomologicalComplex.homologyMap (subChainInclusion S T h) 0 ≫
          HomologicalComplex.homologyMap (inv (subChainCorestrict R X T)) 0 ≫
        H0aug R (TopCat.of T) =
      HomologicalComplex.homologyMap (inv (subChainCorestrict R X S)) 0 ≫
        H0aug R (TopCat.of S)
  have h_aug := H0aug_natural (R := R) (setInclusionTopCat X S T h)
  rw [← CategoryTheory.Category.assoc, ← HomologicalComplex.homologyMap_comp,
    h_chain, HomologicalComplex.homologyMap_comp, CategoryTheory.Category.assoc,
    h_aug]

end H0Gen
end K1Injectivity.Singular
