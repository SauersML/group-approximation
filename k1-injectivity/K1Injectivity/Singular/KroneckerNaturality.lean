/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.H1ClassifierZMod2

/-! # Naturality and bijectivity of the Kronecker classifier over `F₂` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology Limits

noncomputable section

namespace K1Injectivity.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {X Y : TopCat.{0}}

/-- **Extension of functionals over the field `F₂`.** Every linear functional on a
submodule `W` of an `F₂`-module `M` extends to a functional on all of `M`. This
is the injectivity of the `F₂`-module `ZMod 2`. -/
theorem zmod2_extend_functional {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (W : Submodule (ZMod 2) M) (f : W →ₗ[ZMod 2] ZMod 2) :
    ∃ g : M →ₗ[ZMod 2] ZMod 2, ∀ w : W, g (w : M) = f w := by
  obtain ⟨g, hg⟩ := (moduleInjective_ZMod2 (ZMod 2)).out W.subtype W.injective_subtype f
  exact ⟨g, fun w => hg w⟩

/-- **A functional vanishing on `ker d` factors through `d`.** If `φ : M → F₂`
vanishes on the kernel of a linear map `d : M → N`, then `φ = η ∘ d` for some
functional `η : N → F₂`. (Over a field: first isomorphism theorem plus the
extension `zmod2_extend_functional`.) -/
theorem zmod2_factor_of_ker_le {M N : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N]
    (d : M →ₗ[ZMod 2] N) (φ : M →ₗ[ZMod 2] ZMod 2)
    (h : LinearMap.ker d ≤ LinearMap.ker φ) :
    ∃ η : N →ₗ[ZMod 2] ZMod 2, η.comp d = φ := by
  -- φ descends to M ⧸ ker d, then transports to range d via the first iso theorem,
  -- then extends to all of N by injectivity of F₂.
  set φbar : (M ⧸ LinearMap.ker d) →ₗ[ZMod 2] ZMod 2 := (LinearMap.ker d).liftQ φ h with hφbar
  set e : (M ⧸ LinearMap.ker d) ≃ₗ[ZMod 2] LinearMap.range d := d.quotKerEquivRange with he
  set f0 : (LinearMap.range d) →ₗ[ZMod 2] ZMod 2 := φbar.comp e.symm.toLinearMap with hf0
  obtain ⟨η, hη⟩ := zmod2_extend_functional (LinearMap.range d) f0
  refine ⟨η, ?_⟩
  ext x
  have hmem : d x ∈ LinearMap.range d := ⟨x, rfl⟩
  have h1 : η (d x) = f0 ⟨d x, hmem⟩ := hη ⟨d x, hmem⟩
  have h2 : e.symm ⟨d x, hmem⟩ = Submodule.Quotient.mk x := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he, LinearMap.quotKerEquivRange_apply_mk]
  simp only [LinearMap.comp_apply, h1, hf0, LinearEquiv.coe_coe, h2, hφbar,
    Submodule.liftQ_apply]

/-- **The cycle inclusion realises the kernel of the differential.** Any chain
element killed by the differential out of degree `n+1` is the image of a cycle. -/
theorem mem_range_iCycles_of_d {X : TopCat.{0}} (n : ℕ)
    (x : (chainCxZMod2 X).X (n + 1))
    (hx : ((chainCxZMod2 X).d (n + 1) n).hom x = 0) :
    ∃ c : (chainCxZMod2 X).cycles (n + 1), ((chainCxZMod2 X).iCycles (n + 1)).hom c = x :=
  ⟨(chainCxZMod2 X).cyclesMk x n (by simp [ComplexShape.next_eq']) hx,
    (chainCxZMod2 X).i_cyclesMk x n (by simp [ComplexShape.next_eq']) hx⟩

/-- **Injectivity of the Kronecker classifier over `F₂`** (the "uniqueness" half
of the universal coefficient theorem over a field): a cohomology class whose
Kronecker functional vanishes is zero. -/
theorem kroneckerMap_injective (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (kroneckerMap X n).hom := by
  rw [(ModuleCat.mono_iff_injective (kroneckerMap X n)).symm, ModuleCat.mono_iff_injective]
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨φ, hφ, rfl⟩ := cocycleClass_surjective X n a
  -- The Kronecker functional of φ is zero.
  have hkf : (kroneckerFunctional X n φ hφ).hom = 0 := by
    rw [← kroneckerMap_cocycleClass X n φ hφ]; exact ha
  have hkf0 : kroneckerFunctional X n φ hφ = 0 := by
    apply ModuleCat.hom_ext; rw [hkf]; rfl
  -- Hence φ vanishes on cycles: iCycles ≫ φ = 0.
  have hiφ : (chainCxZMod2 X).iCycles n ≫ φ = 0 := by
    rw [← kroneckerFunctional_homologyπ X n φ hφ, hkf0, comp_zero]
  rcases n with _ | m
  · -- degree 0: every chain is a cycle, so iCycles is epi and φ = 0.
    have : Epi ((chainCxZMod2 X).iCycles 0) := by
      have : IsIso ((chainCxZMod2 X).iCycles 0) :=
        (chainCxZMod2 X).isIso_iCycles 0 0 (by simp [ComplexShape.next])
          ((chainCxZMod2 X).shape 0 0 (by simp [ComplexShape.down]))
      infer_instance
    have hφ0 : φ = 0 := by
      rw [← cancel_epi ((chainCxZMod2 X).iCycles 0), hiφ, comp_zero]
    rw [cocycleClass_congr X 0 hφ0 hφ (hφ0 ▸ hφ), cocycleClass_zero]
  · -- degree m+1: φ vanishes on the kernel of d, so φ is a coboundary.
    have hkerle : LinearMap.ker ((chainCxZMod2 X).d (m + 1) m).hom
        ≤ LinearMap.ker φ.hom := by
      intro x hx
      simp only [LinearMap.mem_ker] at hx ⊢
      obtain ⟨c, rfl⟩ := mem_range_iCycles_of_d m x hx
      have := congrArg (fun (t : (chainCxZMod2 X).cycles (m + 1) ⟶ _) => t.hom c) hiφ
      simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    obtain ⟨ηlin, hη⟩ := zmod2_factor_of_ker_le
      ((chainCxZMod2 X).d (m + 1) m).hom φ.hom hkerle
    set η : singularCochainGroup (ZMod 2) X m := ModuleCat.ofHom ηlin with hηdef
    have hcob : φ = cochainCoboundary (ZMod 2) X m η := by
      have hstep : cochainCoboundary (ZMod 2) X m η
          = (chainCxZMod2 X).d (m + 1) m ≫ η := rfl
      rw [hstep]
      apply ModuleCat.hom_ext
      simp only [ModuleCat.hom_comp, hηdef]
      exact hη.symm
    rw [cocycleClass_congr X (m + 1) hcob hφ
        (cochainCoboundary_cochainCoboundary X m η),
      cocycleClass_coboundary_zero]

/-- The Kronecker classifier is bijective over `F₂`. -/
theorem kroneckerMap_bijective (X : TopCat.{0}) (n : ℕ) :
    Function.Bijective (kroneckerMap X n).hom :=
  ⟨kroneckerMap_injective X n, kroneckerMap_surjective X n⟩

/-- **The universal coefficient isomorphism over `F₂`**:
`Hⁿ(X; F₂) ≅ Hom_{F₂}(Hₙ(X; F₂), F₂)`, the Kronecker classifier as an
isomorphism of `ModuleCat (ZMod 2)`. -/
noncomputable def kroneckerEquiv (X : TopCat.{0}) (n : ℕ) :
    cohomologyZMod2 X n ≅ homologyDualZMod2 X n :=
  (LinearEquiv.ofBijective (kroneckerMap X n).hom (kroneckerMap_bijective X n)).toModuleIso

end K1Injectivity.Singular
