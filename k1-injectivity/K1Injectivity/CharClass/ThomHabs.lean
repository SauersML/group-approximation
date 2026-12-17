/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXThomAssembly
public import K1Injectivity.CharClass.ThomRestrictSquare

/-! # `habs`: the coordinate image of the relative group is the Thom kernel -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 1. Exactness at the absolute group, as submodules -/

/-- **Exactness at `H^n(X)`**, in the form a range/kernel statement takes.  The two
inclusions are `relToAbs_comp_absToSub` and `relLES_exact_abs`. -/
theorem range_relToAbs_eq_ker_absToSub (R : Type) [CommRing R] (X : TopCat.{0})
    (A : Set X) (n : ℕ) :
    LinearMap.range (relToAbs R X A n).hom = LinearMap.ker (absToSub R A n).hom := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    have hcomp := relToAbs_comp_absToSub R X A n
    have h := congrArg (fun f : relCohomology R X A n ⟶ _ => f.hom b) hcomp
    simpa using h
  · intro ha
    obtain ⟨b, hb⟩ := relLES_exact_abs R X A n a (LinearMap.mem_ker.mp ha)
    exact ⟨b, hb⟩

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

variable {X P : TopCat.{0}}

/-! ## 2. The algebra -/

/-- **From a commuting square with an injective bottom edge and one exactness, the
range of the coordinate map is a kernel.**

`Φ` reads a class in coordinates, `j` is the map whose range is the kernel of `ρ`,
`T` is the map in coordinates, and `Ψ` is the identification of the target of `ρ`
that makes the square commute.  Nothing here is topology. -/
theorem range_comp_eq_ker_of_square {A B C D E : Type}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup D] [Module (ZMod 2) D]
    [AddCommGroup E] [Module (ZMod 2) E]
    (Φ : A ≃ₗ[ZMod 2] B) (j : C →ₗ[ZMod 2] A) (ρ : A →ₗ[ZMod 2] D)
    (T : B →ₗ[ZMod 2] E) (Ψ : E → D) (hΨ0 : Ψ 0 = 0) (hΨ : Function.Injective Ψ)
    (hex : LinearMap.range j = LinearMap.ker ρ)
    (hsq : ∀ x : A, Ψ (T (Φ x)) = ρ x) :
    LinearMap.range (Φ.toLinearMap.comp j) = LinearMap.ker T := by
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    have hjc : ρ (j c) = 0 :=
      LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self j c)
    refine LinearMap.mem_ker.mpr (hΨ ?_)
    rw [hΨ0]
    exact (hsq (j c)).trans hjc
  · intro hy
    have hTy : T y = 0 := LinearMap.mem_ker.mp hy
    have hrho : ρ (Φ.symm y) = 0 := by
      rw [← hsq (Φ.symm y), Φ.apply_symm_apply, hTy, hΨ0]
    obtain ⟨c, hc⟩ : Φ.symm y ∈ LinearMap.range j := by
      rw [hex]; exact LinearMap.mem_ker.mpr hrho
    refine ⟨c, ?_⟩
    show Φ (j c) = y
    rw [hc, Φ.apply_symm_apply]

/-! ## 3. `habs` -/

/-- **The coordinate image of the relative group is the kernel of the restriction.**

This is the `habs` of `LIXThomAssembly.thomData_of_absToSub`, at
`coeff = LinearEquiv.refl` and `g i` multiplication by the `i`-th Chern
coefficient of the subspace's presentation.  The `hinj0` of that theorem is a
separate input and is not proved here. -/
theorem range_thomJm_eq_ker_restrictMap (Z : Set P)
    (π : P ⟶ X) (π' : TopCat.of Z ⟶ X) (hπ : sInclusion Z ≫ π = π')
    (ξ : Hmod2 P 2) (ξ' : Hmod2 (TopCat.of Z) 2) (hξ : pull (sInclusion Z) 2 ξ = ξ')
    {r : ℕ} (L : LerayHirschGraded π ξ (r + 1)) (L' : LerayHirschGraded π' ξ' r) :
    LinearMap.range (thomJm L Z)
      = LinearMap.ker (ThomDeg.restrictMap (R := ZMod 2)
          (M := fun i : Fin (r + 1) => Hmod2 X (2 * r - 2 * (i : ℕ)))
          (fun i => chernMul L' i)) := by
  have hΨinj : Function.Injective
      (fun b : (i : Fin r) → Hmod2 X (2 * r - 2 * (i : ℕ)) =>
        ∑ i : Fin r, lhTerm π' ξ' (2 * r) (i : ℕ) (b i)) :=
    (LHCast.bijective_sum_lhTerm_of_graded L' (2 * r) (lhDomainCard_two_mul r)).1
  refine range_comp_eq_ker_of_square (lhTopEquiv L).symm
    (relToAbs (ZMod 2) P Z (2 * r)).hom (absToSub (ZMod 2) Z (2 * r)).hom _
    (fun b => ∑ i : Fin r, lhTerm π' ξ' (2 * r) (i : ℕ) (b i)) ?_ hΨinj
    (range_relToAbs_eq_ker_absToSub (ZMod 2) P Z (2 * r)) ?_
  · exact Finset.sum_eq_zero (fun i _ => lhTerm_zero π' ξ' (2 * r) (i : ℕ))
  · intro x
    have hx : ∑ i : Fin (r + 1),
        lhTerm π ξ (2 * r) (i : ℕ) ((lhTopEquiv L).symm x i) = x :=
      (lhTopEquiv L).apply_symm_apply x
    have hsq := absToSub_sum_lhTerm Z π π' hπ ξ ξ' hξ L' ((lhTopEquiv L).symm x)
    rw [hx] at hsq
    exact hsq.symm

end ThomChernDeg

end

end K1Injectivity.CharClass
