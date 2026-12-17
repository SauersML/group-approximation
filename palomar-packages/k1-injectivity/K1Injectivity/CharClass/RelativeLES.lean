/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.RelativeCochains

/-! # The long exact sequence of a pair -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicTopology Limits
open K1Injectivity.Singular
open K1Injectivity.Singular.AffineBarycentricSubdivision

namespace K1Injectivity.CharClass

noncomputable section

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-! ## 1. The three maps -/

/-- `j^* : H^n(X, A) ⟶ H^n(X)`, induced by the inclusion of relative cochains. -/
def relToAbs (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relCohomology R X A n ⟶ (cochainCx R X).homology n :=
  HomologicalComplex.homologyMap (relInclusion R X A) n

/-- `i^* : H^n(X) ⟶ H^n(A)`, the pullback along the inclusion of the subspace. -/
def absToSub (R : Type) [CommRing R] {X : TopCat.{0}} (A : Set X) (n : ℕ) :
    (cochainCx R X).homology n ⟶ (cochainCx R (TopCat.of A)).homology n :=
  HomologicalComplex.homologyMap (pairRestriction R A) n

/-- `i^*` is the cohomology pullback of the inclusion of the subspace. -/
theorem absToSub_eq_cohPullback (A : Set X) (n : ℕ) :
    absToSub (ZMod 2) A n = cohPullback (sInclusion A) n := rfl

/-- The **connecting map** `δ : H^n(A) ⟶ H^{n+1}(X, A)` of the pair. -/
def relDelta (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    (cochainCx R (TopCat.of A)).homology n ⟶ relCohomology R X A (n + 1) :=
  (pairShortExact R X A).δ n (n + 1) rfl

/-! ## 2. The composites vanish -/

theorem relToAbs_comp_absToSub (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relToAbs R X A n ≫ absToSub R A n = 0 := by
  rw [relToAbs, absToSub, ← HomologicalComplex.homologyMap_comp,
    relInclusion_comp_pairRestriction, HomologicalComplex.homologyMap_zero]

theorem absToSub_comp_relDelta (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    absToSub R A n ≫ relDelta R X A n = 0 :=
  (pairShortExact R X A).comp_δ n (n + 1) rfl

theorem relDelta_comp_relToAbs (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relDelta R X A n ≫ relToAbs R X A (n + 1) = 0 :=
  (pairShortExact R X A).δ_comp n (n + 1) rfl

/-! ## 3. Exactness, in element form -/

/-- **Exactness at `H^n(X)`.** A class of `X` restricting to zero on `A` comes from
a relative class. -/
theorem relLES_exact_abs (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (a : (cochainCx R X).homology n) (ha : (absToSub R A n).hom a = 0) :
    ∃ b : relCohomology R X A n, (relToAbs R X A n).hom b = a :=
  (ShortComplex.moduleCat_exact_iff _).1 ((pairShortExact R X A).homology_exact₂ n) a ha

/-- **Exactness at `H^n(A)`.** A class of `A` killed by the connecting map is a
restriction. -/
theorem relLES_exact_sub (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (a : (cochainCx R (TopCat.of A)).homology n) (ha : (relDelta R X A n).hom a = 0) :
    ∃ b : (cochainCx R X).homology n, (absToSub R A n).hom b = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((pairShortExact R X A).homology_exact₃ n (n + 1) rfl) a ha

/-- **Exactness at `H^{n+1}(X, A)`.** A relative class dying in `H^{n+1}(X)` is a
connecting image. -/
theorem relLES_exact_rel (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (a : relCohomology R X A (n + 1)) (ha : (relToAbs R X A (n + 1)).hom a = 0) :
    ∃ b : (cochainCx R (TopCat.of A)).homology n, (relDelta R X A n).hom b = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((pairShortExact R X A).homology_exact₁ n (n + 1) rfl) a ha

/-! ## 4. The two standard isomorphism criteria -/

/-- If the absolute cohomology of `X` vanishes in degrees `n` and `n+1`, the
connecting map `δ : H^n(A) ⟶ H^{n+1}(X, A)` is an isomorphism. -/
theorem isIso_relDelta (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (h₁ : IsZero ((cochainCx R X).homology n))
    (h₂ : IsZero ((cochainCx R X).homology (n + 1))) :
    IsIso (relDelta R X A n) := by
  have hmono : Mono (relDelta R X A n) :=
    ((pairShortExact R X A).homology_exact₃ n (n + 1) rfl).mono_g (h₁.eq_of_src _ _)
  have hepi : Epi (relDelta R X A n) :=
    ((pairShortExact R X A).homology_exact₁ n (n + 1) rfl).epi_f (h₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The connecting isomorphism `H^n(A) ≅ H^{n+1}(X, A)` under the two vanishing
hypotheses of `isIso_relDelta`. -/
def relDeltaIso (R : Type) [CommRing R] (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (h₁ : IsZero ((cochainCx R X).homology n))
    (h₂ : IsZero ((cochainCx R X).homology (n + 1))) :
    (cochainCx R (TopCat.of A)).homology n ≅ relCohomology R X A (n + 1) :=
  have := isIso_relDelta R X A n h₁ h₂
  asIso (relDelta R X A n)

/-! ## 5. The empty subspace -/

/-- No singular simplex has image inside the empty set (the standard simplex is
nonempty, its barycenter being a point of it). -/
theorem not_isSubordinate_empty (n : ℕ) (σ : singularSimplices X n) :
    ¬ IsSubordinate (∅ : Set X) σ := fun h =>
  (h (Set.mem_range_self (deltaBarycenter n))).elim

theorem relCochainSubmodule_empty (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    relCochainSubmodule R X (∅ : Set X) n = ⊤ := by
  refine eq_top_iff.2 ?_
  intro φ _ σ hσ
  exact ((not_isSubordinate_empty n σ) hσ).elim

instance isIso_relInclusion_empty_f (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    IsIso ((relInclusion R X (∅ : Set X)).f n) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun a b hab => Subtype.ext hab, ?_⟩
  intro φ
  exact ⟨⟨φ, by rw [relCochainSubmodule_empty]; trivial⟩, rfl⟩

instance isIso_relInclusion_empty (R : Type) [CommRing R] (X : TopCat.{0}) :
    IsIso (relInclusion R X (∅ : Set X)) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **`H^n(X, ∅) ≅ H^n(X)`.** -/
def relEmptyIso (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    relCohomology R X (∅ : Set X) n ≅ (cochainCx R X).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n).mapIso
    (asIso (relInclusion R X (∅ : Set X)))

end

end K1Injectivity.CharClass
