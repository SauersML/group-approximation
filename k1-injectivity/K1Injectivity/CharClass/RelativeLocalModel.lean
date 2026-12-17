/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.AlgTop.PuncturedNormedSphereMore
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.CohomologyContractible
public import K1Injectivity.CharClass.CohomologySphere
public import K1Injectivity.CharClass.RelativeLocal
public import K1Injectivity.Singular.Spheres

/-! # The local model `H^{2r}(ℂ^r, ℂ^r ∖ 0; F₂) ≅ F₂` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 0. Transport along an equality of subspaces -/

/-- Relative cohomology transported along an equality of the subspace. -/
def relCohomologySetCongr (R : Type) [CommRing R] (X : TopCat.{0}) {A B : Set X}
    (h : A = B) (n : ℕ) : relCohomology R X A n ≅ relCohomology R X B n :=
  eqToIso (by rw [h])

/-! ## 1. The punctured space and the sphere -/

/-- The complement of the origin in `ℂ^r`.  Reducibly `{(0 : Fin r → ℂ)}ᶜ`. -/
abbrev puncturedSet (r : ℕ) : Set (Fin r → ℂ) := {(0 : Fin r → ℂ)}ᶜ

theorem one_le_two_mul_succ (d : ℕ) : 1 ≤ 2 * d + 1 := by omega

/-- **`ℂ^{d+1} ∖ 0` is homotopy equivalent to `S^{2d+1}`.** -/
def puncturedEquivSphere (d : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(puncturedSet (d + 1)) (Sphere (2 * d + 1)) :=
  AlgTop.complexPuncturedHomotopyEquivSphere d

/-- The cohomology of the punctured space in the sphere's top degree is `F₂`. -/
def puncturedTopEquiv (d : ℕ) :
    Hmod2 (TopCat.of ↥(puncturedSet (d + 1))) (2 * d + 1) ≃ₗ[ZMod 2] ZMod 2 :=
  (pullEquivOfHomotopyEquiv (puncturedEquivSphere d) (2 * d + 1)).symm.trans
    (sphereTopEquiv (2 * d + 1) (one_le_two_mul_succ d))

/-! ## 2. The ambient space is contractible -/

theorem isZero_complexSpace_cohomology (r k : ℕ) (hk : 1 ≤ k) :
    IsZero ((cochainCx (ZMod 2) (TopCat.of (Fin r → ℂ))).homology k) :=
  cohomology_isZero_of_contractible (Fin r → ℂ) k hk

/-! ## 3. The connecting isomorphism of the pair -/

/-- The connecting map of the pair `(ℂ^{d+1}, ℂ^{d+1} ∖ 0)` is an isomorphism in
the relevant degree, both neighbouring absolute groups being zero.  Stated in the
`cochainCx` vocabulary of `relDeltaIso` so that no unfolding is needed here. -/
def puncturedDeltaIso (d : ℕ) :
    (cochainCx (ZMod 2) (TopCat.of (puncturedSet (d + 1)))).homology (2 * d + 1)
      ≅ relCohomology (ZMod 2) (TopCat.of (Fin (d + 1) → ℂ))
          (puncturedSet (d + 1)) (2 * (d + 1)) :=
  relDeltaIso (ZMod 2) (TopCat.of (Fin (d + 1) → ℂ)) (puncturedSet (d + 1))
    (2 * d + 1)
    (isZero_complexSpace_cohomology (d + 1) (2 * d + 1) (one_le_two_mul_succ d))
    (isZero_complexSpace_cohomology (d + 1) (2 * d + 1 + 1) (by omega))

/-! ## 4. The degenerate case `r = 0` -/

theorem puncturedSet_zero : puncturedSet 0 = ∅ := by
  ext x
  simp only [puncturedSet, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_not]
  exact funext fun i => i.elim0

/-! ## 5. The local model -/

/-- **(B6)** `H^{2r}(ℂ^r, ℂ^r ∖ 0; F₂) ≅ F₂`. -/
def localEquiv : (r : ℕ) →
    relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r)
      ≃ₗ[ZMod 2] ZMod 2
  | 0 =>
      (relCohomologySetCongr (ZMod 2) (TopCat.of (Fin 0 → ℂ))
          puncturedSet_zero 0).toLinearEquiv.trans
        ((relEmptyIso (ZMod 2) (TopCat.of (Fin 0 → ℂ)) 0).toLinearEquiv.trans
          (cohZeroEquivOfContractible (Fin 0 → ℂ)))
  | (d + 1) =>
      (puncturedDeltaIso d).symm.toLinearEquiv.trans (puncturedTopEquiv d)

/-- **(B6)** The generator of `H^{2r}(ℂ^r, ℂ^r ∖ 0; F₂)`. -/
def localGenerator (r : ℕ) :
    relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r) :=
  (localEquiv r).symm 1

@[simp] theorem localEquiv_localGenerator (r : ℕ) :
    localEquiv r (localGenerator r) = 1 :=
  (localEquiv r).apply_symm_apply 1

theorem localGenerator_ne_zero (r : ℕ) : localGenerator r ≠ 0 := by
  intro h
  have h1 : localEquiv r (localGenerator r) = 1 := localEquiv_localGenerator r
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The local model is one dimensional: every class is a multiple of the
generator. -/
theorem eq_smul_localGenerator (r : ℕ)
    (a : relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r)) :
    a = (localEquiv r a) • localGenerator r := by
  rw [localGenerator, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-! ## 6. Transport along a homeomorphism of punctured pairs -/

/-- A homeomorphism `e` of the ambient
subspaces `D ⊆ X` and `V ⊆ Y` carrying the marked point `z` to the marked point
`o` induces an isomorphism on the relative cohomology of the punctured pairs. This is the shape produced by `EulerLocalChart.openPartialHomeomorphChartPair`;
combined with `ne_zero_of_iso` it moves a nonzero local class along a chart with
no degree computation. -/
def relCohomologyCongrPoint {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set X} {V : Set Y} (e : ↥D ≃ₜ ↥V) {z : X} (hz : z ∈ D) {o : Y} (ho : o ∈ V)
    (hzo : (e ⟨z, hz⟩ : ↥V) = ⟨o, ho⟩) (n : ℕ) :
    relCohomology (ZMod 2) (TopCat.of ↥D)
        ((Subtype.val : ↥D → X) ⁻¹' ({z}ᶜ : Set X)) n
      ≅ relCohomology (ZMod 2) (TopCat.of ↥V)
        ((Subtype.val : ↥V → Y) ⁻¹' ({o}ᶜ : Set Y)) n :=
  relCohomologyCongr e _ _ (by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      intro hcon
      refine hq ?_
      have h1 : e q = ⟨o, ho⟩ := Subtype.ext hcon
      have h2 : q = ⟨z, hz⟩ := by
        apply e.injective
        rw [h1, hzo]
      exact congrArg Subtype.val h2
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      intro hcon
      refine hp ?_
      have h1 : e.symm p = ⟨z, hz⟩ := Subtype.ext hcon
      have h2 : p = ⟨o, ho⟩ := by
        rw [← e.apply_symm_apply p, h1, hzo]
      exact congrArg Subtype.val h2) n

end

end K1Injectivity.CharClass
