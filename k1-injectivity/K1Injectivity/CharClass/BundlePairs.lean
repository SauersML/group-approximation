/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleFrame
public import K1Injectivity.CharClass.BundleHomotopy
public import K1Injectivity.CharClass.BundleZeroSection

/-! # Complex vector bundles in the projection model, X: pairs and pullbacks -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

/-! ### Pullback on the total and projective spaces -/

section Pullback

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type} [Fintype ι]

/-- The map of projective bundles covering `f`. -/
def projComap (f : C(Y, X)) (p : Bundle X ι) : C(Proj (comap f p), Proj p) where
  toFun z := ⟨(f (z : Y × Matrix ι ι ℂ).1, (z : Y × Matrix ι ι ℂ).2), z.2⟩
  continuous_toFun :=
    ((f.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

end Pullback

/-! ### The trivial bundle -/

section Trivial

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem puncturedSet_triv :
    puncturedSet (triv X ι) = {v : X × (ι → ℂ) | v.2 ≠ 0} := by
  ext v
  constructor
  · intro hv
    exact hv.2
  · intro hv
    refine ⟨?_, hv⟩
    show (1 : Matrix ι ι ℂ) *ᵥ v.2 = v.2
    exact Matrix.one_mulVec _

end Trivial

/-! ### The affine chart as a map of pairs -/

section ChartPair

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [TopologicalSpace X] in
theorem zTrace_lineOf_eq_zero (x : X) {v : ι ⊕ Unit → ℂ} (hv : v ≠ 0)
    (hvl : v ∘ Sum.inl = 0) :
    zTrace ((x, lineOf v) : X × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) = 0 := by
  rw [lineOf_eq_rankOneProj_normalizeVec hv, zTrace_of_rankOneProj]
  have h : (normalizeVec v) ∘ Sum.inl
      = (((Real.sqrt (eucNormSq v))⁻¹ : ℝ) : ℂ) • (v ∘ Sum.inl) := rfl
  rw [h, hvl, smul_zero, eucNormSq_eq_zero_iff.mpr rfl, Complex.ofReal_zero]

/-- **The chart is a map of pairs.**  `E(p) ∖ 0` is carried onto the part of the
chart that misses the zero section, so `(E(p), E(p) ∖ 0)` sits inside
`(P(p ⊕ 1), P(p ⊕ 1) ∖ Z)` as an open pair. -/
theorem chartOf_mem_notZeroSet_iff (p : Bundle X ι) (v : Total p) :
    (chartOf p v : X × Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) ∈ notZeroSet p
      ↔ (v : X × (ι → ℂ)).2 ≠ 0 := by
  constructor
  · intro h hv0
    refine h.2 ?_
    have hcv : chartVec (v : X × (ι → ℂ)) ∘ Sum.inl = 0 := by
      rw [chartVec_comp_inl]
      exact hv0
    exact zTrace_lineOf_eq_zero _ (chartVec_ne_zero _) hcv
  · intro hv
    refine ⟨(chartOf p v).2.1, ?_⟩
    have hcv : chartVec (v : X × (ι → ℂ)) ∘ Sum.inl ≠ 0 := by
      rw [chartVec_comp_inl]
      exact hv
    exact zTrace_lineOf_ne_zero _ (chartVec_ne_zero _) hcv

end ChartPair

/-! ### The standard trivialization as a map of pairs -/

section TrivPair

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [TopologicalSpace X] [DecidableEq ι] in
theorem fibreEquivPi_eq_zero_iff {q : Matrix ι ι ℂ} (hq : IsStarProjection q) (r : ℕ)
    (hr : q.trace = (r : ℂ)) (v : ↥(fibreSet q)) :
    fibreEquivPi hq r hr v = 0 ↔ (v : ι → ℂ) = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fibreEquivPi hq r hr).symm h
    rw [Homeomorph.symm_apply_apply] at h2
    rw [h2]
    show stdFrame hq r hr *ᵥ (0 : Fin r → ℂ) = 0
    exact Matrix.mulVec_zero _
  · intro h
    show (stdFrame hq r hr)ᴴ *ᵥ (v : ι → ℂ) = 0
    rw [h, Matrix.mulVec_zero]

end TrivPair

/-! ### The sphere and the punctured space of a trivial bundle -/

section TrivialSphere

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A condition on the second factor alone cuts a product out of a subtype. -/
def sndSubtypeHomeo {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (S : Set B) :
    ↥{v : A × B | v.2 ∈ S} ≃ₜ A × ↥S where
  toFun v := ((v : A × B).1, ⟨(v : A × B).2, v.2⟩)
  invFun q := ⟨(q.1, (q.2 : B)), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

theorem sphereSet_triv :
    sphereSet (triv X ι) = {v : X × (ι → ℂ) | v.2 ∈ unitVectors ι} := by
  ext v
  constructor
  · intro hv
    exact hv.2
  · intro hv
    refine ⟨?_, hv⟩
    show (1 : Matrix ι ι ℂ) *ᵥ v.2 = v.2
    exact Matrix.one_mulVec _

/-- **The sphere bundle of a trivial bundle is the product with the unit
sphere of the fibre.** -/
noncomputable def sphereTrivHomeo : Sphere (triv X ι) ≃ₜ X × ↥(unitVectors ι) :=
  (Homeomorph.setCongr sphereSet_triv).trans (sndSubtypeHomeo (unitVectors ι))

/-- **The punctured total space of a trivial bundle is the product with the
punctured fibre.** -/
noncomputable def puncturedTrivHomeo :
    Punctured (triv X ι) ≃ₜ X × ↥({v : ι → ℂ | v ≠ 0}) :=
  (Homeomorph.setCongr puncturedSet_triv).trans (sndSubtypeHomeo {v : ι → ℂ | v ≠ 0})

/-- **`X × (ℂ^ι ∖ 0)` is homotopy equivalent to `X × S(ℂ^ι)`**, for every base
`X` at once.

This is `puncturedHomotopyEquivSphere` at the trivial bundle, read through the
two product presentations: the equivalence normalizes the second coordinate and
leaves the first alone.  It is the input a Gysin or Thom argument needs in order
to replace the pair `(X × ℂ^r, X × (ℂ^r ∖ 0))` by `(X × ℂ^r, X × S^{2r-1})`, at
which point the long exact sequence of the pair together with an ABSOLUTE
Kunneth for a sphere factor computes the pair -- no relative Kunneth and no
hypothesis on `X` are needed. -/
noncomputable def prodPuncturedHomotopyEquivSphere :
    ContinuousMap.HomotopyEquiv (X × ↥({v : ι → ℂ | v ≠ 0})) (X × ↥(unitVectors ι)) :=
  ((puncturedTrivHomeo (X := X) (ι := ι)).symm.toHomotopyEquiv.trans
      (puncturedHomotopyEquivSphere (triv X ι))).trans
    (sphereTrivHomeo (X := X) (ι := ι)).toHomotopyEquiv

end TrivialSphere

end Bundle

end CharClass
end K1Injectivity
