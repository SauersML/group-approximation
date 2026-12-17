/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleFrame

/-! # Complex vector bundles in the projection model, XXVI: local triviality over a -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section LocalOn

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem projTrivOn_invFun_mem (p : Bundle X ι) (x₀ : X) (V : Set X) (hV : V ⊆ trivSet p x₀)
    (z : ↥V × ↥(projFibreSet (p x₀))) :
    (z.1, conjNormalize (intert p x₀ (z.1 : X))⁻¹ (z.2 : Matrix ι ι ℂ)) ∈
      projSet (p.restrictTo V) :=
  conjNormalize_mem_projFibreSet (isUnit_det_inv_intert (hV z.1.2))
    (inv_intert_mul (hV z.1.2)) z.2.2

/-- **Local triviality of the projective bundle over any subset of a
trivialising set.**  `projTriv` is the case `V = trivSet p x₀`. -/
noncomputable def projTrivOn (p : Bundle X ι) (x₀ : X) (V : Set X) (hV : V ⊆ trivSet p x₀) :
    Proj (p.restrictTo V) ≃ₜ ↥V × ↥(projFibreSet (p x₀)) where
  toFun z := ((z : ↥V × Matrix ι ι ℂ).1,
    ⟨conjNormalize (intert p x₀ ((z : ↥V × Matrix ι ι ℂ).1 : X))
      (z : ↥V × Matrix ι ι ℂ).2,
      conjNormalize_mem_projFibreSet
        (isUnit_det_intert (hV (z : ↥V × Matrix ι ι ℂ).1.2))
        (intert_mul p x₀ _) z.2⟩)
  invFun z := ⟨(z.1, conjNormalize (intert p x₀ (z.1 : X))⁻¹ (z.2 : Matrix ι ι ℂ)),
    projTrivOn_invFun_mem p x₀ V hV z⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact conjNormalize_conjNormalize
      (isUnit_det_intert (hV (z : ↥V × Matrix ι ι ℂ).1.2)) z.2
  right_inv z := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    have hinv : ((intert p x₀ (z.1 : X))⁻¹)⁻¹ = intert p x₀ (z.1 : X) :=
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_intert (hV z.1.2))
    have h := conjNormalize_conjNormalize (a := (intert p x₀ (z.1 : X))⁻¹)
      (isUnit_det_inv_intert (hV z.1.2)) z.2.2
    rwa [hinv] at h
  continuous_toFun :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_conjNormalize
        ((continuous_intert p x₀).comp
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)))
        (continuous_snd.comp continuous_subtypeVal)
        (fun z => by
          obtain ⟨u, hu, hru, -⟩ := exists_unitVector_of_mem_projFibreSet z.2
          simp only [Function.comp_apply, hru]
          exact (trace_conj_ne_zero_iff _ _).mpr
            (mulVec_ne_zero_of_isUnit
              (isUnit_det_intert (hV (z : ↥V × Matrix ι ι ℂ).1.2))
              (ne_zero_of_eucNormSq_eq_one hu)))).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk
      (continuous_conjNormalize
        (((continuous_inv_intert p x₀).comp (continuous_inclusion hV)).comp continuous_fst)
        (continuous_subtypeVal.comp continuous_snd)
        (fun z => by
          obtain ⟨u, hu, hru, -⟩ := exists_unitVector_of_mem_projFibreSet z.2.2
          simp only [Function.comp_apply, hru]
          exact (trace_conj_ne_zero_iff _ _).mpr
            (mulVec_ne_zero_of_isUnit (isUnit_det_inv_intert (hV z.1.2))
              (ne_zero_of_eucNormSq_eq_one hu))))).subtype_mk _

end LocalOn

end Bundle

/-- **`P(p)` is literally `V × ℂP^d` over any subset of a trivialising set.**
The shape a cover induction consumes, since its predicate must be closed under
intersection with an arbitrary open. -/
noncomputable def Bundle.projTrivStdOn {X : Type} [TopologicalSpace X] {ι : Type}
    [Fintype ι] [DecidableEq ι] (p : Bundle X ι) (x₀ : X) (V : Set X)
    (hV : V ⊆ Bundle.trivSet p x₀) (d : ℕ) (hr : p.rank x₀ = d + 1) :
    Bundle.Proj (p.restrictTo V) ≃ₜ ↥V × CP d :=
  (Bundle.projTrivOn p x₀ V hV).trans
    (Homeomorph.prodCongr (Homeomorph.refl _)
      (projFibreEquivCP (p.isStarProjection x₀) d (by rw [Bundle.trace_eq_rank, hr])))

theorem Bundle.projTrivStdOn_over_base {X : Type} [TopologicalSpace X] {ι : Type}
    [Fintype ι] [DecidableEq ι] (p : Bundle X ι) (x₀ : X) (V : Set X)
    (hV : V ⊆ Bundle.trivSet p x₀) (d : ℕ) (hr : p.rank x₀ = d + 1)
    (z : Bundle.Proj (p.restrictTo V)) :
    (Bundle.projTrivStdOn p x₀ V hV d hr z).1 = Bundle.projPi (p.restrictTo V) z := rfl

end CharClass
end K1Injectivity
