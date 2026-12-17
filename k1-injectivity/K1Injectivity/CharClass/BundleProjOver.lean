/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLocal

/-! # Complex vector bundles in the projection model, XX: the part over an open set -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

section ProjOver

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The part of `P(p)` lying over `U`. -/
def projOverSet (p : Bundle X ι) (U : Set X) : Set (Proj p) := (projPi p) ⁻¹' U

theorem projOverHomeo_toFun_mem (p : Bundle X ι) (U : Set X)
    (w : Proj (p.restrictTo U)) :
    ((((w : ↥U × Matrix ι ι ℂ).1 : X), (w : ↥U × Matrix ι ι ℂ).2) : X × Matrix ι ι ℂ)
      ∈ projSet p :=
  w.2

theorem projOverHomeo_invFun_mem (p : Bundle X ι) (U : Set X)
    (z : ↥(projOverSet p U)) :
    (((⟨((z : Proj p) : X × Matrix ι ι ℂ).1, z.2⟩ : ↥U),
      ((z : Proj p) : X × Matrix ι ι ℂ).2) : ↥U × Matrix ι ι ℂ)
      ∈ projSet (p.restrictTo U) :=
  (z : Proj p).2

/-- **The part of `P(p)` over `U` is `P(p|_U)`, over the base.**  Both sides
carry the same matrix at the same point; only the ambient subtype differs. -/
def projOverHomeo (p : Bundle X ι) (U : Set X) :
    Proj (p.restrictTo U) ≃ₜ ↥(projOverSet p U) where
  toFun w :=
    ⟨⟨(((w : ↥U × Matrix ι ι ℂ).1 : X), (w : ↥U × Matrix ι ι ℂ).2),
        projOverHomeo_toFun_mem p U w⟩, (w : ↥U × Matrix ι ι ℂ).1.2⟩
  invFun z :=
    ⟨(⟨((z : Proj p) : X × Matrix ι ι ℂ).1, z.2⟩,
        ((z : Proj p) : X × Matrix ι ι ℂ).2), projOverHomeo_invFun_mem p U z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((((continuous_subtypeVal.comp
      (continuous_fst.comp continuous_subtypeVal))).prodMk
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((((continuous_fst.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)).prodMk
        (continuous_snd.comp
          (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _

/-! ### The inclusion, as a bundled map -/

theorem projInclOn_mem (p : Bundle X ι) (U : Set X) (w : Proj (p.restrictTo U)) :
    ((((w : ↥U × Matrix ι ι ℂ).1 : X), (w : ↥U × Matrix ι ι ℂ).2) : X × Matrix ι ι ℂ)
      ∈ projSet p :=
  w.2

/-- **The inclusion of the restricted projectivisation**, forgetting that the
base point lies in `U`.  The mirror of `totalInclOn`. -/
def projInclOn (p : Bundle X ι) (U : Set X) : C(Proj (p.restrictTo U), Proj p) where
  toFun w := ⟨(((w : ↥U × Matrix ι ι ℂ).1 : X), (w : ↥U × Matrix ι ι ℂ).2),
    projInclOn_mem p U w⟩
  continuous_toFun :=
    (((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal))).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

/-- **Including into the whole projectivisation commutes with the hyperplane
inclusion.**  By `rfl`: `restrictTo_plusOne` makes the two sides typecheck
against each other with no transport, and both carry the same padded matrix over
the same base point. -/
theorem projInclOn_projIncl [DecidableEq ι] (p : Bundle X ι) (U : Set X)
    (w : Proj (p.restrictTo U)) :
    projInclOn p.plusOne U (projIncl (p.restrictTo U) w)
      = projIncl p (projInclOn p U w) := rfl

end ProjOver

end Bundle

end CharClass
end K1Injectivity
