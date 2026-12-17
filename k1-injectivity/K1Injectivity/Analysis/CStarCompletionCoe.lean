/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.CStarCompletion

/-! # The canonical map into a completion, as a ⋆-algebra homomorphism -/

@[expose] public section

-- Some types are compared after unfolding their definitions.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace CStarCompletion

open UniformSpace UniformSpace.Completion

section Coe

-- `StarModule ℂ A` is deliberately absent: a `→⋆ₐ[ℂ]` needs `Algebra` and
-- `Star` on each side, and the completion's `Algebra ℂ` instance is built by
-- density from the module laws without touching `star`.
variable (A : Type*) [NormedRing A] [StarRing A] [NormedStarGroup A]
  [NormedAlgebra ℂ A]

/-- **The canonical map into the completion is a ⋆-algebra homomorphism.**

Every field is one of the `Completion.coe_*` transport lemmas, except the
scalar one, where `algebraMap ℂ (Completion A) r` has to be recognized as the
image of `algebraMap ℂ A r`; both sides are `r • 1`, so `Completion.coe_smul`
and `Completion.coe_one` settle it. -/
noncomputable def coeStarAlgHom : A →⋆ₐ[ℂ] Completion A where
  toFun a := (a : Completion A)
  -- tactic form throughout: `rw` instantiates these regardless of whether the
  -- carrier is an explicit or implicit argument of the transport lemma.
  map_one' := by rw [Completion.coe_one]
  map_zero' := by rw [Completion.coe_zero]
  map_add' a b := by rw [Completion.coe_add]
  map_mul' a b := by rw [Completion.coe_mul]
  commutes' r := by
    show ((algebraMap ℂ A r : A) : Completion A) = algebraMap ℂ (Completion A) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Completion.coe_smul, Completion.coe_one]
  map_star' a := (star_coe a).symm

@[simp] theorem coeStarAlgHom_apply (a : A) :
    coeStarAlgHom A a = (a : Completion A) := rfl

/-- The canonical map is isometric, so in particular injective on a genuinely
normed `A`: the completion adds points but identifies none. -/
theorem norm_coeStarAlgHom (a : A) : ‖coeStarAlgHom A a‖ = ‖a‖ :=
  Completion.norm_coe a

/-- The canonical map has dense range.  With
`CStarCompletionHom.extendStarAlgHom_unique` this is what makes an extension
across the completion unique. -/
theorem denseRange_coeStarAlgHom : DenseRange (coeStarAlgHom A) :=
  Completion.denseRange_coe

end Coe

end CStarCompletion
end K1Injectivity
