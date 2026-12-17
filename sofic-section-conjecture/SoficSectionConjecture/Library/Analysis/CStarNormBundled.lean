/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarSeminormQuotient

/-!
# From an unbundled C⋆-norm to a C⋆-algebra
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

universe u

section Bundled

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] {p : A → ℝ}

/-- `A`, retagged so that the C⋆-norm `p` is its norm.  Indexed by the proof so
that the instances below are inferable. -/
def WithCStarNorm (_h : IsCStarNorm p) : Type u := A

namespace WithCStarNorm

instance ring (h : IsCStarNorm p) : Ring (WithCStarNorm h) :=
  inferInstanceAs (Ring A)

instance starRing (h : IsCStarNorm p) : StarRing (WithCStarNorm h) :=
  inferInstanceAs (StarRing A)

instance algebra (h : IsCStarNorm p) : Algebra ℂ (WithCStarNorm h) :=
  inferInstanceAs (Algebra ℂ A)

instance starModule [StarModule ℂ A] (h : IsCStarNorm p) :
    StarModule ℂ (WithCStarNorm h) :=
  inferInstanceAs (StarModule ℂ A)

/-- The chosen C⋆-norm, installed as the norm.  Its additive group is the
ambient one; only the metric and uniformity are new. -/
noncomputable instance normedAddCommGroup (h : IsCStarNorm p) :
    NormedAddCommGroup (WithCStarNorm h) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := p
      map_zero' := h.isCStarSeminorm.map_zero
      add_le' := h.isCStarSeminorm.add_le
      neg' := h.isCStarSeminorm.map_neg
      eq_zero_of_map_eq_zero' := h.eq_zero }

@[simp] theorem norm_eq (h : IsCStarNorm p) (a : WithCStarNorm h) :
    ‖a‖ = p a := rfl

noncomputable instance normedRing (h : IsCStarNorm p) :
    NormedRing (WithCStarNorm h) :=
  { normedAddCommGroup h, ring h with
    norm_mul_le := h.isCStarSeminorm.mul_le }

/-- The involution is isometric, because a C⋆-seminorm is star-invariant --- a
theorem of `CStarTensorProductSeminorm`, not an axiom. -/
noncomputable instance normedStarGroup (h : IsCStarNorm p) :
    NormedStarGroup (WithCStarNorm h) where
  norm_star_le a := le_of_eq (h.isCStarSeminorm.map_star a)

/-- **The C⋆-identity**, transported from the unbundled statement. -/
noncomputable instance cstarRing (h : IsCStarNorm p) :
    CStarRing (WithCStarNorm h) where
  norm_mul_self_le a := le_of_eq (h.isCStarSeminorm.cstar a).symm

noncomputable instance normedSpace (h : IsCStarNorm p) :
    NormedSpace ℂ (WithCStarNorm h) where
  norm_smul_le c a := le_of_eq (h.isCStarSeminorm.smul c a)

noncomputable instance normedAlgebra (h : IsCStarNorm p) :
    NormedAlgebra ℂ (WithCStarNorm h) where
  norm_smul_le c a := le_of_eq (h.isCStarSeminorm.smul c a)

/-! ### Crossing the retagging

The synonym is `A` itself, so the identity is a ⋆-algebra homomorphism in each
direction and every field is `rfl`. -/

end WithCStarNorm

end Bundled

end CStarTensor
end GroupApproximation
