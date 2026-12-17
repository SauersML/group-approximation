/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Analysis.CStarTensorProductSpatial

/-!
# The coefficient calculus for Takesaki's identification

Used for a theorem of M. Takesaki on tensor products of C⋆-algebras.
-/

@[expose] public section

namespace GroupApproximation
namespace CStarTensor

open scoped InnerProductSpace TensorProduct

universe u v w x

/-! ## The operator norm from a dense submodule -/

/-! ## Real-part bridges

`inner_self_eq_norm_sq` and `inner_self_im` are stated at `RCLike.re` and
`RCLike.im`; the files below work with the `Complex.re`/`Complex.im` projections.
The two bridges restate them once, so every rewrite below matches
syntactically. -/

theorem re_inner_self {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v : V) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
  simpa [RCLike.re_to_complex] using h

/-! ## The numerical-range bound -/

section Numerical

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

end Numerical

/-! ## The positivity transfer to states -/

/-! ## The slice maps -/

section Slice

variable {A : Type u} {B : Type v} [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A] [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {H : Type w} {K : Type x} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {n : ℕ}

/-! ## The mirrored slices, for the second factor -/

end Slice

end CStarTensor
end GroupApproximation
