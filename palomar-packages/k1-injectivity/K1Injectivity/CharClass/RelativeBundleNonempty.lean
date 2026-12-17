/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleSpace

/-! # Non-emptiness of the projective bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity

namespace CharClass

namespace RelativeSupport

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- A bundle of positive rank at a point is nonzero there. -/
theorem ne_zero_of_rank_pos (p : Bundle X ι) (x : X) (hx : 0 < p.rank x) : p x ≠ 0 := by
  intro h
  have h0 : ((p.rank x : ℕ) : ℂ) = 0 := by
    rw [← p.trace_eq_rank x, h, Matrix.trace_zero]
  have hz : p.rank x = 0 := by exact_mod_cast h0
  omega

/-- **The fibre of the projective bundle is nonempty over a point of positive
rank.**  A nonzero column of `p x` is a nonzero vector fixed by `p x`, and the
line it spans is a point of the fibre. -/
theorem nonempty_proj (p : Bundle X ι) (x : X) (hx : 0 < p.rank x) :
    Nonempty (Bundle.Proj p) := by
  classical
  have hne : p x ≠ 0 := ne_zero_of_rank_pos p x hx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  obtain ⟨j₀, hij⟩ := Function.ne_iff.mp hi₀
  refine ⟨⟨(x, lineOf fun i => p x i j₀), ?_⟩⟩
  refine Bundle.mem_projSet_of_lineOf (fun hu => hij (congrFun hu i₀)) ?_
  funext i
  show ∑ k, p x i k * p x k j₀ = p x i j₀
  rw [← Matrix.mul_apply, p.mul_self]

/-- **The form the flag tower consumes.**  Over a nonempty base on which the rank
is everywhere positive, the projective bundle is nonempty. -/
theorem nonempty_proj_of_forall [Nonempty X] (p : Bundle X ι)
    (h : ∀ x, 0 < p.rank x) : Nonempty (Bundle.Proj p) :=
  nonempty_proj p (Classical.arbitrary X) (h _)

end RelativeSupport

end CharClass

end K1Injectivity
