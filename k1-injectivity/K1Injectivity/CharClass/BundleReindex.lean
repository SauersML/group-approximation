/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLineTriv

/-! # Complex vector bundles in the projection model, XXII: rank one, and reindexing -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

/-! ### The projectivisation of a rank-one bundle -/

section RankOne

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- **A point of `P(p)` over a rank-one `p` is `p` itself.**  It is a
subprojection of `p` of the same trace, and a projection of trace zero is
zero. -/
theorem eq_of_mem_projSet_of_trace_one {p : Bundle X ι} (hp : ∀ x, (p x).trace = 1)
    (z : Proj p) :
    (z : X × Matrix ι ι ℂ).2 = p (z : X × Matrix ι ι ℂ).1 := by
  have hsub : IsStarProjection
      (p (z : X × Matrix ι ι ℂ).1 - (z : X × Matrix ι ι ℂ).2) :=
    isStarProjection_sub (p.isStarProjection _) (isStarProjection_of_mem_projSet z.2)
      z.2.2.2.2 (absorb_right_of_mem_projSet z.2)
  have htr : (p (z : X × Matrix ι ι ℂ).1 - (z : X × Matrix ι ι ℂ).2).trace = 0 := by
    rw [Matrix.trace_sub, hp, trace_of_mem_projSet z.2, sub_self]
  exact (sub_eq_zero.mp (proj_eq_zero_of_trace_eq_zero hsub htr)).symm

/-- **The projectivisation of a rank-one bundle is the base**, over the base. -/
def projRankOneHomeo (p : Bundle X ι) (hp : ∀ x, (p x).trace = 1) : Proj p ≃ₜ X where
  toFun z := (z : X × Matrix ι ι ℂ).1
  invFun x := ⟨(x, p x), p.conjTranspose_eq x, p.mul_self x, hp x, p.mul_self x⟩
  left_inv z := Subtype.ext (Prod.ext rfl (eq_of_mem_projSet_of_trace_one hp z).symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtypeVal
  continuous_invFun := (continuous_id.prodMk p.continuous).subtype_mk _

theorem projRankOneHomeo_over_base (p : Bundle X ι) (hp : ∀ x, (p x).trace = 1)
    (z : Proj p) : projRankOneHomeo p hp z = projPi p z := rfl

end RankOne

end Bundle

end CharClass
end K1Injectivity
