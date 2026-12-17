/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXVBundle
public import K1Injectivity.CharClass.SliceVFlat

/-! # The lines of `V` over the projective base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open scoped Matrix
open K1Injectivity.STW59

noncomputable section

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-- The lines of `V`, over the projective base.  They do not see the sphere
coordinate, so reading them at a constant one loses nothing. -/
def vLineY (b : Fin 3 ⊕ HBlk dd) (y : baseY dd) : Matrix (VIdx dd) (VIdx dd) ℂ :=
  vLine b ((negEThree, y) : baseM dd)

theorem trace_vLineY (b : Fin 3 ⊕ HBlk dd) (y : baseY dd) :
    Matrix.trace (vLineY b y) = 1 := trace_vLine b _

/-- **The decomposition over the projective base.** -/
theorem VmatY_eq_sum_lines (y : baseY dd) :
    VmatY y = ∑ b : Fin 3 ⊕ HBlk dd, vLineY b y := by
  rw [show VmatY y = Vmat ((negEThree, y) : baseM dd) from VmatY_eq ((negEThree, y) : baseM dd)]
  exact Vmat_eq_sum_lines _

/-- The lines over the projective base, indexed by a natural and zero off the
range. -/
def vLineYFlat (dd : Fin ℓ → ℕ) (y : baseY dd) (l : ℕ) :
    Matrix (VIdx dd) (VIdx dd) ℂ :=
  if h : l < lixRank dd then vLineY ((vIndexEquiv dd).symm ⟨l, h⟩) y else 0

theorem vLineYFlat_apply_equiv (dd : Fin ℓ → ℕ) (y : baseY dd) (b : Fin 3 ⊕ HBlk dd) :
    vLineYFlat dd y ((vIndexEquiv dd b : Fin (lixRank dd)) : ℕ) = vLineY b y := by
  have hlt : ((vIndexEquiv dd b : Fin (lixRank dd)) : ℕ) < lixRank dd :=
    (vIndexEquiv dd b).isLt
  have hb : (vIndexEquiv dd).symm ⟨((vIndexEquiv dd b : Fin (lixRank dd)) : ℕ), hlt⟩ = b := by
    rw [Fin.eta]
    exact (vIndexEquiv dd).symm_apply_apply b
  rw [vLineYFlat, dite_eq_left hlt, hb]

/-- **The decomposition over the projective base, over a flat range.** -/
theorem VmatY_eq_sum_rangeY (y : baseY dd) :
    VmatY y = ∑ l ∈ Finset.range (lixRank dd), vLineYFlat dd y l := by
  rw [sum_range_of_equiv (lixRank dd) (vIndexEquiv dd) (fun b => vLineY b y)
    (vLineYFlat dd y) (vLineYFlat_apply_equiv dd y)]
  exact VmatY_eq_sum_lines y

end

end K1Injectivity.CharClass
