/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EverySpectralRadius.Second
public import Mathlib

/-!
# The radius of a walk on a free product

`cert` and `converse_weights` together give a formula for the radius of a walk on a free product in
terms of the return series of the walks on the two factors.
-/

@[expose] public section

set_option autoImplicit false

open EverySpectralRadius.FreeProduct

namespace EverySpectralRadius

variable {M : Bool → Type*} [∀ i, Group (M i)] {α : Bool → ℝ} (hα : ∀ i, 0 < α i)
  (hs : α false + α true = 1)

/-- **The radius of a walk on a free product.** In each step the walk chooses the factor `i` with
probability `α i` and then makes a step of a symmetric walk `L i`, whose return series is
`U i w = ∑ p_n wⁿ`. Its radius is the greatest lower bound of the numbers `lam` for which there are
points `w false, w true > 0`, at which the two return series converge, with
`α i / w i + α j * (1 - 1 / U j (w j)) / w j ≤ lam` for both `i`, where `j` is the other index. -/
theorem isGLB_of_isRad_mix {L : ∀ i, Law (M i)} (hL : ∀ i, (L i).Symm) {r : ℝ}
    (hr : IsRad (mix L α hα hs) r) :
    IsGLB {lam : ℝ | ∃ w : Bool → ℝ, (∀ i, 0 < w i) ∧
      (∀ i, Summable fun k => (L i).prob k 1 * w i ^ k) ∧
      ∀ i, α i / w i + α (!i) * ((1 - 1 / gf (L (!i)) (w (!i))) / w (!i)) ≤ lam} r := by
  constructor
  · rintro lam ⟨w, hw, hsum, hl⟩
    have h1 : Bdd (mix L α hα hs) lam :=
      cert hα hs L hw (fun i => summable_at (hL i) (hw i) (hsum i)) hl
    have h2 := h1 1
    rw [pow_one] at h2
    exact hr.le lam ((Law.prob_nonneg _ 1 1).trans h2) h1
  · intro c hc
    refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
    have hq0 : 0 < q := hr.nonneg.trans_lt hq
    have hz : 0 < 1 / q := one_div_pos.2 hq0
    obtain ⟨w, h1, h2, -, -, i1, i2⟩ := converse_weights hα hs L hz
      (hr.bdd.summable hr.nonneg hz.le (by rw [mul_one_div, div_lt_one hq0]; exact hq))
    refine hc ⟨w, fun i => (mul_pos (hα i) hz).trans_le (h1 i), h2, fun i => ?_⟩
    cases i with
    | false => exact (i1.trans (one_div_one_div q)).le
    | true => exact (i2.trans (one_div_one_div q)).le

end EverySpectralRadius
