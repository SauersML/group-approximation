/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Energy
public import LocallyIndicableNonsofic.PickSide
public import LocallyIndicableNonsofic.DropRoom
public import LocallyIndicableNonsofic.Lipschitz

/-!
# The score of full lists, and the covariance of an average

* `sc_lip`: the score of an orthogonal list is `2 d`-Lipschitz in full lists;
* `cov_lavg`: the covariance of an average of lists is the average of the covariances.
-/

@[expose] public section

namespace LocallyIndicableNonsofic

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

section general
variable {d : ℕ} {ι μ ν τ : Type*} [Fintype ι] [Fintype μ] [Fintype ν] [Fintype τ]

/-- The score of an orthogonal list is Lipschitz in full lists. -/
theorem sc_lip {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {D E : μ → Mat d} (hD : Full D)
    (hE : Full E) : sc v a (cov D) ≤ sc v a (cov E) + 2 * d * lnorm (D - E) := by
  have h1 := score_lip (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos
    (n := (d : ℝ)) (D := colMat D) (E := colMat E)
    (by rw [fsq_col]; exact hD.sum_fsq.le) (by rw [fsq_col]; exact hE.sum_fsq.le)
  have h2 : fsq (colMat D - colMat E) = d * lnorm (D - E) ^ 2 := by
    rw [show colMat D - colMat E = colMat (D - E) from rfl, fsq_col, sum_fsq_eq, lnorm_sq]
  have h3 : 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E)) = 2 * d * lnorm (D - E) := by
    have h4 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
    calc 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E))
        = 2 * (√(d : ℝ) * √(d : ℝ)) * lnorm (D - E) := by ring
      _ = 2 * d * lnorm (D - E) := by rw [h4]
  rw [h2, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg _), h3, ← cov_eq,
    ← cov_eq] at h1
  exact h1

theorem cov_lavg (X : μ → ι → Mat d) :
    cov (lavg X) = ∑ k, (Fintype.card μ : ℝ)⁻¹ • cov (X k) := by
  rw [lavg, cov_rsmul, inv_sqrt_card_sq, cov_lcat, Finset.smul_sum]

end general

end

end LocallyIndicableNonsofic
