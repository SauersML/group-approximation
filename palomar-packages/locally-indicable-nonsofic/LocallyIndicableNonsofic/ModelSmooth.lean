/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Transfer
public import LocallyIndicableNonsofic.Smooth

/-!
# Two facts about lists and averages

* `lnorm_lcat_le`: the norm of several lists together is at most the sum of their norms;
* `IsAvg.uavg`, `IsAvg.pow`: averages and powers of averages of group elements are averages of group elements.
-/

@[expose] public section

open Filter Matrix
open scoped Matrix ComplexOrder

namespace LocallyIndicableNonsofic

set_option linter.unusedSectionVars false

noncomputable section

theorem lnorm_lcat_le {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (X : κ → ι → Mat d) :
    lnorm (lcat X) ≤ ∑ k, lnorm (X k) := by
  classical
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => lnorm_nonneg _, ?_⟩
  rw [lsq_lcat]
  simp only [← lnorm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => lnorm_nonneg _

theorem lnorm_lcat_unit {d : ℕ} {ι : Type*} [Fintype ι] (X : ι → Mat d) : lnorm (lcat fun _ : Unit => X) = lnorm X := by
  rw [lnorm, lsq_lcat]; simp [lnorm]

variable {G : Type} [Group G]

theorem IsAvg.uavg {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} (h : ∀ k, IsAvg (f k)) : IsAvg (uavg f) :=
  IsAvg.avg h
theorem IsAvg.pow {a : MonoidAlgebra ℝ G} (h : IsAvg a) (k : ℕ) : IsAvg (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsAvg.single 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

end

end LocallyIndicableNonsofic
