/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernClasses
public import K1Injectivity.CharClass.CohomologyLHDegreewise
public import K1Injectivity.CharClass.SqDataInstance

/-! # Two pieces of the bridge from degreewise to ring-level Leray–Hirsch -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

namespace LHCast

open LH

variable {X P : TopCat.{0}}

/-! ## 1. Powers of the generator -/

/-- **The `i`-th power of the degree-two generator is the cup power**, concentrated
in degree `2i`.  Proved by induction, with the successor degree written as
`2 * j + 2` so that `TotalH.of_mul` can see the summand boundary. -/
theorem totalH_of_pow (ξ : Hmod2 P 2) :
    ∀ i : ℕ, TotalH.of P 2 ξ ^ i = TotalH.of P (2 * i) (cupPowE ξ i) := by
  intro i
  induction i with
  | zero => rw [pow_zero, cupPowE_zero, TotalH.of_one]
  | succ j ih =>
    show TotalH.of P 2 ξ ^ (j + 1) = TotalH.of P (2 * j + 2) (cupPowE ξ (j + 1))
    rw [pow_succ, ih, cupPowE_succ, TotalH.of_mul]

/-! ## 2. The two ranges of summation -/

theorem lhDomainCard_le (r n : ℕ) : lhDomainCard r n ≤ r := by
  unfold lhDomainCard
  omega

/-- **The ring-level range and the degreewise range agree.**  The terms the
degreewise sum omits are those with `2i > n`, where `lhTerm` is zero by its own
definition, so nothing is lost. -/
theorem sum_lhTerm_truncate (π : P ⟶ X) (ξ : Hmod2 P 2) (r n : ℕ)
    (f : (i : ℕ) → Hmod2 X (n - 2 * i)) :
    ∑ i : Fin r, lhTerm π ξ n (i : ℕ) (f (i : ℕ))
      = ∑ i : Fin (lhDomainCard r n), lhTerm π ξ n (i : ℕ) (f (i : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => lhTerm π ξ n i (f i)) r,
    Fin.sum_univ_eq_sum_range (fun i => lhTerm π ξ n i (f i)) (lhDomainCard r n)]
  refine (Finset.sum_subset (fun x hx => ?_) ?_).symm
  · simp only [Finset.mem_range] at hx ⊢
    exact lt_of_lt_of_le hx (lhDomainCard_le r n)
  intro i hi hni
  simp only [Finset.mem_range] at hi hni
  refine lhTerm_of_gt π ξ ?_ (f i)
  unfold lhDomainCard at hni
  omega

end LHCast

end

end K1Injectivity.CharClass
