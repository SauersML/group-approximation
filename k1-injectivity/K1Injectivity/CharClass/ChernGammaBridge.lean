/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ChernClasses
public import K1Injectivity.CharClass.ChernTotalRing
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.CohomologyLHRingComponent
public import K1Injectivity.CharClass.CohomologyLHRingData

/-! # The ring Chern class and the degreewise one are the same class -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory Polynomial
open K1Injectivity.CharClass.LHCast

noncomputable section

variable {X P : TopCat.{0}} {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}

/-- Reading a component in a degree written two ways. -/
theorem component_cohCast (Y : TopCat.{0}) {d d' : ℕ} (h : d = d') (z : TotalH Y) :
    TotalH.component Y d' z = cohCast h (TotalH.component Y d z) := by
  subst h
  rfl

/-- **The ring relation as a Leray–Hirsch combination.**  `ξ^r` is the combination
of the Chern polynomial's lower coefficients: that is the defining relation with
the leading term moved across, which over `F₂` costs no sign. -/
theorem chern_relation_lhFun [Nonempty X] (L : LerayHirschGraded π ξ r) :
    TotalH.of P 2 ξ ^ r
      = lhFun π r ξ
          (fun i : Fin r => (lerayHirschData_of_graded L).chernPolynomial.coeff (i : ℕ)) := by
  set D := lerayHirschData_of_graded L with hD
  let := D.algebra
  have hdeg : D.chernPolynomial.natDegree = r := by
    show (chernPoly D.powerBasis).natDegree = r
    rw [natDegree_chernPoly D.powerBasis]
    rfl
  have hz : Polynomial.aeval (TotalH.of P 2 ξ) D.chernPolynomial = 0 :=
    D.aeval_taut_chernPolynomial
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at hz
  have hlead : D.chernPolynomial.coeff r = 1 := by
    have h : (chernPoly D.powerBasis).coeff (chernPoly D.powerBasis).natDegree = 1 :=
      (chernPoly_monic D.powerBasis).coeff_natDegree
    rw [natDegree_chernPoly D.powerBasis] at h
    exact h
  have hchar : ∀ w : TotalH P, w + w = 0 := fun w => by
    rw [← two_smul (ZMod 2) w, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rw [hlead, one_smul] at hz
  have hsum : (∑ i ∈ Finset.range r,
      D.chernPolynomial.coeff i • TotalH.of P 2 ξ ^ i) = TotalH.of P 2 ξ ^ r := by
    have h2 : ((∑ i ∈ Finset.range r,
        D.chernPolynomial.coeff i • TotalH.of P 2 ξ ^ i) + TotalH.of P 2 ξ ^ r)
        + TotalH.of P 2 ξ ^ r = 0 + TotalH.of P 2 ξ ^ r := by rw [hz]
    rwa [add_assoc, hchar, add_zero, zero_add] at h2
  rw [← hsum, lhFun, Finset.sum_range fun i =>
    D.chernPolynomial.coeff i • TotalH.of P 2 ξ ^ i]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Algebra.smul_def]
  rfl

end

end LH
end CharClass
end K1Injectivity
