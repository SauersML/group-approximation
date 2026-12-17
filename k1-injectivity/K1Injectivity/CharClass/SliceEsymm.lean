/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ParityEvenSlice
public import K1Injectivity.CharClass.WuSymmetric

/-! # The slice polynomial's coefficients are elementary symmetric functions -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open Polynomial

noncomputable section

variable {A σ : Type*} [CommRing A] [DecidableEq σ]

/-- **Reciprocal Vieta.**  The `a`-th coefficient of `∏_{l ∈ s} (1 + y_l X)` is the
`a`-th elementary symmetric function of the `y_l` over `s`. -/
theorem coeff_prod_one_add_C_mul_X (s : Finset σ) (y : σ → A) :
    ∀ a : ℕ, (∏ l ∈ s, (1 + Polynomial.C (y l) * Polynomial.X)).coeff a = esymmOn s y a := by
  induction s using Finset.induction_on with
  | empty =>
      intro a
      cases a with
      | zero => rw [Finset.prod_empty, Polynomial.coeff_one_zero, esymmOn_zero]
      | succ a =>
          rw [Finset.prod_empty, esymmOn_empty_of_pos y (Nat.succ_pos a),
            Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero a)]
  | @insert w s hw ih =>
      intro a
      rw [Finset.prod_insert hw, esymmOn_insert hw, add_mul, one_mul,
        Polynomial.coeff_add, ih a]
      congr 1
      rw [mul_assoc, Polynomial.coeff_C_mul]
      congr 1
      cases a with
      | zero =>
          rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
            esymmShift_zero]
      | succ a => rw [Polynomial.coeff_X_mul, ih a, esymmShift_succ]

end

end K1Injectivity.CharClass
