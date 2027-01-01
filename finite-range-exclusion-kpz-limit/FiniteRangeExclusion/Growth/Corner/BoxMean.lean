/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.BoxTail

/-!
# The corner as a walk with independent steps

The mean over the corner is a finite sum over the steps inside the box (`corner_mean_eq`).  The steps
are independent, up with probability `stepUp a` on the left of the site `0` and `stepUp b` on its
right.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth

namespace Corner

theorem corner_parity (L : ℕ) : Even ((0 : ℤ) - ((L : ℤ) + 1) - ((site L 0 : ℕ) : ℤ)) := by
  rw [site_zero, Int.even_iff]
  omega

/-- The front with the steps `σ` in the box, height `0` at the site `0`, and alternating steps
outside. -/
def cornerFront (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) : Front :=
  toFront L (ofSteps ((L : ℤ) + 1) 0 (site L 0) (corner_parity L) σ)

theorem cornerFront_apply (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) {x : ℤ}
    (h1 : -((L : ℤ) + 1) ≤ x) (h2 : x ≤ (L : ℤ) + 1) :
    cornerFront L σ x = walk σ (site L x) - walk σ (site L 0) := by
  rw [cornerFront, toFront_inside _ h1 h2, ofSteps_val, zero_add]

theorem cornerFront_zero (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) : cornerFront L σ 0 = 0 := by
  rw [cornerFront_apply L σ (by omega) (by omega), sub_self]

theorem tidy_cornerFront (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    Tidy (L + 1) (cornerFront L σ) :=
  tidy_toFront L _

theorem sgn_injective : Function.Injective sgn := by
  intro s t h
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem toFront_injective (L : ℕ) : Function.Injective (toFront L) := fun _ _ h ↦
  (boxEquiv L).symm.injective (Subtype.ext h)

theorem cornerFront_injective (L : ℕ) : Function.Injective (cornerFront L) := by
  intro σ τ h
  have h1 := toFront_injective L h
  funext j
  refine sgn_injective ?_
  rw [← ofSteps_inc 0 (site L 0) (corner_parity L) σ j,
    ← ofSteps_inc 0 (site L 0) (corner_parity L) τ j, h1]

theorem exists_cornerFront (L : ℕ) {h : Front} (ht : Tidy (L + 1) h) (h0 : h 0 = 0) :
    ∃ σ, cornerFront L σ = h := by
  have e1 : toFront L (ofFront L h) = h :=
    congrArg Subtype.val ((boxEquiv L).left_inv ⟨h, ht⟩)
  have e2 : (ofFront L h).val (site L 0) = 0 := by
    rw [← toFront_inside (ofFront L h) (by omega) (by omega), e1, h0]
  have e3 : ofSteps ((L : ℤ) + 1) 0 (site L 0) (corner_parity L)
      (fun j ↦ decide ((ofFront L h).inc j = 1)) = ofFront L h :=
    congrArg Subtype.val ((stepsEquiv ((L : ℤ) + 1) 0 (site L 0) (corner_parity L)).left_inv
      ⟨ofFront L h, e2⟩)
  exact ⟨fun j ↦ decide ((ofFront L h).inc j = 1), (congrArg (toFront L) e3).trans e1⟩

theorem slice_eq_prod (n : ℕ) (a b : ℝ) (y : Fin (n + 2)) :
    slice n a b y = ∏ j : Fin (n + 1), 2 * Real.cosh (slope a b y j) := by
  rw [slice, ← prod_lt (m := n + 1) (Nat.le_of_lt_succ y.isLt)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [slope]
  split_ifs <;> rfl

theorem stepUp_mul_sgn (c : ℝ) (s : Bool) :
    stepUp (c * sgn s) = Real.exp (c * sgn s) / (2 * Real.cosh c) := by
  have e : Real.cosh (c * sgn s) = Real.cosh c := by
    cases s
    · have e1 : c * ((sgn false : ℤ) : ℝ) = -c := by
        rw [sgn, if_neg (by decide)]
        push_cast
        ring
      rw [e1, Real.cosh_neg]
    · have e1 : c * ((sgn true : ℤ) : ℝ) = c := by
        rw [sgn, if_pos rfl]
        push_cast
        ring
      rw [e1]
  rw [stepUp, e]

/-- The weight of a corner front is the probability of its steps. -/
theorem boxWeight_cornerFront (L : ℕ) (a b : ℝ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    boxWeight (L + 1) a b (cornerFront L σ) =
      ∏ j : Fin (2 * L + 1 + 1), stepUp (slope a b (site L 0) j * sgn (σ j)) := by
  have e : (ofSteps ((L : ℤ) + 1) 0 (site L 0) (corner_parity L) σ).val (site L 0) = 0 := by
    rw [ofSteps_val, zero_add, sub_self]
  rw [cornerFront, boxWeight_toFront, weight_eq a b _ (site L 0), e, Int.cast_zero, mul_zero,
    Real.exp_zero, one_mul, slice_eq_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ofSteps_inc, stepUp_mul_sgn]

/-- **The mean over the corner is a finite sum over the steps in the box.** -/
theorem corner_mean_eq (L : ℕ) (a b : ℝ) (f : Front → ℝ) : cornerMean (L + 1) a b f =
    ∑ σ : Fin (2 * L + 1 + 1) → Bool,
      (∏ j : Fin (2 * L + 1 + 1), stepUp (slope a b (site L 0) j * sgn (σ j))) *
        f (cornerFront L σ) := by
  have supp : Function.support (fun h : Front ↦
      if h 0 = 0 then boxWeight (L + 1) a b h * f h else 0) ⊆ Set.range (cornerFront L) := by
    intro h hh
    rw [Function.mem_support] at hh
    have h0 : h 0 = 0 := by
      by_contra h0
      exact hh (if_neg h0)
    have ht : Tidy (L + 1) h := by
      by_contra ht
      refine hh ?_
      rw [if_pos h0, boxWeight, if_neg ht, zero_mul]
    exact exists_cornerFront L ht h0
  have h1 := (cornerFront_injective L).tsum_eq supp
  rw [cornerMean, ← h1, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [if_pos (cornerFront_zero L σ), boxWeight_cornerFront]

end Corner

end FiniteRangeExclusion.Growth
