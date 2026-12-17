import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing two numbers by a family of pairs

Let `M` be a finite family of pairs `(X i, Y i)` with `X i` in a finite set `S` and `Y i` in a
finite set `S'`, such that no element of `S` is the first entry, and no element of `S'` the second
entry, of more than `k` pairs.  Then the difference of two numbers `m` and `m'` is bounded, in mean
square over `M`, by the deviations of a function `g` from `m` on `S` and from `m'` on `S'`, and by
the differences of `g` along the pairs.  With `m` and `m'` the means of `g` on `S` and on `S'` this
bounds the difference of the two means.

* `sum_comp_le_mul_sum`: a sum of a nonnegative function over preimages is at most `k` times its
  sum over the set.
* `card_mul_sq_sub_le`: two numbers compared by a family of pairs.
-/

set_option autoImplicit false

open Finset

namespace FiniteMarkov

variable {Ω ι : Type*} [DecidableEq Ω]

/-- If no element of `S` has more than `k` preimages under `X`, then the sum of a nonnegative
function over the preimages is at most `k` times its sum over `S`. -/
theorem sum_comp_le_mul_sum {M : Finset ι} {X : ι → Ω} {S : Finset Ω} (hX : ∀ i ∈ M, X i ∈ S)
    {k : ℕ} (hk : ∀ x ∈ S, (M.filter fun i ↦ X i = x).card ≤ k) {φ : Ω → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ i ∈ M, φ (X i) ≤ k * ∑ x ∈ S, φ x := by
  rw [← sum_fiberwise_of_maps_to hX, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  calc ∑ i ∈ M.filter (fun i ↦ X i = x), φ (X i)
      = ∑ i ∈ M.filter (fun i ↦ X i = x), φ x :=
        sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]
    _ = ((M.filter fun i ↦ X i = x).card : ℝ) * φ x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ k * φ x := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hk x hx)) (hφ x)

/-- **Two numbers compared by a family of pairs.**  The number of the pairs times `(m - m') ^ 2` is
at most `3 * k` times the sum of the squared deviations of `g` from `m` on `S` and from `m'` on
`S'`, plus `3` times the sum of the squared differences of `g` along the pairs.  Here `k` bounds
separately how often an element of `S` is a first entry and an element of `S'` a second entry. -/
theorem card_mul_sq_sub_le {M : Finset ι} {X Y : ι → Ω} {S S' : Finset Ω}
    (hX : ∀ i ∈ M, X i ∈ S) (hY : ∀ i ∈ M, Y i ∈ S') {k : ℕ}
    (hkX : ∀ x ∈ S, (M.filter fun i ↦ X i = x).card ≤ k)
    (hkY : ∀ y ∈ S', (M.filter fun i ↦ Y i = y).card ≤ k) (g : Ω → ℝ) (m m' : ℝ) :
    (M.card : ℝ) * (m - m') ^ 2 ≤ 3 * (k * ∑ x ∈ S, (g x - m) ^ 2) +
      3 * (k * ∑ y ∈ S', (g y - m') ^ 2) + 3 * ∑ i ∈ M, (g (X i) - g (Y i)) ^ 2 := by
  have h1 : ∑ i ∈ M, (g (X i) - m) ^ 2 ≤ k * ∑ x ∈ S, (g x - m) ^ 2 :=
    sum_comp_le_mul_sum hX hkX (φ := fun x ↦ (g x - m) ^ 2) fun x ↦ sq_nonneg _
  have h2 : ∑ i ∈ M, (g (Y i) - m') ^ 2 ≤ k * ∑ y ∈ S', (g y - m') ^ 2 :=
    sum_comp_le_mul_sum hY hkY (φ := fun y ↦ (g y - m') ^ 2) fun y ↦ sq_nonneg _
  have h3 : ∀ u v w : ℝ, (v - u + w) ^ 2 ≤ 3 * u ^ 2 + 3 * w ^ 2 + 3 * v ^ 2 := by
    intro u v w
    nlinarith [sq_nonneg (v + u), sq_nonneg (v - w), sq_nonneg (u + w)]
  calc (M.card : ℝ) * (m - m') ^ 2 = ∑ _i ∈ M, (m - m') ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ M, (3 * (g (X i) - m) ^ 2 + 3 * (g (Y i) - m') ^ 2 +
          3 * (g (X i) - g (Y i)) ^ 2) := by
        refine sum_le_sum fun i _ ↦ ?_
        have h := h3 (g (X i) - m) (g (X i) - g (Y i)) (g (Y i) - m')
        have e : g (X i) - g (Y i) - (g (X i) - m) + (g (Y i) - m') = m - m' := by ring
        rwa [e] at h
    _ = 3 * ∑ i ∈ M, (g (X i) - m) ^ 2 + 3 * ∑ i ∈ M, (g (Y i) - m') ^ 2 +
          3 * ∑ i ∈ M, (g (X i) - g (Y i)) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum, mul_sum]
    _ ≤ _ := by linarith

end FiniteMarkov
