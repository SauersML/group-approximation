/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Comparing two means by redrawing (P7, DESIGN section 11)

Finite sets with nonnegative masses.  A map `φ` of one set into another which does not raise the
normalized masses by more than the factor `A` compares the two means of a function.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset

variable {ι : Type*} [DecidableEq ι] (m g : ι → ℝ)

/-- The mean of `g` under the masses `m` on `K`. -/
noncomputable def massMean (K : Finset ι) : ℝ := (∑ x ∈ K, m x * g x) / ∑ x ∈ K, m x

/-- The mean of `(g - c)²`. -/
noncomputable def massSq (K : Finset ι) (c : ℝ) : ℝ :=
  (∑ x ∈ K, m x * (g x - c) ^ 2) / ∑ x ∈ K, m x

/-- The square around `c` is the variance plus the square of the difference of the means. -/
theorem massSq_eq (K : Finset ι) (pos : 0 < ∑ x ∈ K, m x) (c : ℝ) :
    massSq m g K c = massSq m g K (massMean m g K) + (massMean m g K - c) ^ 2 := by
  have e : ∀ c : ℝ, ∑ x ∈ K, m x * (g x - c) ^ 2 =
      (∑ x ∈ K, m x * g x ^ 2) - 2 * c * (∑ x ∈ K, m x * g x) + c ^ 2 * ∑ x ∈ K, m x := by
    intro c
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ x ∈ K, m x := ⟨_, rfl⟩
  have Z0 : Z ≠ 0 := by
    rw [hZ]
    exact pos.ne'
  unfold massSq massMean
  rw [e, e, ← hZ]
  field_simp
  ring

/-- The mean is the best constant. -/
theorem massSq_mean_le (K : Finset ι) (pos : 0 < ∑ x ∈ K, m x) (c : ℝ) :
    massSq m g K (massMean m g K) ≤ massSq m g K c := by
  rw [massSq_eq m g K pos c]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The redraw lemma.** -/
theorem sq_massMean_sub_le (K K₀ : Finset ι) (φ : ι → ι) (maps : ∀ x ∈ K, φ x ∈ K₀)
    (m0 : ∀ x ∈ K, 0 ≤ m x) (pos : 0 < ∑ x ∈ K, m x) (pos₀ : 0 < ∑ x ∈ K₀, m x) {A : ℝ}
    (dens : ∀ y ∈ K₀, (∑ x ∈ K.filter (fun x ↦ φ x = y), m x) * (∑ x ∈ K₀, m x) ≤
      A * m y * ∑ x ∈ K, m x) :
    (massMean m g K - massMean m g K₀) ^ 2 ≤
      2 * ((∑ x ∈ K, m x * (g x - g (φ x)) ^ 2) / ∑ x ∈ K, m x) +
        2 * A * massSq m g K₀ (massMean m g K₀) := by
  obtain ⟨c, hc⟩ : ∃ c, c = massMean m g K₀ := ⟨_, rfl⟩
  rw [← hc]
  have nn : 0 ≤ massSq m g K (massMean m g K) :=
    div_nonneg (sum_nonneg fun x hx ↦ mul_nonneg (m0 x hx) (sq_nonneg _)) pos.le
  have one : (massMean m g K - c) ^ 2 ≤ massSq m g K c := by
    rw [massSq_eq m g K pos c]
    exact le_add_of_nonneg_left nn
  have two : ∑ x ∈ K, m x * (g x - c) ^ 2 ≤
      2 * (∑ x ∈ K, m x * (g x - g (φ x)) ^ 2) + 2 * ∑ x ∈ K, m x * (g (φ x) - c) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    have sq : (g x - c) ^ 2 ≤ 2 * (g x - g (φ x)) ^ 2 + 2 * (g (φ x) - c) ^ 2 := by
      nlinarith [sq_nonneg (g x - g (φ x) - (g (φ x) - c))]
    have := mul_le_mul_of_nonneg_left sq (m0 x hx)
    linarith
  have fibre : (∑ x ∈ K, m x * (g (φ x) - c) ^ 2) =
      ∑ y ∈ K₀, (∑ x ∈ K.filter (fun x ↦ φ x = y), m x) * (g y - c) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [(mem_filter.1 hx).2]
  have three : (∑ x ∈ K, m x * (g (φ x) - c) ^ 2) / (∑ x ∈ K, m x) ≤
      A * massSq m g K₀ c := by
    unfold massSq
    have sum : (∑ x ∈ K, m x * (g (φ x) - c) ^ 2) * (∑ x ∈ K₀, m x) ≤
        A * (∑ y ∈ K₀, m y * (g y - c) ^ 2) * ∑ x ∈ K, m x := by
      rw [fibre, sum_mul, mul_sum (s := K₀) (a := A), sum_mul]
      refine sum_le_sum fun y hy ↦ ?_
      have := mul_le_mul_of_nonneg_right (dens y hy) (sq_nonneg (g y - c))
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ pos pos₀]
    exact sum
  refine one.trans ?_
  unfold massSq at three ⊢
  have four := div_le_div_of_nonneg_right two pos.le
  rw [add_div, mul_div_assoc, mul_div_assoc] at four
  linarith

end ColdIsing.Stepped
