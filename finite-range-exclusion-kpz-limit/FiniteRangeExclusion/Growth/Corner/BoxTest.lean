/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.BoxTail

/-!
# Corners in a box: the mass of a test function

A test function of at most `Q` heights is at most the sum over its sites of the indicators that the
front is high there, and its distance from `1` is at most the sum of the indicators that it is low
there.  The exponential tails of the weights and the speed `1/2` give a bound for the mass that is a
constant times the unit of height (`test_mass`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

namespace Corner

/-! ### Rules for `boxMass` -/

theorem boxMass_mono {N : ℕ} {a b : ℝ} {f g : Front → ℝ} (h : ∀ x, f x ≤ g x) :
    boxMass N a b f ≤ boxMass N a b g :=
  ENNReal.tsum_le_tsum fun x ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h x) (boxWeight_nonneg N a b x))

theorem boxMass_add_le (N : ℕ) (a b : ℝ) (f g : Front → ℝ) :
    boxMass N a b (fun h ↦ f h + g h) ≤ boxMass N a b f + boxMass N a b g := by
  rw [boxMass, boxMass, boxMass, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun h ↦ ?_
  rw [mul_add]
  exact ENNReal.ofReal_add_le

theorem boxMass_sum_le {N : ℕ} {a b : ℝ} (A : Finset ℤ) (f : ℤ → Front → ℝ) (c : ℝ≥0∞)
    (h : ∀ x ∈ A, boxMass N a b (f x) ≤ c) :
    boxMass N a b (fun g ↦ ∑ x ∈ A, f x g) ≤ (A.card : ℝ≥0∞) * c := by
  induction A using Finset.induction_on with
  | empty =>
    simp [boxMass]
  | insert x A hx ih =>
    have h1 := ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)
    have h2 := h x (Finset.mem_insert_self x A)
    have e : (fun g ↦ ∑ y ∈ insert x A, f y g) = fun g ↦ f x g + ∑ y ∈ A, f y g :=
      funext fun g ↦ Finset.sum_insert hx
    rw [e, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((A.card : ℝ≥0∞) * c)]
    exact (boxMass_add_le N a b _ _).trans (add_le_add h2 h1)

/-! ### Test functions -/

theorem test_le_sum {A : Finset ℤ} {z K : ℝ} {F : Front → ℝ} (hF : IsTest A z K F) (h : Front) :
    F h ≤ ∑ x ∈ A, if z - K ≤ (h x : ℝ) then (1 : ℝ) else 0 := by
  have h0 : ∀ x ∈ A, (0 : ℝ) ≤ if z - K ≤ (h x : ℝ) then (1 : ℝ) else 0 := by
    intro x _
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  by_cases hx : ∃ x ∈ A, z - K ≤ (h x : ℝ)
  · obtain ⟨x, hA, hx⟩ := hx
    calc F h ≤ 1 := hF.le_one h
      _ = if z - K ≤ (h x : ℝ) then (1 : ℝ) else 0 := (if_pos hx).symm
      _ ≤ ∑ x ∈ A, if z - K ≤ (h x : ℝ) then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun x ↦ if z - K ≤ (h x : ℝ) then (1 : ℝ) else 0) h0 hA
  · rw [hF.zero h fun x hA ↦ (not_le.1 fun h1 ↦ hx ⟨x, hA, h1⟩).le]
    exact Finset.sum_nonneg h0

theorem one_sub_test_le_sum {A : Finset ℤ} {z K : ℝ} {F : Front → ℝ} (hF : IsTest A z K F)
    (h : Front) : 1 - F h ≤ ∑ x ∈ A, if (h x : ℝ) ≤ z + K then (1 : ℝ) else 0 := by
  have h0 : ∀ x ∈ A, (0 : ℝ) ≤ if (h x : ℝ) ≤ z + K then (1 : ℝ) else 0 := by
    intro x _
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  by_cases hx : ∃ x ∈ A, (h x : ℝ) ≤ z + K
  · obtain ⟨x, hA, hx⟩ := hx
    calc 1 - F h ≤ 1 := sub_le_self 1 (hF.nonneg h)
      _ = if (h x : ℝ) ≤ z + K then (1 : ℝ) else 0 := (if_pos hx).symm
      _ ≤ ∑ x ∈ A, if (h x : ℝ) ≤ z + K then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun x ↦ if (h x : ℝ) ≤ z + K then (1 : ℝ) else 0) h0 hA
  · rw [hF.one h fun x hA ↦ (not_le.1 fun h1 ↦ hx ⟨x, hA, h1⟩).le, sub_self]
    exact Finset.sum_nonneg h0

/-! ### The scale of growth -/

/-- The factor from the distance of a site to `0`. -/
theorem site_factor_le {a b Q ρ x : ℝ} (hρ : 0 < ρ) (hx : |x| ≤ Q * ρ ^ 2) :
    Real.exp (|x| * ((a / ρ) ^ 2 + (b / ρ) ^ 2) / 2) ≤ Real.exp (Q * (a ^ 2 + b ^ 2) / 2) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : 0 ≤ (a / ρ) ^ 2 + (b / ρ) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_right hx h1
  have h3 : Q * ρ ^ 2 * ((a / ρ) ^ 2 + (b / ρ) ^ 2) = Q * (a ^ 2 + b ^ 2) := by
    rw [div_pow, div_pow, ← add_div, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [h3] at h2
  linarith

/-- The constant in `test_mass`. -/
noncomputable def testBound (δ Q X Y : ℝ) : ℝ :=
  Q * (1 + 1 / (2 * δ)) * Real.exp X * Real.exp Y

theorem scaled_bound {δ Q ρ X Y g e n : ℝ} (hδ : 0 < δ) (hρ : 1 ≤ ρ) (hn : 0 ≤ n)
    (hnQ : n ≤ Q) (h : g + e ≤ X) :
    Real.exp g * (n * ((1 + 1 / (2 * (δ / ρ))) * Real.exp e * Real.exp Y)) ≤
      testBound δ Q X Y * ρ := by
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  have h1 : 1 + 1 / (2 * (δ / ρ)) ≤ (1 + 1 / (2 * δ)) * ρ := by
    have e1 : 1 / (2 * (δ / ρ)) = 1 / (2 * δ) * ρ := by
      rw [← mul_div_assoc, one_div_div]
      ring
    rw [e1, add_mul, one_mul]
    linarith
  have h2 : Real.exp g * Real.exp e ≤ Real.exp X := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 h
  have hQ : 0 ≤ Q := hn.trans hnQ
  calc Real.exp g * (n * ((1 + 1 / (2 * (δ / ρ))) * Real.exp e * Real.exp Y)) =
        n * (1 + 1 / (2 * (δ / ρ))) * (Real.exp g * Real.exp e) * Real.exp Y := by ring
    _ ≤ Q * ((1 + 1 / (2 * δ)) * ρ) * Real.exp X * Real.exp Y := by gcongr
    _ = testBound δ Q X Y * ρ := by
        rw [testBound]
        ring

theorem test_mass : TestMass := by
  intro a b Q S hab hQ hS
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  refine ⟨testBound |a - b| Q (S * (|a| ^ 3 + |b| ^ 3) / 4 + |a - b| * Q)
    (Q * (a ^ 2 + b ^ 2) / 2), ?_, ?_⟩
  · rw [testBound]
    positivity
  intro ρ s N A F hρ hs hsS hN hA hAx hF
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  have hN0 : 0 < N := by
    have h1 : (1 : ℝ) ≤ Q * ρ ^ 2 := one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hρ)
    exact_mod_cast (one_pos.trans_le (h1.trans hN))
  have grow := (abs_le.1 (growth_le a b S ρ s hρ hs hsS)).2
  have inside : ∀ x ∈ A, |x| ≤ (N : ℤ) := by
    intro x hx
    have h1 : |(x : ℝ)| ≤ N := (hAx x hx).trans hN
    exact_mod_cast h1
  rcases lt_or_gt_of_ne hab with h | h
  · -- the slope is smaller on the left: low fronts have a finite mass
    have hδ : 0 < b - a := sub_pos.2 h
    have hδ' : a / ρ < b / ρ := div_lt_div_of_pos_right h hρ'
    have e0 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos hδ]
    have m := boxMass_sum_le (N := N) (a := a / ρ) (b := b / ρ) A
      (fun x h ↦ if (h x : ℝ) ≤ s / 2 + Q * ρ then (1 : ℝ) else 0)
      (ENNReal.ofReal ((1 + 1 / (2 * ((b - a) / ρ))) *
        Real.exp ((b - a) / ρ * (s / 2 + Q * ρ)) * Real.exp (Q * (a ^ 2 + b ^ 2) / 2))) (by
        intro x hx
        refine ((box_tail N (a / ρ) (b / ρ) (s / 2 + Q * ρ) x hN0 (inside x hx)).2 hδ').trans ?_
        rw [← sub_div]
        have p1 : 0 < (b - a) / ρ := by positivity
        refine ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (site_factor_le hρ' (hAx x hx)) ?_)
        positivity)
    have m1 : boxMass N (a / ρ) (b / ρ) (side (a / ρ) (b / ρ) F) ≤ _ :=
      (boxMass_mono fun g ↦ by
        rw [side, if_neg (not_lt.2 hδ'.le)]
        exact one_sub_test_le_sum hF g).trans m
    refine (mul_le_mul' le_rfl m1).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, e0]
    refine ENNReal.ofReal_le_ofReal (scaled_bound hδ hρ (Nat.cast_nonneg _) hA ?_)
    have e2 : (b - a) / ρ * (Q * ρ) = (b - a) * Q := by
      rw [mul_comm Q ρ, ← mul_assoc, div_mul_cancel₀ _ hρ'.ne']
    have e1 : (b - a) / ρ * (s / 2 + Q * ρ) = -((a - b) / ρ * (s / 2)) + (b - a) * Q := by
      linear_combination e2
    rw [e1, cornerRate]
    linarith
  · -- the slope is larger on the left: high fronts have a finite mass
    have hδ : 0 < a - b := sub_pos.2 h
    have hδ' : b / ρ < a / ρ := div_lt_div_of_pos_right h hρ'
    have e0 : |a - b| = a - b := abs_of_pos hδ
    have m := boxMass_sum_le (N := N) (a := a / ρ) (b := b / ρ) A
      (fun x h ↦ if s / 2 - Q * ρ ≤ (h x : ℝ) then (1 : ℝ) else 0)
      (ENNReal.ofReal ((1 + 1 / (2 * ((a - b) / ρ))) *
        Real.exp (-((a - b) / ρ) * (s / 2 - Q * ρ)) * Real.exp (Q * (a ^ 2 + b ^ 2) / 2))) (by
        intro x hx
        refine ((box_tail N (a / ρ) (b / ρ) (s / 2 - Q * ρ) x hN0 (inside x hx)).1 hδ').trans ?_
        rw [← sub_div]
        have p1 : 0 < (a - b) / ρ := by positivity
        refine ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (site_factor_le hρ' (hAx x hx)) ?_)
        positivity)
    have m1 : boxMass N (a / ρ) (b / ρ) (side (a / ρ) (b / ρ) F) ≤ _ :=
      (boxMass_mono fun g ↦ by
        rw [side, if_pos hδ']
        exact test_le_sum hF g).trans m
    refine (mul_le_mul' le_rfl m1).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, e0]
    refine ENNReal.ofReal_le_ofReal (scaled_bound hδ hρ (Nat.cast_nonneg _) hA ?_)
    have e2 : (a - b) / ρ * (Q * ρ) = (a - b) * Q := by
      rw [mul_comm Q ρ, ← mul_assoc, div_mul_cancel₀ _ hρ'.ne']
    have e1 : -((a - b) / ρ) * (s / 2 - Q * ρ) = -((a - b) / ρ * (s / 2)) + (a - b) * Q := by
      linear_combination e2
    rw [e1, cornerRate]
    linarith

end Corner

end FiniteRangeExclusion.Growth
