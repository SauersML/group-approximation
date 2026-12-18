/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Sums over the whole numbers far from a point

Elementary bounds that are used for the sums over the bonds.

* `sum_le_of_two_sides`: if `f y` is at most `G` divided by the power `m + 2` of the distance of `y`
  from a point, so at least by the square, and all these distances are at least `ℓ`, where `1 ≤ ℓ`,
  then the sum of `f` is at most `4 * G / ℓ ^ (m + 1)`.  The points for the numbers on the right and
  for those on the left can be different.
* `card_le_of_between`: how many whole numbers lie between two real numbers.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

theorem inv_sq_le_sub {a : ℝ} (ha : 1 ≤ a) : 1 / a ^ 2 ≤ 1 / (a - 1 / 2) - 1 / (a + 1 / 2) := by
  have h1 : 0 < a - 1 / 2 := by linarith
  have h2 : 0 < a + 1 / 2 := by linarith
  have h3 : 1 / (a - 1 / 2) - 1 / (a + 1 / 2) = 1 / ((a - 1 / 2) * (a + 1 / 2)) := by
    rw [div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    ring
  rw [h3]
  refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
  nlinarith

/-- The squares of the inverse distances, for whole numbers on the right of `θ + ℓ`. -/
theorem sum_inv_sq_le {θ ℓ : ℝ} (hℓ : 1 ≤ ℓ) (A : Finset ℤ) :
    (∀ y ∈ A, ℓ ≤ y - θ) → ∀ b : ℤ, (∀ y ∈ A, y < b) → ℓ ≤ b - θ →
      ∑ y ∈ A, 1 / ((y : ℝ) - θ) ^ 2 ≤ 1 / (ℓ - 1 / 2) - 1 / (b - θ - 1 / 2) := by
  induction A using Finset.induction_on_max with
  | empty =>
    intro _ b _ hb
    rw [Finset.sum_empty, sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  | insert a A ha ih =>
    intro h1 b h2 _
    have h3 : a ∉ A := fun h ↦ lt_irrefl a (ha a h)
    have h4 : ℓ ≤ a - θ := h1 a (Finset.mem_insert_self a A)
    have h5 := ih (fun y hy ↦ h1 y (Finset.mem_insert_of_mem hy)) a ha h4
    have h6 : a < b := h2 a (Finset.mem_insert_self a A)
    have h7 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h6
    have h8 := inv_sq_le_sub (hℓ.trans h4)
    have h9 : 1 / ((b : ℝ) - θ - 1 / 2) ≤ 1 / ((a : ℝ) - θ + 1 / 2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [Finset.sum_insert h3]
    linarith

theorem sum_le_of_right {A : Finset ℤ} {f : ℤ → ℝ} {θ ℓ G : ℝ} (hℓ : 1 ≤ ℓ) (hG : 0 ≤ G) (m : ℕ)
    (h : ∀ y ∈ A, ℓ ≤ y - θ ∧ f y * (y - θ) ^ (m + 2) ≤ G) :
    ∑ y ∈ A, f y ≤ 2 * G / ℓ ^ (m + 1) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have h1 : ∀ y ∈ A, f y ≤ G / ℓ ^ m * (1 / ((y : ℝ) - θ) ^ 2) := by
    intro y hy
    obtain ⟨h2, h3⟩ := h y hy
    have h4 : 0 < (y : ℝ) - θ := hℓ0.trans_le h2
    have h5 : f y ≤ G / ((y : ℝ) - θ) ^ (m + 2) := (le_div_iff₀ (pow_pos h4 _)).2 h3
    have h6 : ℓ ^ m * ((y : ℝ) - θ) ^ 2 ≤ ((y : ℝ) - θ) ^ (m + 2) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ0.le h2 m) (pow_nonneg h4.le 2)
    have h7 := div_le_div_of_nonneg_left hG (mul_pos (pow_pos hℓ0 m) (pow_pos h4 2)) h6
    refine h5.trans (h7.trans (le_of_eq ?_))
    rw [div_mul_div_comm, mul_one]
  have h2 : ∑ y ∈ A, 1 / ((y : ℝ) - θ) ^ 2 ≤ 2 / ℓ := by
    -- a whole number above all of `A`
    obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ y ∈ A, y < b := by
      obtain ⟨b, hb⟩ := A.bddAbove
      exact ⟨b + 1, fun y hy ↦ Int.lt_add_one_of_le (hb (Finset.mem_coe.2 hy))⟩
    obtain ⟨c, hc⟩ := exists_int_gt (θ + ℓ)
    have h3 := sum_inv_sq_le hℓ A (fun y hy ↦ (h y hy).1) (max b c)
      (fun y hy ↦ (hb y hy).trans_le (le_max_left b c)) (by
        have h4 : (c : ℝ) ≤ ((max b c : ℤ) : ℝ) := Int.cast_le.2 (le_max_right b c)
        linarith)
    have h4 : (c : ℝ) ≤ ((max b c : ℤ) : ℝ) := Int.cast_le.2 (le_max_right b c)
    have h5 : 0 ≤ 1 / (((max b c : ℤ) : ℝ) - θ - 1 / 2) := by
      refine div_nonneg zero_le_one ?_
      linarith
    have h6 : 1 / (ℓ - 1 / 2) ≤ 2 / ℓ := by
      rw [div_le_div_iff₀ (by linarith) hℓ0]
      linarith
    linarith
  have h3 : 0 ≤ G / ℓ ^ m := div_nonneg hG (pow_nonneg hℓ0.le m)
  calc ∑ y ∈ A, f y ≤ ∑ y ∈ A, G / ℓ ^ m * (1 / ((y : ℝ) - θ) ^ 2) := Finset.sum_le_sum h1
    _ = G / ℓ ^ m * ∑ y ∈ A, 1 / ((y : ℝ) - θ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ G / ℓ ^ m * (2 / ℓ) := mul_le_mul_of_nonneg_left h2 h3
    _ = 2 * G / ℓ ^ (m + 1) := by
      rw [div_mul_div_comm, pow_succ, mul_comm G 2]

theorem sum_le_of_left {A : Finset ℤ} {f : ℤ → ℝ} {θ ℓ G : ℝ} (hℓ : 1 ≤ ℓ) (hG : 0 ≤ G) (m : ℕ)
    (h : ∀ y ∈ A, ℓ ≤ θ - y ∧ f y * (θ - y) ^ (m + 2) ≤ G) :
    ∑ y ∈ A, f y ≤ 2 * G / ℓ ^ (m + 1) := by
  have h1 : ∑ y ∈ A.image (fun y : ℤ ↦ -y), f (-y) = ∑ y ∈ A, f y := by
    rw [Finset.sum_image fun a _ b _ hab ↦ neg_injective hab]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [neg_neg]
  rw [← h1]
  refine sum_le_of_right (θ := -θ) hℓ hG m fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have h2 : ((-x : ℤ) : ℝ) - -θ = θ - x := by
    push_cast
    ring
  rw [h2, neg_neg]
  exact h x hx

/-- **Sums far from a point.** -/
theorem sum_le_of_two_sides {A : Finset ℤ} {f : ℤ → ℝ} {θ θ' ℓ G : ℝ} (hℓ : 1 ≤ ℓ) (hG : 0 ≤ G)
    (m : ℕ) (h : ∀ y ∈ A, (ℓ ≤ y - θ ∧ f y * (y - θ) ^ (m + 2) ≤ G) ∨
      (ℓ ≤ θ' - y ∧ f y * (θ' - y) ^ (m + 2) ≤ G)) :
    ∑ y ∈ A, f y ≤ 4 * G / ℓ ^ (m + 1) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : ℤ → Prop, P = fun y : ℤ ↦
      ℓ ≤ (y : ℝ) - θ ∧ f y * ((y : ℝ) - θ) ^ (m + 2) ≤ G := ⟨_, rfl⟩
  have h1 := sum_le_of_right (A := A.filter P) (f := f) (θ := θ) hℓ hG m fun y hy ↦ by
    have h2 := (Finset.mem_filter.1 hy).2
    rwa [hP] at h2
  have h2 := sum_le_of_left (A := A.filter fun y ↦ ¬ P y) (f := f) (θ := θ') hℓ hG m fun y hy ↦ by
    have h3 := Finset.mem_filter.1 hy
    have h4 := h3.2
    rw [hP] at h4
    exact (h y h3.1).resolve_left h4
  rw [← Finset.sum_filter_add_sum_filter_not A P f]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- Between two real numbers there are at most as many whole numbers as their distance, plus one. -/
theorem card_le_of_between {B : Finset ℤ} {α β : ℝ} (hαβ : α ≤ β)
    (h : ∀ y ∈ B, α ≤ y ∧ (y : ℝ) ≤ β) : (B.card : ℝ) ≤ β - α + 1 := by
  have h1 : B ⊆ Finset.Icc ⌈α⌉ ⌊β⌋ := fun y hy ↦
    Finset.mem_Icc.2 ⟨Int.ceil_le.2 (h y hy).1, Int.le_floor.2 (h y hy).2⟩
  have h2 := Finset.card_le_card h1
  rw [Int.card_Icc] at h2
  have h3 : (B.card : ℝ) ≤ ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) := Nat.cast_le.2 h2
  refine h3.trans ?_
  rcases le_total 0 (⌊β⌋ + 1 - ⌈α⌉) with h4 | h4
  · have h5 : ((⌊β⌋ + 1 - ⌈α⌉).toNat : ℝ) = ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h4)
    rw [h5]
    push_cast
    linarith [Int.floor_le β, Int.le_ceil α]
  · rw [Int.toNat_of_nonpos h4, Nat.cast_zero]
    linarith

end KExclusionFlux.KExclusion
