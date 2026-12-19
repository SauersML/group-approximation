import GroupApproximation.Growth.Rings.Semigroup
import GroupApproximation.KExclusion.Both.Statement

/-!
# One jump on rows, for both directions

`leap K a b` lets one particle try to go from the place `a` to the place `b`.  With `b = a + 1` this
is a jump to the right, with `a = b + 1` a jump to the left, and the lemmas are the same for both.
They ask only for `a ≠ b`.

* `leap_le`: at no place there are ever more than `K` particles, or as many as before.
* `leap_mono`: more particles at the start, more particles afterwards.
* `leap_add`: no particle is lost.
* `leap_congr`, `leap_shift`: what a jump looks at, and that all places are alike.

`tame_excess`: the function in `NumbersStayClose` is bounded along every start, so its means are
sums that converge (`Growth.Rings.Tame.summable`).
-/

set_option autoImplicit false

open Finset (range)

namespace GroupApproximation.KExclusion.Both

section Leap

variable {K : ℕ} {a b l : ℤ} {x y : ℤ → ℕ}

theorem leap_to (K : ℕ) (a b : ℤ) (x : ℤ → ℕ) :
    leap K a b x b = if 0 < x a ∧ x b < K then x b + 1 else x b := by
  unfold leap
  rw [if_pos (rfl : b = b)]

theorem leap_from (hab : a ≠ b) (K : ℕ) (x : ℤ → ℕ) :
    leap K a b x a = if 0 < x a ∧ x b < K then x a - 1 else x a := by
  unfold leap
  rw [if_neg hab, if_pos (rfl : a = a)]

theorem leap_ne (ha : l ≠ a) (hb : l ≠ b) (K : ℕ) (x : ℤ → ℕ) : leap K a b x l = x l := by
  unfold leap
  rw [if_neg hb, if_neg ha, ite_self]

/-- A bound `B` for the numbers of particles is kept, if it is at least `K` everywhere. -/
theorem leap_le {B : ℤ → ℕ} (hB : ∀ j, K ≤ B j) (hx : ∀ j, x j ≤ B j) (a b l : ℤ) :
    leap K a b x l ≤ B l := by
  by_cases hb : l = b
  · rw [hb, leap_to]
    have h₁ := hB b
    have h₂ := hx b
    split_ifs <;> omega
  · by_cases ha : l = a
    · rw [ha, leap_from (show a ≠ b from fun h ↦ hb (ha.trans h))]
      have h₂ := hx a
      split_ifs <;> omega
    · rw [leap_ne ha hb]
      exact hx l

/-- **The order is kept.** -/
theorem leap_mono (hxy : ∀ j, x j ≤ y j) (a b l : ℤ) : leap K a b x l ≤ leap K a b y l := by
  have h₁ := hxy a
  have h₂ := hxy b
  by_cases hb : l = b
  · rw [hb, leap_to, leap_to]
    split_ifs <;> omega
  · by_cases ha : l = a
    · have hab : a ≠ b := fun h ↦ hb (ha.trans h)
      rw [ha, leap_from hab, leap_from hab]
      split_ifs <;> omega
    · rw [leap_ne ha hb, leap_ne ha hb]
      exact hxy l

/-- **No particle is lost.** -/
theorem leap_add (hab : a ≠ b) (K : ℕ) (x : ℤ → ℕ) :
    leap K a b x a + leap K a b x b = x a + x b := by
  rw [leap_from hab, leap_to]
  split_ifs <;> omega

/-- The row after a jump depends at `l` only on the row at `a`, `b` and `l`. -/
theorem leap_congr (ha : x a = y a) (hb : x b = y b) (hl : x l = y l) :
    leap K a b x l = leap K a b y l := by
  unfold leap
  rw [ha, hb, hl]

/-- All places are alike. -/
theorem leap_shift (K : ℕ) (a b c : ℤ) (x : ℤ → ℕ) (l : ℤ) :
    leap K (a + c) (b + c) x (l + c) = leap K a b (fun i ↦ x (i + c)) l := by
  unfold leap
  simp only [add_left_inj]

end Leap

/-! ### The process with clocks at finitely many bonds -/

section Clocks

variable {K : ℕ} {p q : ℝ} {A : Finset ℤ}

/-- A bound `B` for the numbers of particles holds at all times, if it is at least `K`
everywhere. -/
theorem run_le {B : ℤ → ℕ} (hB : ∀ j, K ≤ B j) (l : List (A × Bool)) :
    ∀ {x : ℤ → ℕ}, (∀ j, x j ≤ B j) → ∀ j, (clocks K p q A).run x l j ≤ B j := by
  induction l with
  | nil => exact fun hx ↦ hx
  | cons c l ih =>
    intro x hx
    have h₁ : ∀ j, (clocks K p q A).move c x j ≤ B j := by
      rcases c with ⟨i, _ | _⟩
      · exact leap_le hB hx _ _
      · exact leap_le hB hx _ _
    exact ih h₁

/-- **The means of the powers of `excess` converge**, for every start. -/
theorem tame_excess (K : ℕ) (p q : ℝ) (A : Finset ℤ) (ρ : ℝ) (z : ℤ) (k n : ℕ) :
    (clocks K p q A).Tame fun y ↦ |excess ρ z k y| ^ n := by
  intro x
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ i ∈ range k, ((max (x (z + i)) K : ℕ) : ℝ) := ⟨_, rfl⟩
  have hW₀ : 0 ≤ W := by
    rw [hW]
    exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  refine ⟨(W + |ρ * k|) ^ n, 1, pow_nonneg (add_nonneg hW₀ (abs_nonneg _)) n, zero_le_one,
    fun l ↦ ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ → ℕ, y = (clocks K p q A).run x l := ⟨_, rfl⟩
  have h₁ : ∀ j, y j ≤ max (x j) K := by
    rw [hy]
    exact run_le (B := fun j ↦ max (x j) K) (fun j ↦ le_max_right _ _) l fun j ↦ le_max_left _ _
  have h₂ : ∑ i ∈ range k, (y (z + i) : ℝ) ≤ W := by
    rw [hW]
    exact Finset.sum_le_sum fun i _ ↦ Nat.cast_le.2 (h₁ (z + i))
  have h₃ : 0 ≤ ∑ i ∈ range k, (y (z + i) : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have h₄ : |excess ρ z k y| ≤ W + |ρ * k| := by
    have h₅ := abs_le.1 (le_refl |ρ * k|)
    rw [excess]
    exact abs_le.2 ⟨by linarith [h₅.2], by linarith [h₅.1]⟩
  have h₅ : |(|excess ρ z k y| ^ n)| ≤ (W + |ρ * k|) ^ n * 1 ^ l.length := by
    rw [one_pow, mul_one, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]
    exact pow_le_pow_left₀ (abs_nonneg _) h₄ n
  rw [hy] at h₅
  exact h₅

end Clocks

end GroupApproximation.KExclusion.Both
