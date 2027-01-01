/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import FiniteRangeExclusion.Growth.Rings.Defs
public import FiniteRangeExclusion.Growth.Variance.Window

/-!
# Exact exponential moments on a window

`opened n l r` is the rule on the sites `0, ..., n`: minima at the inner sites rise at rate one, the
site `0` rises at rate `l`, the site `n` at rate `r`.  `frozen n` is the same without the two ends.

Give the start `path A`, `A ⊆ {0, ..., n - 1}`, the weight `u ^ #A`.  Let `f` see only the sites up to
`n`, and let it be multiplied by `t` when all heights are raised by two.  With the right rates at the
ends, `1 / (1 + u * t)` and `u / (1 + u)`, the sum of `u ^ #A * gen f (path A)` is a number times the
sum of `u ^ #A * f (path A)` (`sum_gen_opened`).  The reason: a rising minimum exchanges two steps, so
the clock at the site `j + 1` contributes the difference of one quantity at `j` and at `j + 1`, and
these differences telescope; what is left over at the two ends is taken up by the ends.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

/-- Minima at the sites `1, ..., n - 1` rise at rate one. -/
def frozen (n : ℕ) : Rings (ℕ → ℤ) (Fin (n - 1)) where
  rate _ := 1
  move j := raise j

/-- The same, and the two ends rise at rates `l` and `r`. -/
def opened (n : ℕ) (l r : ℝ) : Rings (ℕ → ℤ) (Fin (n - 1) ⊕ Bool) where
  rate := Sum.elim (fun _ ↦ 1) fun b ↦ if b then r else l
  move := Sum.elim (fun j ↦ raise j) fun b ↦ if b then raiseRight n else raiseLeft

theorem gen_frozen (n : ℕ) (f : (ℕ → ℤ) → ℝ) (h : ℕ → ℤ) :
    (frozen n).gen f h = ∑ j ∈ range (n - 1), (f (raise j h) - f h) := by
  have e : (frozen n).gen f h =
      ∑ i, (frozen n).rate i * (f ((frozen n).move i h) - f h) := rfl
  rw [e, sum_range fun j ↦ f (raise j h) - f h]
  exact sum_congr rfl fun j _ ↦ one_mul _

theorem gen_opened (n : ℕ) (l r : ℝ) (f : (ℕ → ℤ) → ℝ) (h : ℕ → ℤ) :
    (opened n l r).gen f h = ∑ j ∈ range (n - 1), (f (raise j h) - f h) +
      (r * (f (raiseRight n h) - f h) + l * (f (raiseLeft h) - f h)) := by
  have e : (opened n l r).gen f h =
      ∑ i, (opened n l r).rate i * (f ((opened n l r).move i h) - f h) := rfl
  rw [e, Fintype.sum_sum_type, Fintype.sum_bool, sum_range fun j ↦ f (raise j h) - f h]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ ↦ one_mul _) rfl

/-! ### Two exchanges of subsets -/

theorem sum_toggle {n k : ℕ} (hk : k < n) (g : Finset ℕ → ℝ) :
    ∑ A ∈ (range n).powerset with k ∉ A, g (insert k A) =
      ∑ A ∈ (range n).powerset with k ∈ A, g A := by
  refine sum_nbij' (fun A ↦ insert k A) (fun A ↦ A.erase k) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter, mem_powerset] at hA ⊢
    exact ⟨insert_subset (mem_range.2 hk) hA.1, mem_insert_self k A⟩
  · intro A hA
    rw [mem_filter, mem_powerset] at hA ⊢
    exact ⟨(erase_subset _ _).trans hA.1, notMem_erase k A⟩
  · intro A hA
    exact erase_insert (mem_filter.1 hA).2
  · intro A hA
    exact insert_erase (mem_filter.1 hA).2
  · intro A _
    rfl

theorem sum_exchange {n j : ℕ} (hj : j + 1 < n) (g : Finset ℕ → ℝ) :
    ∑ A ∈ (range n).powerset with j ∉ A ∧ j + 1 ∈ A, g (insert j (A.erase (j + 1))) =
      ∑ A ∈ (range n).powerset with j ∈ A ∧ j + 1 ∉ A, g A := by
  refine sum_nbij' (fun A ↦ insert j (A.erase (j + 1))) (fun A ↦ insert (j + 1) (A.erase j))
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter, mem_powerset] at hA ⊢
    refine ⟨insert_subset (mem_range.2 (by omega)) ((erase_subset _ _).trans hA.1),
      mem_insert_self _ _, fun h ↦ ?_⟩
    rcases mem_insert.1 h with h | h
    · omega
    · exact notMem_erase _ _ h
  · intro A hA
    rw [mem_filter, mem_powerset] at hA ⊢
    refine ⟨insert_subset (mem_range.2 hj) ((erase_subset _ _).trans hA.1), fun h ↦ ?_,
      mem_insert_self _ _⟩
    rcases mem_insert.1 h with h | h
    · omega
    · exact notMem_erase _ _ h
  · intro A hA
    have h := (mem_filter.1 hA).2
    change insert (j + 1) ((insert j (A.erase (j + 1))).erase j) = A
    rw [erase_insert fun h' ↦ h.1 (mem_of_mem_erase h'), insert_erase h.2]
  · intro A hA
    have h := (mem_filter.1 hA).2
    change insert j ((insert (j + 1) (A.erase j)).erase (j + 1)) = A
    rw [erase_insert fun h' ↦ h.2 (mem_of_mem_erase h'), insert_erase h.1]
  · intro A _
    rfl

theorem card_exchange {j : ℕ} {A : Finset ℕ} (h : j ∉ A ∧ j + 1 ∈ A) :
    #(insert j (A.erase (j + 1))) = #A := by
  rw [card_insert_of_notMem fun h' ↦ h.1 (mem_of_mem_erase h'), card_erase_of_mem h.2]
  exact Nat.sub_add_cancel (card_pos.2 ⟨_, h.2⟩)

/-! ### The balance -/

section Balance

variable {n : ℕ} {u t : ℝ} {f : (ℕ → ℤ) → ℝ}

/-- The part of the sum with a step up at `k`. -/
noncomputable def part (n : ℕ) (u : ℝ) (f : (ℕ → ℤ) → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ (range n).powerset, if k ∈ A then u ^ #A * f (path A) else 0

/-- The whole sum. -/
noncomputable def whole (n : ℕ) (u : ℝ) (f : (ℕ → ℤ) → ℝ) : ℝ :=
  ∑ A ∈ (range n).powerset, u ^ #A * f (path A)

theorem whole_sub_part (n : ℕ) (u : ℝ) (f : (ℕ → ℤ) → ℝ) (k : ℕ) :
    whole n u f - part n u f k =
      ∑ A ∈ (range n).powerset, if k ∉ A then u ^ #A * f (path A) else 0 := by
  rw [whole, part, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases h : k ∈ A
  · rw [if_pos h, if_neg (not_not.2 h), sub_self]
  · rw [if_neg h, if_pos h, sub_zero]

/-- A clock at an inner site. -/
theorem sum_raise {j : ℕ} (hj : j + 1 < n) :
    ∑ A ∈ (range n).powerset, u ^ #A * (f (raise j (path A)) - f (path A)) =
      part n u f j - part n u f (j + 1) := by
  have h1 : ∀ A : Finset ℕ, u ^ #A * (f (raise j (path A)) - f (path A)) =
      (if j ∉ A ∧ j + 1 ∈ A then
        u ^ #(insert j (A.erase (j + 1))) * f (path (insert j (A.erase (j + 1)))) else 0) -
      if j ∉ A ∧ j + 1 ∈ A then u ^ #A * f (path A) else 0 := by
    intro A
    rw [raise_path]
    by_cases h : j ∉ A ∧ j + 1 ∈ A
    · rw [if_pos h, if_pos h, if_pos h, card_exchange h, mul_sub]
    · rw [if_neg h, if_neg h, if_neg h, sub_self, sub_self, mul_zero]
  have h2 : (∑ A ∈ (range n).powerset, if j ∉ A ∧ j + 1 ∈ A then
      u ^ #(insert j (A.erase (j + 1))) * f (path (insert j (A.erase (j + 1)))) else 0) =
      ∑ A ∈ (range n).powerset, if j ∈ A ∧ j + 1 ∉ A then u ^ #A * f (path A) else 0 := by
    rw [← sum_filter, ← sum_filter]
    exact sum_exchange hj fun A ↦ u ^ #A * f (path A)
  rw [sum_congr rfl fun A _ ↦ h1 A, sum_sub_distrib, h2, part, part, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases h3 : j ∈ A <;> by_cases h4 : j + 1 ∈ A <;> simp [h3, h4]

/-- The clock at the left end. -/
theorem sum_raiseLeft (hn : 0 < n) (hs : ∀ h, f (fun x ↦ h x + 2) = t * f h) :
    ∑ A ∈ (range n).powerset, u ^ #A * (f (raiseLeft (path A)) - f (path A)) =
      (1 + u * t) * (whole n u f - part n u f 0) - whole n u f := by
  have h1 : ∀ A : Finset ℕ, u ^ #A * f (raiseLeft (path A)) =
      (if 0 ∈ A then t * (u ^ #A * f (path (A.erase 0))) else 0) +
      if 0 ∉ A then u ^ #A * f (path A) else 0 := by
    intro A
    by_cases h : 0 ∈ A
    · rw [if_pos h, if_neg (not_not.2 h), raiseLeft_path_of_mem h, hs]
      ring
    · rw [if_neg h, if_pos h, raiseLeft_path_of_notMem h, zero_add]
  have h2 : (∑ A ∈ (range n).powerset,
      if 0 ∈ A then t * (u ^ #A * f (path (A.erase 0))) else 0) =
      u * t * ∑ A ∈ (range n).powerset, if 0 ∉ A then u ^ #A * f (path A) else 0 := by
    rw [← sum_filter, ← sum_filter,
      ← sum_toggle hn fun A ↦ t * (u ^ #A * f (path (A.erase 0))), mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    have h3 := (mem_filter.1 hA).2
    change t * (u ^ #(insert 0 A) * f (path ((insert 0 A).erase 0))) = _
    rw [erase_insert h3, card_insert_of_notMem h3, pow_succ]
    ring
  have h4 : ∑ A ∈ (range n).powerset, u ^ #A * (f (raiseLeft (path A)) - f (path A)) =
      ∑ A ∈ (range n).powerset, u ^ #A * f (raiseLeft (path A)) - whole n u f := by
    rw [whole, ← sum_sub_distrib]
    exact sum_congr rfl fun A _ ↦ mul_sub _ _ _
  rw [h4, sum_congr rfl fun A _ ↦ h1 A, sum_add_distrib, h2, whole_sub_part]
  ring

/-- The clock at the right end. -/
theorem sum_raiseRight (hn : 0 < n) (hu : u ≠ 0)
    (hl : ∀ h g : ℕ → ℤ, (∀ x ≤ n, h x = g x) → f h = f g) :
    ∑ A ∈ (range n).powerset, u ^ #A * (f (raiseRight n (path A)) - f (path A)) =
      (1 + u⁻¹) * part n u f (n - 1) - whole n u f := by
  have hk : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have h1 : ∀ A : Finset ℕ, u ^ #A * f (raiseRight n (path A)) =
      (if n - 1 ∉ A then u ^ #A * f (path (insert (n - 1) A)) else 0) +
      if n - 1 ∈ A then u ^ #A * f (path A) else 0 := by
    intro A
    by_cases h : n - 1 ∈ A
    · rw [if_pos h, if_neg (not_not.2 h), raiseRight_path_of_mem hn h, zero_add]
    · rw [if_neg h, if_pos h, hl _ _ fun x hx ↦ raiseRight_path_of_notMem hn h hx, add_zero]
  have h2 : (∑ A ∈ (range n).powerset,
      if n - 1 ∉ A then u ^ #A * f (path (insert (n - 1) A)) else 0) = u⁻¹ * part n u f (n - 1) := by
    rw [part, ← sum_filter, ← sum_filter, ← sum_toggle hk fun A ↦ u ^ #A * f (path A), mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    have h3 := (mem_filter.1 hA).2
    change _ = u⁻¹ * (u ^ #(insert (n - 1) A) * f (path (insert (n - 1) A)))
    rw [card_insert_of_notMem h3, pow_succ]
    calc u ^ #A * f (path (insert (n - 1) A))
        = u⁻¹ * u * (u ^ #A * f (path (insert (n - 1) A))) := by rw [inv_mul_cancel₀ hu, one_mul]
      _ = u⁻¹ * (u ^ #A * u * f (path (insert (n - 1) A))) := by ring
  have h4 : ∑ A ∈ (range n).powerset, u ^ #A * (f (raiseRight n (path A)) - f (path A)) =
      ∑ A ∈ (range n).powerset, u ^ #A * f (raiseRight n (path A)) - whole n u f := by
    rw [whole, ← sum_sub_distrib]
    exact sum_congr rfl fun A _ ↦ mul_sub _ _ _
  have h5 : (∑ A ∈ (range n).powerset, if n - 1 ∈ A then u ^ #A * f (path A) else 0) =
      part n u f (n - 1) := rfl
  rw [h4, sum_congr rfl fun A _ ↦ h1 A, sum_add_distrib, h2, h5]
  ring

/-- **The balance.**  With the right rates at the ends the generator only multiplies the sum. -/
theorem whole_gen_opened (hn : 0 < n) (hu : 0 < u) (ht : 0 < t)
    (hs : ∀ h, f (fun x ↦ h x + 2) = t * f h)
    (hl : ∀ h g : ℕ → ℤ, (∀ x ≤ n, h x = g x) → f h = f g) :
    whole n u ((opened n (1 / (1 + u * t)) (u / (1 + u))).gen f) =
      (1 - 1 / (1 + u * t) - u / (1 + u)) * whole n u f := by
  have h1 : whole n u ((opened n (1 / (1 + u * t)) (u / (1 + u))).gen f) =
      ∑ j ∈ range (n - 1), ∑ A ∈ (range n).powerset, u ^ #A * (f (raise j (path A)) - f (path A)) +
      (u / (1 + u) *
        ∑ A ∈ (range n).powerset, u ^ #A * (f (raiseRight n (path A)) - f (path A)) +
      1 / (1 + u * t) *
        ∑ A ∈ (range n).powerset, u ^ #A * (f (raiseLeft (path A)) - f (path A))) := by
    rw [whole, sum_comm, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [gen_opened, ← mul_sum]
    ring
  have h2 : ∑ j ∈ range (n - 1),
      ∑ A ∈ (range n).powerset, u ^ #A * (f (raise j (path A)) - f (path A)) =
      part n u f 0 - part n u f (n - 1) := by
    rw [← sum_range_sub' (part n u f) (n - 1)]
    exact sum_congr rfl fun j hj ↦ sum_raise (by have := mem_range.1 hj; omega)
  rw [h1, h2, sum_raiseRight hn hu.ne' hl, sum_raiseLeft hn hs]
  have h3 : 1 + u * t ≠ 0 := by positivity
  have h4 : 1 + u ≠ 0 := by positivity
  have h5 : u / (1 + u) * (1 + u⁻¹) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq h4, mul_add, mul_one, mul_inv_cancel₀ hu.ne', add_comm]
  have h6 : 1 / (1 + u * t) * (1 + u * t) = 1 := one_div_mul_cancel h3
  linear_combination part n u f (n - 1) * h5 + (whole n u f - part n u f 0) * h6

/-! ### The two properties of `f` are kept -/

theorem gen_opened_shift (l r : ℝ) (hs : ∀ h, f (fun x ↦ h x + 2) = t * f h) (h : ℕ → ℤ) :
    (opened n l r).gen f (fun x ↦ h x + 2) = t * (opened n l r).gen f h := by
  have e1 : ∀ j, raise j (fun x ↦ h x + 2) = fun x ↦ raise j h x + 2 := fun j ↦
    funext ((minPlus_raise j).add h 2)
  have e2 : raiseLeft (fun x ↦ h x + 2) = fun x ↦ raiseLeft h x + 2 :=
    funext (minPlus_raiseLeft.add h 2)
  have e3 : raiseRight n (fun x ↦ h x + 2) = fun x ↦ raiseRight n h x + 2 :=
    funext ((minPlus_raiseRight n).add h 2)
  rw [gen_opened, gen_opened, e2, e3, hs, hs, hs, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [e1, hs]
    ring
  · ring

theorem gen_opened_local (hn : 0 < n) (l r : ℝ)
    (hl : ∀ h g : ℕ → ℤ, (∀ x ≤ n, h x = g x) → f h = f g) (h g : ℕ → ℤ)
    (hg : ∀ x ≤ n, h x = g x) : (opened n l r).gen f h = (opened n l r).gen f g := by
  have e0 := hl h g hg
  have e2 : f (raiseLeft h) = f (raiseLeft g) := hl _ _ fun x hx ↦ by
    rw [raiseLeft_apply, raiseLeft_apply, hg 0 (Nat.zero_le n), hg 1 hn, hg x hx]
  have e3 : f (raiseRight n h) = f (raiseRight n g) := hl _ _ fun x hx ↦ by
    rw [raiseRight_apply, raiseRight_apply, hg n le_rfl, hg (n - 1) (Nat.sub_le n 1), hg x hx]
  rw [gen_opened, gen_opened, e0, e2, e3]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have h1 := mem_range.1 hj
  have e1 : f (raise j h) = f (raise j g) := hl _ _ fun x hx ↦ by
    rw [raise_apply, raise_apply, hg (j + 1) (by omega), hg j (by omega), hg (j + 2) (by omega),
      hg x hx]
  rw [e1]

end Balance

end FiniteRangeExclusion.Growth.Variance
