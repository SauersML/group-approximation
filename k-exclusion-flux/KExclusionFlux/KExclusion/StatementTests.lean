/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Statement
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tests of the definitions for K-exclusion

* `evenStart_le`, `evenly_evenStart`: for every density in `[0, K]` the start `evenStart ρ` has at
  most `K` particles at a place and is evenly spread.  So `FluxIsLimit` speaks about every density.
* `load_moved`: if one more particle crosses the bond `i`, then the place `i` has one more, the
  place `i + 1` has one fewer, and nothing changes at the other places.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

theorem evenStart_cast {ρ : ℝ} (h : 0 ≤ ρ) (i : ℤ) :
    (evenStart ρ i : ℤ) = ⌊ρ * i⌋ - ⌊ρ * (i - 1)⌋ := by
  have h1 : ⌊ρ * (i - 1)⌋ ≤ ⌊ρ * i⌋ := Int.floor_le_floor (by nlinarith)
  exact Int.toNat_of_nonneg (by linarith)

theorem evenStart_le {ρ : ℝ} {K : ℕ} (h : 0 ≤ ρ) (hK : ρ ≤ K) (i : ℤ) : evenStart ρ i ≤ K := by
  have h1 : ⌊ρ * i⌋ ≤ ⌊ρ * (i - 1) + (K : ℤ)⌋ :=
    Int.floor_le_floor (by push_cast; linarith)
  rw [Int.floor_add_intCast] at h1
  have h2 := evenStart_cast h i
  have h3 : (evenStart ρ i : ℤ) ≤ K := by linarith
  exact_mod_cast h3

theorem sum_evenStart {ρ : ℝ} (h : 0 ≤ ρ) (i : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (evenStart ρ (i + j) : ℝ) =
      (⌊ρ * (i - 1 + k)⌋ : ℝ) - (⌊ρ * (i - 1)⌋ : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (evenStart ρ (i + k) : ℝ) = ((evenStart ρ (i + k) : ℤ) : ℝ) := by norm_cast
    rw [Finset.sum_range_succ, ih, h1, evenStart_cast h]
    push_cast
    have h2 : (i : ℝ) + k - 1 = i - 1 + k := by ring
    have h3 : (i : ℝ) - 1 + (k + 1) = i + k := by ring
    rw [h2, h3]
    ring

theorem evenly_evenStart {ρ : ℝ} (h : 0 ≤ ρ) : Evenly ρ (evenStart ρ) := by
  refine ⟨1, fun i k ↦ ?_⟩
  rw [sum_evenStart h, abs_le]
  have h1 := Int.floor_le (ρ * ((i : ℝ) - 1 + k))
  have h2 := Int.lt_floor_add_one (ρ * ((i : ℝ) - 1 + k))
  have h3 := Int.floor_le (ρ * ((i : ℝ) - 1))
  have h4 := Int.lt_floor_add_one (ρ * ((i : ℝ) - 1))
  have h5 : ρ * ((i : ℝ) - 1 + k) = ρ * ((i : ℝ) - 1) + ρ * k := by ring
  constructor <;> linarith

theorem load_moved (η c : ℤ → ℕ) (i j : ℤ) :
    load η (Function.update c i (c i + 1)) j =
      load η c j + (if j = i then 1 else 0) - (if j = i + 1 then 1 else 0) := by
  unfold load
  by_cases h1 : j = i
  · have h2 : j - 1 ≠ i := by omega
    have h3 : j ≠ i + 1 := by omega
    rw [if_pos h1, if_neg h3, Function.update_of_ne h2, h1, Function.update_self]
    push_cast
    ring
  · rw [if_neg h1, Function.update_of_ne h1]
    by_cases h2 : j = i + 1
    · have h3 : j - 1 = i := by omega
      rw [if_pos h2, h3, Function.update_self]
      push_cast
      ring
    · have h3 : j - 1 ≠ i := by omega
      rw [if_neg h2, Function.update_of_ne h3]
      ring

end KExclusionFlux.KExclusion
