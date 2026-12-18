/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Numbers.Squares
public import KExclusionFlux.KExclusion.Rule

/-!
# Whole heights and real heights

The rule of K-exclusion is written twice: for real heights (`KExclusion.ringAt`), and for whole
heights with a convention for profiles that are not ordered (`Rule.exclusion`). For admissible
whole heights both do the same, for one ring (`cast_ringAt`) and for a list of rings
(`cast_rings`). -/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Numbers

variable (K : ℕ) {h : ℤ → ℤ}

theorem cast_ringAt (hh : Admissible (K : ℝ) fun x ↦ (h x : ℝ)) (i : ℤ) :
    (fun x ↦ ((Rule.exclusion K).ringAt i h x : ℝ)) =
      KExclusion.ringAt (K : ℝ) i fun x ↦ (h x : ℝ) := by
  funext x
  by_cases hx : x = i
  · have a₁ : (h (i - 1) : ℝ) ≤ h i := hh.up (show i - 1 ≤ i by omega)
    have a₂ : (h i : ℝ) ≤ h (i + 1) := hh.up (show i ≤ i + 1 by omega)
    have a₃ : (K : ℝ) * ((i - 1 : ℤ) : ℝ) - h (i - 1) ≤ K * i - h i :=
      hh.room (show i - 1 ≤ i by omega)
    have a₄ : (K : ℝ) * ((i - 1 : ℤ) : ℝ) + K = K * i := by
      push_cast
      ring
    have a₅ : (h i : ℝ) ≤ h (i - 1) + K := by linarith
    have b₁ : h (i - 1) ≤ h i := by exact_mod_cast a₁
    have b₂ : h i ≤ h (i + 1) := by exact_mod_cast a₂
    have b₃ : h i ≤ h (i - 1) + K := by exact_mod_cast a₅
    have e : (Rule.exclusion K).g (h (i - 1)) (h i) (h (i + 1)) =
        min (h i + 1) (min (h (i + 1)) (h (i - 1) + K)) := by
      change exclusionStep K (h (i - 1)) (h i) (h (i + 1)) = _
      unfold exclusionStep
      omega
    rw [hx, Rule.ring_self, ringAt_same, e]
    simp only [raised, Int.cast_min, Int.cast_add, Int.cast_one, Int.cast_natCast]
  · rw [Rule.ring_ne _ hx, ringAt_of_ne _ hx]

theorem cast_rings (L : List ℤ) : ∀ {h : ℤ → ℤ}, (Admissible (K : ℝ) fun x ↦ (h x : ℝ)) →
    (fun x ↦ ((Rule.exclusion K).rings L h x : ℝ)) = after (K : ℝ) L fun x ↦ (h x : ℝ) := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons i L ih =>
    intro h hh
    have e := cast_ringAt K hh i
    have h' : Admissible (K : ℝ) fun x ↦ ((Rule.exclusion K).ringAt i h x : ℝ) := by
      rw [e]
      exact hh.ringAt (Nat.cast_nonneg K) i
    rw [after_cons, ← e]
    exact ih h'

end KExclusionFlux.KExclusion.Numbers
