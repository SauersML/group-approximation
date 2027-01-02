/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Ring

/-!
# Rules given by a matrix in all windows

The exclusion process is one example of a rule whose generator is growth plus a balanced local
matrix.  Here are the properties of such a rule that the comparison with growth needs.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Sign (J)

/-- A rule on all large rings: at rate `K s t` the path `s` in a window becomes `t`.  `Kb` are the
rates of the reversed rule, and `V` is the difference from growth. -/
structure WindowRule (m : ℕ) where
  K : Matrix (Steps m) (Steps m) ℝ
  Kb : Matrix (Steps m) (Steps m) ℝ
  V : Matrix (Steps m) (Steps m) ℝ
  nonneg : ∀ s t, s ≠ t → 0 ≤ K s t
  nonneg_back : ∀ s t, s ≠ t → 0 ≤ Kb s t
  balanced : Balanced V
  gen : ∀ (N : ℕ) [NeZero N], 2 * m + 2 < N → (windowRings N K).gen = grow N + total N V
  adjoint : ∀ (N : ℕ) [NeZero N], 2 * m + 2 < N →
    Rings.IsAdjoint (fun _ ↦ 1) (windowRings N K) (windowRings N Kb) 0
  energy : ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], n < N → ∀ G : RingHeight N → ℂ,
    (Summable fun h ↦ ‖G h‖ ^ 2) →
      ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
        (windowRings N K).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2

variable {N m : ℕ}

theorem windowRings_nonneg_of {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, s ≠ t → 0 ≤ K s t) : (windowRings N K).Nonneg := by
  rintro ⟨x, s, t⟩
  change 0 ≤ if s = t then 0 else K s t
  split_ifs with h
  · exact le_rfl
  · exact hK s t h

theorem summable_blend_rule [NeZero N] (K : Matrix (Steps m) (Steps m) ℝ) (k : ℝ) :
    Summable fun h ↦ (1 : ℝ) * ((strongRule N m).blend (windowRings N K) k).gen front h := by
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  refine summable_gen_front _ (c := 2 * ((m : ℤ) + 1)) fun i h ↦ ?_
  rcases i with (i | i) | i
  · exact (abs_jumpPath_sub_le i.1 i.2.1 h 0).trans (by linarith)
  · exact abs_move_window_sub_le (strong m - 1) i h 0
  · exact abs_move_window_sub_le K i h 0

end FiniteRangeExclusion.Growth.Window
