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

/-- A rule on all large rings: at rate `K s t` the path `s` in a window with `μ` inner sites
becomes `t`.  `V` is the difference of its generator from growth, on windows with `m` inner
sites. -/
structure WindowRule (μ m : ℕ) where
  K : Matrix (Steps μ) (Steps μ) ℝ
  V : Matrix (Steps m) (Steps m) ℝ
  nonneg : ∀ s t, 0 ≤ K s t
  diag : ∀ s, K s s = 0
  sameEnds : ∀ s t, K s t ≠ 0 → SameEnds s t
  balanced : Balanced V
  N₀ : ℕ
  large : μ + 1 < N₀
  gen : ∀ (N : ℕ) [NeZero N], N₀ < N → (windowRings N K).gen = grow N + total N V
  /-- every height function is entered as fast as it is left -/
  balance : ∀ (N : ℕ) [NeZero N], N₀ < N → ∀ h : RingHeight N,
    ∑ x : ZMod N, ∑ t, K (stepsAt μ x h) t = ∑ x : ZMod N, ∑ t, K t (stepsAt μ x h)
  energy : ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], n < N → ∀ G : RingHeight N → ℂ,
    (Summable fun h ↦ ‖G h‖ ^ 2) →
      ε * raiseEnergy N G ≤ 1 / 2 * ∑' e : RingHeight N × RingHeight N,
        (windowRings N K).kernel e.1 e.2 * ‖G e.2 - G e.1‖ ^ 2

variable {N m μ : ℕ}

theorem windowRings_nonneg_of {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, 0 ≤ K s t) : (windowRings N K).Nonneg := by
  rintro ⟨x, s, t⟩
  change 0 ≤ if s = t then 0 else K s t
  split_ifs
  · exact le_rfl
  · exact hK s t

/-- The rate of leaving, if the rule keeps the ends of the window. -/
theorem leave_rule [NeZero N] (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hd : ∀ s, K s s = 0) (hs : ∀ s t, K s t ≠ 0 → SameEnds s t) (h : RingHeight N) :
    (windowRings N K).leave h = ∑ x : ZMod N, ∑ t, K (stepsAt m x h) t := by
  unfold Rings.leave
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Finset.sum_eq_single (stepsAt m x h) (fun s _ hs' ↦ Finset.sum_eq_zero fun t _ ↦ ?_)
    fun h0 ↦ absurd (mem_univ _) h0).trans ?_
  · have h1 : (windowRings N K).move (x, s, t) h = h := if_neg (Ne.symm hs')
    exact if_pos h1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h1 : stepsAt m x h = t
    · have r1 : (windowRings N K).rate (x, stepsAt m x h, t) = 0 := if_pos h1
      rw [r1, ite_self, ← h1, hd]
    · have r1 : (windowRings N K).rate (x, stepsAt m x h, t) = K (stepsAt m x h) t := if_neg h1
      rw [r1]
      by_cases h2 : K (stepsAt m x h) t = 0
      · rw [h2, ite_self]
      · refine if_neg fun h4 ↦ h1 ?_
        have h5 : (windowRings N K).move (x, stepsAt m x h, t) h = insertPath x t h := if_pos rfl
        have h6 := stepsAt_insertPath hN (hs _ _ h2)
        rw [← h5, h4] at h6
        exact h6

/-- The adjoint of a window rule is the rule with the transposed matrix. -/
theorem WindowRule.isAdjoint (W : WindowRule μ m) [NeZero N] (hN : W.N₀ < N) :
    Rings.IsAdjoint (fun _ ↦ 1) (windowRings N W.K) (windowRings N W.Kᵀ) 0 where
  jump_eq h g hne := by
    have hμ : μ + 1 < N := W.large.trans hN
    rw [one_mul, one_mul]
    refine Rings.jump_eq_of_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) ?_ ?_
    · rintro ⟨x, s, t⟩
      change (if s = t then 0 else W.K s t) = if t = s then 0 else W.K s t
      by_cases h1 : s = t
      · rw [if_pos h1, if_pos h1.symm]
      · rw [if_neg h1, if_neg (Ne.symm h1)]
    · rintro ⟨x, s, t⟩ h1
      have h2 : ¬ s = t := fun h3 ↦ h1 (if_pos h3)
      have h3 : (windowRings N W.K).rate (x, s, t) = W.K s t := if_neg h2
      rw [h3] at h1
      have e := W.sameEnds s t h1
      exact ⟨fun h4 ↦ window_move_back hμ e hne h4,
        fun h4 ↦ window_move_back hμ e.symm hne.symm h4⟩
  leave_eq h := by
    have hμ : μ + 1 < N := W.large.trans hN
    have hs : ∀ s t, W.Kᵀ s t ≠ 0 → SameEnds s t := fun s t h1 ↦ (W.sameEnds t s h1).symm
    rw [one_mul, one_mul, add_zero, leave_rule hμ W.diag W.sameEnds,
      leave_rule (K := W.Kᵀ) hμ (fun s ↦ W.diag s) hs, W.balance N hN h]
    rfl

theorem summable_blend_rule [NeZero N] (K : Matrix (Steps μ) (Steps μ) ℝ) (k : ℝ) :
    Summable fun h ↦ (1 : ℝ) * ((strongRule N m).blend (windowRings N K) k).gen front h := by
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have h0' : (0 : ℤ) ≤ μ := Int.natCast_nonneg μ
  refine summable_gen_front _ (c := 2 * ((m : ℤ) + μ + 1)) fun i h ↦ ?_
  rcases i with (i | i) | i
  · exact (abs_jumpPath_sub_le i.1 i.2.1 h 0).trans (by linarith)
  · exact (abs_move_window_sub_le (strong m - 1) i h 0).trans (by linarith)
  · exact (abs_move_window_sub_le K i h 0).trans (by linarith)

end FiniteRangeExclusion.Growth.Window
