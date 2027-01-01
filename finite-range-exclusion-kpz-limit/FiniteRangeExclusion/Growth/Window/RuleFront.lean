/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.RuleEnergy

/-!
# The mixture of the two rules: signs, and the reference function

What is needed to use `J` for the mixture of growth with strong moves and an exclusion process: all rates
are nonnegative (`strongRule_nonneg`, `exclusionRings_nonneg`, `Rings.blend_nonneg`), and the generator sends
the reference function `front` to a summable function (`summable_blend_front`).  The last holds for every rule
with finitely many clocks whose moves change the height at the site `0` by a bounded amount, because only
finitely many height functions on a ring have a height at `0` in a bounded range.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

variable {N m : ℕ}

/-- A jump changes no height by more than two. -/
theorem abs_jumpPath_sub_le (i : ZMod N) (v : ℤ) (h : RingHeight N) (j : ZMod N) :
    |(jumpPath i v h).1 j - h.1 j| ≤ 2 := by
  by_cases e : Allowed i v h ∧ Loops.IsHeight (Loops.hop i v h.1)
  · rw [jumpPath_pos e]
    change |Loops.hop i v h.1 j - h.1 j| ≤ 2
    rw [Loops.hop_apply]
    split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  · have e1 : jumpPath i v h = h := dif_neg e
    rw [e1, sub_self, abs_zero]
    exact zero_le_two

theorem strongRule_nonneg : (strongRule N m).Nonneg := by
  rintro (e | e)
  · exact single_nonneg e.2.1
  · exact windowRings_nonneg e

variable [NeZero N]

/-- A move in a window changes no height by more than `2 (m + 1)`. -/
theorem abs_move_window_sub_le (K : Matrix (Steps m) (Steps m) ℝ) (e : ZMod N × Steps m × Steps m)
    (h : RingHeight N) (j : ZMod N) :
    |((windowRings N K).move e h).1 j - h.1 j| ≤ 2 * (m + 1) := by
  by_cases e1 : stepsAt m e.1 h = e.2.1
  · have e2 : (windowRings N K).move e h = insertPath e.1 e.2.2 h := if_pos e1
    rw [e2]
    exact abs_insertPath_sub_le _ _ _ _
  · have e2 : (windowRings N K).move e h = h := if_neg e1
    have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    rw [e2, sub_self, abs_zero]
    linarith

/-- If the moves of a rule change the height at `0` by a bounded amount, then its generator sends the
reference function to a function with finite support. -/
theorem summable_gen_front {I : Type*} [Fintype I] (R : Rings (RingHeight N) I) {c : ℤ}
    (hc : ∀ i h, |(R.move i h).1 0 - h.1 0| ≤ c) : Summable fun h ↦ (1 : ℝ) * R.gen front h := by
  have h1 : (Function.support fun h : RingHeight N ↦ (1 : ℝ) * R.gen front h) ⊆
      {h : RingHeight N | |h.1 0| ≤ c} := by
    intro h hh
    by_contra h2
    have h3 : c < |h.1 0| := not_le.1 h2
    refine hh ?_
    have key : ∀ i, R.rate i * (front (R.move i h) - front h) = 0 := by
      intro i
      have h0 : 0 ≤ c := (abs_nonneg _).trans (hc i h)
      have h5 := abs_le.1 (hc i h)
      have e : front (R.move i h) = front h := by
        rcases lt_abs.1 h3 with h6 | h6
        · have h7 : 0 ≤ h.1 0 := by linarith
          have h8 : 0 ≤ (R.move i h).1 0 := by linarith [h5.1]
          exact (if_pos h8).trans (if_pos h7).symm
        · have h7 : ¬ 0 ≤ h.1 0 := by
            intro h9
            linarith
          have h8 : ¬ 0 ≤ (R.move i h).1 0 := by
            intro h9
            linarith [h5.2]
          exact (if_neg h8).trans (if_neg h7).symm
      rw [e, sub_self, mul_zero]
    change (1 : ℝ) * ∑ i, R.rate i * (front (R.move i h) - front h) = 0
    rw [Finset.sum_eq_zero fun i _ ↦ key i, mul_zero]
  exact summable_of_hasFiniteSupport ((finite_heights _).subset h1)

/-- **The generator of the mixture sends the reference function to a summable function**, for every ring,
every window and every jump law of finite range. -/
theorem summable_blend_front (q : ℤ →₀ ℝ) (m : ℕ) (k : ℝ) :
    Summable fun h ↦ (1 : ℝ) * ((strongRule N m).blend (exclusionRings N q) k).gen front h := by
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  refine summable_gen_front _ (c := 2 * ((m : ℤ) + 1)) fun i h ↦ ?_
  rcases i with (i | i) | i
  · exact (abs_jumpPath_sub_le i.1 i.2.1 h 0).trans (by linarith)
  · exact abs_move_window_sub_le (strong m - 1) i h 0
  · exact (abs_jumpPath_sub_le i.1 i.2.1 h 0).trans (by linarith)

end FiniteRangeExclusion.Growth.Window
