/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Quiet.Marked

/-!
# Long runs of hit sites are rare

`longRuns`: if every clock acts on sites of `ℤ` that differ by less than `m`, and each site is hit on
average at most `16 ^ (-m)` times, then `n` given neighbouring sites are all hit with probability at
most `16 ^ (-n)`.  Only every `m`-th of the sites is looked at: no clock acts on two of these, so they
are hit independently.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Quiet

universe u

theorem one_div_sixteen_le_one : (1 / 16 : ℝ≥0) ≤ 1 :=
  NNReal.coe_le_coe.1 (by norm_num)

theorem longRuns : LongRuns.{u} := by
  intro I _ ρ T m hm hT hρ z n
  classical
  rcases n with _ | k
  · rw [pow_zero, ENNReal.coe_one]
    exact ringProb_le_one _ _
  have key : ∀ j j' : ℕ, j < j' → j * m + m ≤ j' * m := by
    intro j j' h
    calc j * m + m = (j + 1) * m := by ring
      _ ≤ j' * m := Nat.mul_le_mul_right m h
  have h1 := ringProb_all_le (Finset.range (k / m + 1)) (fun j i ↦ T i (z + ((j * m : ℕ) : ℤ))) ρ
    ((1 / 16) ^ m) (by
      intro j _ j' _ hne i (h : T i (z + ((j * m : ℕ) : ℤ))) (h' : T i (z + ((j' * m : ℕ) : ℤ)))
      have h2 := hT i _ _ h h'
      have h3 := hT i _ _ h' h
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h4 := key j j' hlt
        generalize j * m = p at h2 h3 h4
        generalize j' * m = q at h2 h3 h4
        omega
      · have h4 := key j' j hlt
        generalize j * m = p at h2 h3 h4
        generalize j' * m = q at h2 h3 h4
        omega) fun j _ ↦ hρ _
  rw [Finset.card_range, ← ENNReal.coe_pow, ← pow_mul] at h1
  have h2 : ringProb ρ (fun w ↦ ∀ s : ℕ, s < k + 1 → ∃ i ∈ w, T i (z + s)) ≤
      ringProb ρ fun w ↦ ∀ j ∈ Finset.range (k / m + 1), ∃ i ∈ w, T i (z + ((j * m : ℕ) : ℤ)) := by
    refine ringProb_mono fun w hw j hj ↦ hw (j * m) (Nat.lt_succ_of_le ?_)
    exact (Nat.le_div_iff_mul_le hm).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  refine h2.trans (h1.trans (ENNReal.coe_le_coe.2 ?_))
  exact pow_le_pow_of_le_one zero_le one_div_sixteen_le_one (Nat.lt_mul_div_succ k hm)

end FiniteRangeExclusion.Growth.Quiet
