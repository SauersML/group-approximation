/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Variance.Statement

/-!
# The size of the fluctuations, from the squeeze

The squeeze is applied to the two indicators `h_0(0) ≥ 0` and `h_T(0) ≥ T / 2`.  Their `J` is the
size of the fluctuations up to a constant (`SizeFromJ`), so the size for a rule with window moves
lies between the sizes for two exclusion processes.  For these the bound `T ^ (1 / 3)` is
`SizeBound`. -/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth

/-- The indicator of a height at least `z` is a test function of width `1`. -/
theorem isTest_above (z : ℝ) : IsTest {0} z 1 (above z) where
  mono h g hhg := by
    have h0 : ∀ x, h x ≤ g x := hhg
    have h1 : (h 0 : ℝ) ≤ g 0 := Int.cast_le.2 (h0 0)
    change (if z ≤ (h 0 : ℝ) then (1 : ℝ) else 0) ≤ if z ≤ (g 0 : ℝ) then (1 : ℝ) else 0
    by_cases h2 : z ≤ (h 0 : ℝ)
    · rw [if_pos h2, if_pos (h2.trans h1)]
    · rw [if_neg h2]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  nonneg h := by
    unfold above
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  le_one h := by
    unfold above
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  sites h g e := by
    unfold above
    rw [e 0 (Finset.mem_singleton_self 0)]
  one h h1 := by
    have h2 := h1 0 (Finset.mem_singleton_self 0)
    exact if_pos (by linarith)
  zero h h1 := by
    have h2 := h1 0 (Finset.mem_singleton_self 0)
    exact if_neg (not_le.2 (by linarith))

/-- **The size of the fluctuations for every rule of the family**, from the squeeze and from the
bound for exclusion processes. -/
theorem sizeOfGrowth_of (h1 : EquilibriumSqueeze) (h2 : SizeFromJ) (h3 : Variance.SizeBound) :
    SizeOfGrowth := by
  intro m c k hc hk
  obtain ⟨c', hcc, h4⟩ := h1 m c k 1 hc hk one_pos
  obtain ⟨C, _, h5⟩ := h3
  have hc' : 0 ≤ c' := hc.trans hcc
  refine ⟨5 * (√(1 + 2 * c') * C) + 12, fun T hT ↦ ?_⟩
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  obtain ⟨N₁, h6⟩ := h4 T hT {0} 1 zero_le_one (Finset.singleton_nonempty 0)
  obtain ⟨N₂, hN₂, h7⟩ := h5 T hT
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := hN₂.trans_le hN2
  have h9 :=
    (h6 N hN1 (above 0) (above (T / 2)) (isTest_above 0) (isTest_above (T / 2))).2
  have e : ∑ x ∈ ({0} : Finset ℤ), √|(x : ℝ)| = 0 := by simp
  rw [e] at h9
  have h10 := h2 N m c k T hN0 hc hk hT0
  have h12 := h2 N m c' 0 T hN0 hc' le_rfl hT0
  have h13 : boxSize N (grow N m 0 0 c' 0) T ≤ √(1 + 2 * c') * C * T ^ (1 / 3 : ℝ) :=
    h7 N m hN2 c' hc'
  have h14 : 1 ≤ T ^ (1 / 3 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have h15 : boxSize N (grow N m 0 0 c k) T ≤ 5 * boxSize N (grow N m 0 0 c' 0) T + 12 := by
    linarith [h10.2, h12.1]
  calc boxSize N (grow N m 0 0 c k) T
      ≤ 5 * (√(1 + 2 * c') * C * T ^ (1 / 3 : ℝ)) + 12 * T ^ (1 / 3 : ℝ) := by linarith
    _ = (5 * (√(1 + 2 * c') * C) + 12) * T ^ (1 / 3 : ℝ) := by ring

end FiniteRangeExclusion.Growth
