/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.Total
public import LightRoadNetworks.Report
/-!
# The theorem on light networks, from its three parts

The network for the number `ε` is the one of `exists_network` for a fixed multiple `κ * ε`. This makes the stretch exactly
`1 + ε` and changes the length by the constant factor `κ ^ (-d / 2)`.
-/

@[expose] public section

namespace LightRoadNetworks

#report in /-- **The last step.** The theorem on light networks follows from the theorem of Jones and Okikiolu, the count at crowded places
and the choice of the places for roads. -/
theorem finalStep : FinalStep := by
  classical
  intro hJ hA hB d hd
  obtain ⟨ε₀, hε₀, C, hC, h⟩ := exists_network hd hJ hA hB
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min ε₀ (1 / (C + 1)) := ⟨_, rfl⟩
  have hC1 : 0 < C + 1 := by linarith
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact lt_min hε₀ (by positivity)
  have hκ1 : κ ≤ ε₀ := by
    rw [hκ]
    exact min_le_left _ _
  have hκ2 : C * κ ≤ 1 := by
    have h1 : κ ≤ 1 / (C + 1) := by
      rw [hκ]
      exact min_le_right _ _
    rw [le_div_iff₀ hC1] at h1
    linarith
  have hκd : 0 < κ ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hκ0 _
  refine ⟨C * κ ^ (-(d : ℝ) / 2) + 1, by positivity, fun P ε hε hε1 ↦ ?_⟩
  have hεd : 0 < ε ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have hmst : 0 ≤ mstLength P := by
    refine Real.sInf_nonneg ?_
    rintro l ⟨T, -, rfl⟩
    exact finsum_nonneg fun e ↦ finsum_nonneg fun _ ↦ edgeLength_nonneg _
  by_cases hP : P.Nontrivial
  · -- the number `θ` with `θ ^ 2 = κ * ε`
    have hκε : 0 < κ * ε := mul_pos hκ0 hε
    have hθ2 : Real.sqrt (κ * ε) ^ 2 = κ * ε := Real.sq_sqrt hκε.le
    obtain ⟨S, hS, hL⟩ := h P hP (Real.sqrt (κ * ε)) (Real.sqrt_pos.2 hκε) (by
      rw [hθ2]
      have h1 := mul_le_mul_of_nonneg_left (hε1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hκ0.le
      linarith)
    refine ⟨S, fun a ha b hb ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hS a ha b hb
      refine ⟨w, hw.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
      rw [hθ2]
      have h1 := mul_le_mul_of_nonneg_right hκ2 hε.le
      linarith
    · have h1 : (Real.sqrt (κ * ε) ^ d)⁻¹ = κ ^ (-(d : ℝ) / 2) * ε ^ (-(d : ℝ) / 2) := by
        rw [← Real.mul_rpow hκ0.le hε.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκε.le,
          ← Real.rpow_neg hκε.le]
        congr 1
        ring
      rw [h1] at hL
      refine hL.trans ?_
      have h2 : 0 ≤ ε ^ (-(d : ℝ) / 2) * mstLength P := mul_nonneg hεd.le hmst
      linarith
  · -- at most one point: the empty network
    refine ⟨∅, fun a ha b hb ↦ ?_, ?_⟩
    · have hab : a = b := by
        by_contra hne
        exact hP ⟨a, Finset.mem_coe.2 ha, b, Finset.mem_coe.2 hb, hne⟩
      rw [← hab]
      obtain ⟨w, hw⟩ := HasWay.refl (∅ : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) a
      exact ⟨w, by rwa [dist_self, mul_zero]⟩
    · rw [Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (by positivity) hεd.le) hmst

end LightRoadNetworks
