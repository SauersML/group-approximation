/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A place where a bounded function is hardly bent

A function `E` with values between `0` and `M` on an interval of the length `2 * L` cannot be bent
downwards everywhere by more than `8 * M / L ^ 2`.  For every step `lam` with `0 < lam ≤ L / 8`
there is a point `u`, at most `7 * L / 8` away from the middle of the interval, with
`2 * E u - E (u - lam) - E (u + lam) ≤ 8 * M / L ^ 2 * lam ^ 2` (`exists_small_bend`).
Nothing else is assumed about `E`, not even that it is continuous.

*Proof.*  Subtract the parabola that is `2 * M` high in the middle and zero at the ends.  The
difference is negative in the middle and not negative at the ends.  Take a point where it is close
to its infimum.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

theorem exists_small_bend {E : ℝ → ℝ} {c L M lam : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hE : ∀ v, |v - c| ≤ L → 0 ≤ E v ∧ E v ≤ M) (hl : 0 < lam) (hlL : lam ≤ L / 8) :
    ∃ u, |u - c| ≤ L - L / 8 ∧
      2 * E u - E (u - lam) - E (u + lam) ≤ 8 * M / L ^ 2 * lam ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 4 * M / L ^ 2 := ⟨_, rfl⟩
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos (by linarith) hL2
  have hκL : κ * L ^ 2 = 4 * M := by
    rw [hκ]
    exact div_mul_cancel₀ _ hL2.ne'
  have hκl : κ * lam ^ 2 ≤ M / 16 := by
    have h1 : lam ^ 2 ≤ (L / 8) ^ 2 := pow_le_pow_left₀ hl.le hlL 2
    have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
    have h3 : κ * (L / 8) ^ 2 = κ * L ^ 2 / 64 := by ring
    linarith
  -- the function minus the parabola
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ v, F v = E v - κ / 2 * (L ^ 2 - (v - c) ^ 2) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = F '' {v | |v - c| ≤ L} := ⟨_, rfl⟩
  have hc : c ∈ {v | |v - c| ≤ L} := by
    change |c - c| ≤ L
    rw [sub_self, abs_zero]
    exact hL.le
  have hS1 : S.Nonempty := by
    rw [hS]
    exact ⟨F c, c, hc, rfl⟩
  have hS2 : BddBelow S := by
    refine ⟨-(κ / 2 * L ^ 2), ?_⟩
    rw [hS]
    rintro _ ⟨v, hv, rfl⟩
    have h1 := (hE v hv).1
    have h2 : 0 ≤ κ / 2 * (v - c) ^ 2 := by positivity
    have h3 : κ / 2 * (L ^ 2 - (v - c) ^ 2) = κ / 2 * L ^ 2 - κ / 2 * (v - c) ^ 2 := by ring
    rw [hF, h3]
    linarith
  have hS3 : ∀ v, |v - c| ≤ L → sInf S ≤ F v := fun v hv ↦
    csInf_le hS2 (by
      rw [hS]
      exact ⟨v, hv, rfl⟩)
  -- a point close to the infimum
  obtain ⟨_, h1, h2⟩ := exists_lt_of_csInf_lt hS1
    (lt_add_of_pos_right (sInf S) (by positivity : 0 < κ * lam ^ 2 / 2))
  rw [hS] at h1
  obtain ⟨u, hu, rfl⟩ := h1
  have hu' : |u - c| ≤ L := hu
  have h3 : F u ≤ -M / 2 := by
    have h4 := hS3 c hc
    have h5 := (hE c hc).2
    rw [hF, sub_self] at h4
    have h6 : κ / 2 * (L ^ 2 - 0 ^ 2) = κ * L ^ 2 / 2 := by ring
    rw [h6] at h4
    linarith
  have h4 : |u - c| ≤ L - L / 8 := by
    have h5 := (hE u hu').1
    rw [hF] at h3
    have h6 : κ * (u - c) ^ 2 ≤ κ * (L ^ 2 * (3 / 4)) := by
      have h7 : κ / 2 * (L ^ 2 - (u - c) ^ 2) = κ * L ^ 2 / 2 - κ * (u - c) ^ 2 / 2 := by ring
      have h8 : κ * (L ^ 2 * (3 / 4)) = κ * L ^ 2 * (3 / 4) := by ring
      rw [h7] at h3
      rw [h8]
      linarith
    have h7 : (u - c) ^ 2 ≤ L ^ 2 * (3 / 4) := le_of_mul_le_mul_left h6 hκ0
    refine abs_le_of_sq_le_sq (h7.trans ?_) (by linarith)
    have h8 : (L - L / 8) ^ 2 = L ^ 2 * (49 / 64) := by ring
    rw [h8]
    linarith
  refine ⟨u, h4, ?_⟩
  have h5 : |u - lam - c| ≤ L := by
    have h6 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have h6 : |u + lam - c| ≤ L := by
    have h7 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩
  have h7 := hS3 _ h5
  have h8 := hS3 _ h6
  rw [hF] at h7 h8 h2
  have h9 : κ / 2 * (L ^ 2 - (u - lam - c) ^ 2) + κ / 2 * (L ^ 2 - (u + lam - c) ^ 2) =
      2 * (κ / 2 * (L ^ 2 - (u - c) ^ 2)) - κ * lam ^ 2 := by ring
  have h10 : 8 * M / L ^ 2 * lam ^ 2 = 2 * (κ * lam ^ 2) := by
    rw [hκ]
    ring
  rw [h10]
  linarith

end KExclusionFlux.KExclusion
