/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Nets
public import LightRoadNetworks.Report
/-!
# Sums of scales

If the places of one class are close to each other compared with their scale, then the sum of the scales `2 ^ j` over all
classes is at most a constant times the largest scale.
-/

@[expose] public section

namespace LightRoadNetworks.Places

#report in theorem sum_zpow_le (s : Finset ℤ) : ∀ n : ℤ, (∀ j ∈ s, j ≤ n) → ∑ j ∈ s, (2 : ℝ) ^ j ≤ 2 * 2 ^ n := by
  refine Finset.induction_on_max s ?_ ?_
  · intro n _
    rw [Finset.sum_empty]
    exact mul_nonneg two_pos.le (zpow_nonneg two_pos.le n)
  · intro a s h ih n hn
    have h1 := ih (a - 1) fun j hj ↦ by linarith [h j hj]
    have h2 : (2 : ℝ) ^ a = 2 * 2 ^ (a - 1) := by
      rw [← zpow_one_add₀ (two_ne_zero' ℝ)]
      congr 1
      ring
    have h3 : (2 : ℝ) ^ a ≤ 2 ^ n := zpow_le_zpow_right₀ one_le_two (hn a (Finset.mem_insert_self a s))
    rw [Finset.sum_insert fun h' ↦ lt_irrefl a (h a h')]
    linarith

#report in /-- If any two places of the same class have distance at most `K * 2 ^ j`, but at least `2 ^ j` if they are different, then the
sum of all scales is at most `C` times a bound for the scales. The constant depends on the space and on `K` only. -/
theorem exists_sum_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset (ℤ × E)) (X : ℝ), 0 ≤ X →
      (∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x ≠ y → (2 : ℝ) ^ x.1 ≤ dist x.2 y.2) →
      (∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → dist x.2 y.2 ≤ K * 2 ^ x.1) → (∀ x ∈ F, (2 : ℝ) ^ x.1 ≤ X) →
      ∑ x ∈ F, (2 : ℝ) ^ x.1 ≤ C * X := by
  classical
  obtain ⟨C, hC⟩ := exists_card_le_of_sep E K
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  refine ⟨2 * C, by linarith, fun F X hX h1 h2 h3 ↦ ?_⟩
  have h4 : ∀ j ∈ F.image Prod.fst, ∑ x ∈ F with x.1 = j, (2 : ℝ) ^ x.1 ≤ C * 2 ^ j := by
    intro j hj
    have hD : (0 : ℝ) < 2 ^ j := zpow_pos two_pos _
    obtain ⟨x₀, hx₀, hj'⟩ := Finset.mem_image.1 hj
    have h5 : (F.filter fun x ↦ x.1 = j).card ≤ C := by
      have h6 : ((F.filter fun x ↦ x.1 = j).image Prod.snd).card = (F.filter fun x ↦ x.1 = j).card := by
        refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
        have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        exact Prod.ext (hx'.trans hy'.symm) hxy
      rw [← h6]
      refine hC (2 ^ j) hD x₀.2 _ ?_ ?_
      · intro z hz
        obtain ⟨x, hx, hxz⟩ := Finset.mem_image.1 hz
        obtain ⟨hx, hxj⟩ := Finset.mem_filter.1 hx
        have h7 := h2 x hx x₀ hx₀ (hxj.trans hj'.symm)
        rwa [hxz, hxj] at h7
      · intro z hz w hw hne
        obtain ⟨x, hx, hxz⟩ := Finset.mem_image.1 hz
        obtain ⟨hx, hxj⟩ := Finset.mem_filter.1 hx
        obtain ⟨y, hy, hyw⟩ := Finset.mem_image.1 hw
        obtain ⟨hy, hyj⟩ := Finset.mem_filter.1 hy
        have h7 := h1 x hx y hy (hxj.trans hyj.symm) fun e ↦ hne (by rw [← hxz, ← hyw, e])
        rwa [hxz, hyw, hxj] at h7
    have h6 : ∑ x ∈ F with x.1 = j, (2 : ℝ) ^ x.1 = (F.filter fun x ↦ x.1 = j).card * 2 ^ j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]
    rw [h6]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h5) hD.le
  rw [← Finset.sum_fiberwise_of_maps_to fun x hx ↦ Finset.mem_image_of_mem Prod.fst hx]
  refine (Finset.sum_le_sum h4).trans ?_
  rw [← Finset.mul_sum]
  have h6 : ∑ j ∈ F.image Prod.fst, (2 : ℝ) ^ j ≤ 2 * X := by
    rcases (F.image Prod.fst).eq_empty_or_nonempty with h7 | h7
    · rw [h7, Finset.sum_empty]
      linarith
    · obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 ((F.image Prod.fst).max'_mem h7)
      have h8 := sum_zpow_le (F.image Prod.fst) ((F.image Prod.fst).max' h7) fun j hj ↦ Finset.le_max' _ j hj
      have h9 := h3 x hx
      rw [hx'] at h9
      linarith
  have h7 := mul_le_mul_of_nonneg_left h6 hC0
  linarith

end LightRoadNetworks.Places
