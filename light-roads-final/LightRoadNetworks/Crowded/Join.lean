/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Cells
public import LightRoadNetworks.Report
/-!
# Joining points in a ball

Any `n` points in a ball of radius `t` in `ℝ ^ d` lie in a compact connected subset of the ball of length at most
`t * (n / m + C * m ^ d)`, for every `m ≥ 1`. If there are many points, two of them are close to each other; join them and
leave one of them out.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {d : ℕ}

/-- The number of points in a ball beyond which two of them have distance less than the radius divided by `m`. -/
def packNumber (d m : ℕ) : ℕ := (4 * (d + 1) * m) ^ d

#report in theorem exists_dist_lt (Z : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (hm : 1 ≤ m) (hZ : ∀ z ∈ Z, dist z x ≤ t) (hc : packNumber d m < Z.card) :
    ∃ y ∈ Z, ∃ z ∈ Z, y ≠ z ∧ dist y z < t / m := by
  by_contra hcon
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < m := by linarith
  have h1 := card_le_of_separated Z x (r := t / m) (R := t) (div_pos ht hm1) ht.le hZ fun y hy z hz hne ↦ by
    by_contra h2
    exact hcon ⟨y, hy, z, hz, hne, not_le.1 h2⟩
  have h2 : 2 * t * (d + 1) / (t / m) + 2 ≤ 4 * (d + 1) * m := by
    have h3 : 2 * t * (d + 1) / (t / m) = 2 * (d + 1) * m := by
      rw [div_div_eq_mul_div, div_eq_iff ht.ne']
      ring
    have h4 : (1 : ℝ) ≤ (d + 1) * m := by
      have h5 : (1 : ℝ) ≤ d + 1 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      nlinarith
    rw [h3]
    nlinarith
  have h3 : (0 : ℝ) ≤ 2 * t * (d + 1) / (t / m) + 2 := by positivity
  have h4 : (Z.card : ℝ) ≤ packNumber d m := by
    refine h1.trans ((pow_le_pow_left₀ h3 h2 d).trans (le_of_eq ?_))
    unfold packNumber
    push_cast
    ring
  have h5 : Z.card ≤ packNumber d m := by exact_mod_cast h4
  exact absurd hc (not_lt.2 h5)

#report in /-- Adding one point `y` to a connected set by a segment to a point `z` of the set. -/
theorem exists_join_step {Y : Set (EuclideanSpace ℝ (Fin d))} (hYc : IsCompact Y) (hY : IsConnected Y)
    {x y z : EuclideanSpace ℝ (Fin d)} {t c e : ℝ} (hYb : Y ⊆ closedBall x t) (hy : dist y x ≤ t) (hz : z ∈ Y)
    (hc : 0 ≤ c) (he : dist y z ≤ e) (hYl : μH[1] Y ≤ ENNReal.ofReal c) :
    IsCompact (Y ∪ segment ℝ y z) ∧ IsConnected (Y ∪ segment ℝ y z) ∧ Y ∪ segment ℝ y z ⊆ closedBall x t ∧
      μH[1] (Y ∪ segment ℝ y z) ≤ ENNReal.ofReal (c + e) := by
  have hsc : IsCompact (segment ℝ y z) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hsn : IsConnected (segment ℝ y z) := (convex_segment y z).isConnected ⟨y, left_mem_segment ℝ y z⟩
  refine ⟨hYc.union hsc, hY.union ⟨z, hz, right_mem_segment ℝ y z⟩ hsn, union_subset hYb ?_, ?_⟩
  · exact (convex_closedBall x t).segment_subset (mem_closedBall.2 hy) (hYb hz)
  · refine (measure_union_le _ _).trans ?_
    rw [hausdorffMeasure_segment, edist_dist, ENNReal.ofReal_add hc (dist_nonneg.trans he)]
    exact add_le_add hYl (ENNReal.ofReal_le_ofReal he)

#report in /-- **Joining points in a ball**, with the exact count of the steps. -/
theorem exists_join_aux (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (n : ℕ) (Z : Finset (EuclideanSpace ℝ (Fin d))), Z.card = n + 1 → (∀ z ∈ Z, dist z x ≤ t) →
      ∃ Y : Set (EuclideanSpace ℝ (Fin d)), IsCompact Y ∧ IsConnected Y ∧ (Z : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y ∧
        Y ⊆ closedBall x t ∧ μH[1] Y ≤ ENNReal.ofReal (t * (n / m) + 2 * t * (min n (packNumber d m) : ℕ)) := by
  classical
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  intro n
  induction n with
  | zero =>
    intro Z hZ hb
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hZ
    refine ⟨{z}, isCompact_singleton, isConnected_singleton, (Finset.coe_singleton z).subset, ?_, ?_⟩
    · exact singleton_subset_iff.2 (mem_closedBall.2 (hb z (Finset.mem_singleton_self z)))
    · have h1 : μH[1] ({z} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        rw [← segment_same ℝ z, hausdorffMeasure_segment, edist_self]
      rw [h1]
      exact zero_le
  | succ n ih =>
    intro Z hZ hb
    have hmn : (0 : ℝ) ≤ (min n (packNumber d m) : ℕ) := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ t * (n / m) + 2 * t * (min n (packNumber d m) : ℕ) := by positivity
    by_cases hc : packNumber d m < Z.card
    · -- two points are close to each other
      obtain ⟨y, hy, z, hz, hne, hyz⟩ := exists_dist_lt Z x ht hm hb hc
      obtain ⟨Y, h1, h2, h3, h4, h5⟩ := ih (Z.erase y) (by rw [Finset.card_erase_of_mem hy, hZ, Nat.add_sub_cancel])
        fun w hw ↦ hb w (Finset.mem_of_mem_erase hw)
      have hzY : z ∈ Y := h3 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne.symm, hz⟩))
      obtain ⟨g1, g2, g3, g4⟩ := exists_join_step h1 h2 h4 (hb y hy) hzY hc0 hyz.le h5
      refine ⟨_, g1, g2, ?_, g3, g4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · intro w hw
        by_cases hwy : w = y
        · rw [hwy]
          exact Or.inr (left_mem_segment ℝ y z)
        · exact Or.inl (h3 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hwy, Finset.mem_coe.1 hw⟩)))
      · have h6 : ((min n (packNumber d m) : ℕ) : ℝ) ≤ (min (n + 1) (packNumber d m) : ℕ) := by
          exact_mod_cast min_le_min_right _ (Nat.le_succ n)
        have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 2 * t)
        have h8 : t * (n / m) + t / m = t * ((n + 1 : ℕ) / m) := by
          push_cast
          ring
        rw [← h8]
        linarith
    · -- few points: join any two
      have h6 : n + 1 + 1 ≤ packNumber d m := by
        rw [← hZ]
        exact not_lt.1 hc
      obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.1 (by rw [hZ]; exact Nat.succ_lt_succ (Nat.succ_pos n) :
        1 < Z.card)
      obtain ⟨Y, h1, h2, h3, h4, h5⟩ := ih (Z.erase y) (by rw [Finset.card_erase_of_mem hy, hZ, Nat.add_sub_cancel])
        fun w hw ↦ hb w (Finset.mem_of_mem_erase hw)
      have hzY : z ∈ Y := h3 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne.symm, hz⟩))
      have hyz : dist y z ≤ 2 * t := by
        have h7 := dist_triangle_right y z x
        linarith [hb y hy, hb z hz]
      obtain ⟨g1, g2, g3, g4⟩ := exists_join_step h1 h2 h4 (hb y hy) hzY hc0 hyz h5
      refine ⟨_, g1, g2, ?_, g3, g4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · intro w hw
        by_cases hwy : w = y
        · rw [hwy]
          exact Or.inr (left_mem_segment ℝ y z)
        · exact Or.inl (h3 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hwy, Finset.mem_coe.1 hw⟩)))
      · rw [min_eq_left ((Nat.le_succ n).trans ((Nat.le_succ _).trans h6)), min_eq_left ((Nat.le_succ _).trans h6)]
        have h8 : t * (n / m) ≤ t * ((n + 1 : ℕ) / m) := by
          refine mul_le_mul_of_nonneg_left ?_ ht.le
          refine div_le_div_of_nonneg_right ?_ hm1.le
          push_cast
          linarith
        push_cast at h8 ⊢
        linarith

/-- The constant in `exists_join`. -/
def joinConst (d : ℕ) : ℕ := 2 * (4 * (d + 1)) ^ d

#report in /-- **Joining points in a ball.** -/
theorem exists_join (Z : Finset (EuclideanSpace ℝ (Fin d))) (hZ : Z.Nonempty) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) (hb : ∀ z ∈ Z, dist z x ≤ t) :
    ∃ Y : Set (EuclideanSpace ℝ (Fin d)), IsCompact Y ∧ IsConnected Y ∧ (Z : Set (EuclideanSpace ℝ (Fin d))) ⊆ Y ∧
      Y ⊆ closedBall x t ∧ μH[1] Y ≤ ENNReal.ofReal (t * (Z.card / m + joinConst d * m ^ d)) := by
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨n, hn⟩ : ∃ n, Z.card = n + 1 := ⟨Z.card - 1, (Nat.succ_pred_eq_of_pos hZ.card_pos).symm⟩
  obtain ⟨Y, h1, h2, h3, h4, h5⟩ := exists_join_aux x ht hm n Z hn hb
  refine ⟨Y, h1, h2, h3, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h6 : ((min n (packNumber d m) : ℕ) : ℝ) ≤ (4 * (d + 1)) ^ d * m ^ d := by
    have h7 : ((min n (packNumber d m) : ℕ) : ℝ) ≤ packNumber d m := by exact_mod_cast min_le_right _ _
    refine h7.trans (le_of_eq ?_)
    unfold packNumber
    push_cast
    rw [mul_pow]
  have h8 : (n : ℝ) / m ≤ Z.card / m := by
    refine div_le_div_of_nonneg_right ?_ hm1.le
    rw [hn]
    push_cast
    linarith
  have h9 : (joinConst d : ℝ) = 2 * (4 * (d + 1)) ^ d := by
    unfold joinConst
    push_cast
    ring
  rw [h9]
  have h10 := mul_le_mul_of_nonneg_left h8 ht.le
  have h11 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 2 * t)
  linarith

end LightRoadNetworks
