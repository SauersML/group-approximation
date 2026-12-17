/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Length
public import LightRoadNetworks.Crowded.Join
public import LightRoadNetworks.Report
/-!
# A good radius

Let `G` be a connected set of finite length that is long inside the ball of radius `34 * D` around one of its points. Then
for some radius `t` between `34 * D` and `35 * D` the points of `G` on the sphere of radius `t` can be joined inside the
ball by a set of at most half the length of `G` in the ball.

Suppose not. If `G` has length at least `L` in a ball, then on all slightly larger spheres `G` has so many points that a
little further out its length is at least `2 ^ d * L`. The steps in the radius become shorter by the factor `2` each time.
So the length grows beyond all bounds before the radius `35 * D` is reached.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {d : ℕ}

/-- How finely the points on a sphere are joined at the first step. -/
def fineness (d : ℕ) : ℕ := 560 * 2 ^ d

/-- The length in the ball, in units of the scale, from which on a good radius exists. -/
def longConst (d : ℕ) : ℕ := 140 * joinConst d * fineness d ^ d

#report in theorem fineness_pos (d : ℕ) : 1 ≤ fineness d := Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) d))

#report in theorem longConst_pos (d : ℕ) : 1 ≤ longConst d := by
  have h1 : 0 < joinConst d := Nat.mul_pos (by norm_num) (pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos d)) d)
  exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by norm_num) h1) (pow_pos (fineness_pos d) d))

/-- The radii that are used one after the other. -/
noncomputable def radiusStep (D : ℝ) (n : ℕ) : ℝ := 34 * D + D * (1 - (1 / 2) ^ n)

#report in theorem radiusStep_succ_sub (D : ℝ) (n : ℕ) : radiusStep D (n + 1) - radiusStep D n = D * (1 / 2) ^ (n + 1) := by
  unfold radiusStep
  ring

#report in /-- If the length of `G` in the ball of radius `t` is large and the sphere of radius `t` has few points of `G`, then `t` is a
good radius. -/
theorem exists_join_of_few {G : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    {W : Finset (EuclideanSpace ℝ (Fin d))} {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (ht35 : t ≤ 35 * D)
    (hW : (W.filter fun y ↦ dist y x ≤ 35 * D).card ≤ 1) {n : ℕ}
    (hfew : (G ∩ sphere x t).encard < ((2 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n : ℕ) : ℕ∞))
    (hlong : ENNReal.ofReal (longConst d * D * (2 ^ d) ^ n) ≤ μH[1] (G ∩ ball x t)) :
    ∃ Y : Set (EuclideanSpace ℝ (Fin d)), IsCompact Y ∧ IsConnected Y ∧ Y ⊆ closedBall x t ∧ G ∩ sphere x t ⊆ Y ∧
      (∀ w ∈ W, dist w x ≤ t → w ∈ Y) ∧ 2 * μH[1] Y ≤ μH[1] (G ∩ ball x t) := by
  classical
  have hfin : (G ∩ sphere x t).Finite := finite_of_encard_le_coe hfew.le
  let Z : Finset (EuclideanSpace ℝ (Fin d)) := (hfin.toFinset ∪ W.filter fun y ↦ dist y x ≤ t) ∪ {x}
  have hcard1 : hfin.toFinset.card + 1 ≤ 2 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n := by
    have h1 := hfew
    rw [← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard] at h1
    exact Nat.succ_le_of_lt (by exact_mod_cast h1)
  have hcard2 : (W.filter fun y ↦ dist y x ≤ t).card ≤ 1 := by
    refine (Finset.card_le_card fun y hy ↦ ?_).trans hW
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.trans ht35⟩
  have hcard : Z.card ≤ 2 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n + 1 := by
    have h1 : Z.card ≤ (hfin.toFinset ∪ W.filter fun y ↦ dist y x ≤ t).card + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]
    have h2 := Finset.card_union_le hfin.toFinset (W.filter fun y ↦ dist y x ≤ t)
    linarith
  have hZb : ∀ z ∈ Z, dist z x ≤ t := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (mem_sphere.1 (hfin.mem_toFinset.1 h).2).le
      · exact (Finset.mem_filter.1 h).2
    · rw [Finset.mem_singleton.1 h, dist_self]
      exact ht.le
  have hm : 1 ≤ fineness d * 2 ^ n := Nat.succ_le_of_lt (Nat.mul_pos (fineness_pos d) (pow_pos (by norm_num) n))
  obtain ⟨Y, h1, h2, h3, h4, h5⟩ := exists_join Z ⟨x, Finset.mem_union_right _ (Finset.mem_singleton_self x)⟩ x ht hm hZb
  refine ⟨Y, h1, h2, h4, ?_, ?_, ?_⟩
  · intro z hz
    exact h3 (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 hz))))
  · intro w hw hwt
    exact h3 (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, hwt⟩))))
  · -- the length of `Y`
    refine le_trans ?_ hlong
    refine (mul_le_mul' le_rfl h5).trans ?_
    have h20 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_ofNat]
    rw [h20, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- real numbers from here on
    have hf : (fineness d : ℝ) = 560 * 2 ^ d := by
      unfold fineness
      push_cast
      ring
    have hl : (longConst d : ℝ) = 140 * joinConst d * (fineness d : ℝ) ^ d := by
      unfold longConst
      push_cast
      ring
    have hL1 : (1 : ℝ) ≤ longConst d := by exact_mod_cast longConst_pos d
    have hp : (0 : ℝ) < 2 ^ d := by positivity
    have hq : (0 : ℝ) < 2 ^ n := by positivity
    have hpn : (1 : ℝ) ≤ (2 ^ d) ^ n := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hZr : (Z.card : ℝ) ≤ 4 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n := by
      have h6 : (Z.card : ℝ) ≤ 2 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n + 1 := by exact_mod_cast hcard
      have h7 : (1 : ℝ) ≤ 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n := by
        have g1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
        have g2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le g1 hL1) hpn) g2
      linarith
    have h8 : (Z.card : ℝ) / ((fineness d * 2 ^ n : ℕ) : ℝ) ≤ longConst d * (2 ^ d) ^ n / 140 := by
      have h9 : (0 : ℝ) < ((fineness d * 2 ^ n : ℕ) : ℝ) := by
        push_cast
        rw [hf]
        positivity
      rw [div_le_iff₀ h9]
      refine hZr.trans (le_of_eq ?_)
      push_cast
      rw [hf]
      ring
    have h10 : (joinConst d : ℝ) * ((fineness d * 2 ^ n : ℕ) : ℝ) ^ d = longConst d * (2 ^ d) ^ n / 140 := by
      push_cast
      rw [hl, mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]
      ring
    have h11 : t * ((Z.card : ℝ) / ((fineness d * 2 ^ n : ℕ) : ℝ) + joinConst d * ((fineness d * 2 ^ n : ℕ) : ℝ) ^ d) ≤
        35 * D * (longConst d * (2 ^ d) ^ n / 70) := by
      refine mul_le_mul ht35 ?_ ?_ (by linarith)
      · rw [h10]
        linarith
      · positivity
    calc 2 * (t * ((Z.card : ℝ) / ((fineness d * 2 ^ n : ℕ) : ℝ) +
          joinConst d * ((fineness d * 2 ^ n : ℕ) : ℝ) ^ d)) ≤ 2 * (35 * D * (longConst d * (2 ^ d) ^ n / 70)) :=
          mul_le_mul_of_nonneg_left h11 (by norm_num)
      _ = longConst d * D * (2 ^ d) ^ n := by ring

#report in /-- **A good radius.** -/
theorem exists_good_radius (hd : 1 ≤ d) {G : Set (EuclideanSpace ℝ (Fin d))} (hGl : μH[1] G ≠ ∞)
    {x : EuclideanSpace ℝ (Fin d)} {W : Finset (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hD : 0 < D)
    (hW : (W.filter fun y ↦ dist y x ≤ 35 * D).card ≤ 1)
    (hlong : ENNReal.ofReal (longConst d * D) ≤ μH[1] (G ∩ closedBall x (34 * D))) :
    ∃ t : ℝ, 34 * D < t ∧ t < 35 * D ∧ ∃ Y : Set (EuclideanSpace ℝ (Fin d)), IsCompact Y ∧ IsConnected Y ∧
      Y ⊆ closedBall x t ∧ G ∩ sphere x t ⊆ Y ∧ (∀ w ∈ W, dist w x ≤ t → w ∈ Y) ∧
      2 * μH[1] Y ≤ μH[1] (G ∩ ball x t) := by
  by_contra hcon
  have hL1 : (1 : ℝ) ≤ longConst d := by exact_mod_cast longConst_pos d
  have hhalf : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n ↦ by positivity
  -- the length grows by the factor `2 ^ d` in each step
  have key : ∀ n : ℕ, ENNReal.ofReal (longConst d * D * (2 ^ d) ^ n) ≤ μH[1] (G ∩ closedBall x (radiusStep D n)) := by
    intro n
    induction n with
    | zero =>
      have h1 : radiusStep D 0 = 34 * D := by
        unfold radiusStep
        ring
      rw [h1, pow_zero, mul_one]
      exact hlong
    | succ n ih =>
      have hsub := radiusStep_succ_sub D n
      have h0 : 34 * D ≤ radiusStep D n := by
        unfold radiusStep
        have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have h1 : radiusStep D (n + 1) < 35 * D := by
        unfold radiusStep
        have h2 := mul_pos hD (hhalf (n + 1))
        linarith
      -- every sphere in this range has many points of `G`
      have hmany : ∀ t ∈ Ioo (radiusStep D n) (radiusStep D (n + 1)),
          ((2 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n : ℕ) : ℕ∞) ≤
            ((G ∩ closedBall x (radiusStep D (n + 1))) ∩ (fun z ↦ dist z x) ⁻¹' {t}).encard := by
        intro t ht
        have ht1 : 34 * D < t := h0.trans_lt ht.1
        have ht2 : t < 35 * D := ht.2.trans h1
        by_contra hlt
        have h3 : (G ∩ closedBall x (radiusStep D (n + 1))) ∩ (fun z ↦ dist z x) ⁻¹' {t} = G ∩ sphere x t := by
          ext z
          constructor
          · rintro ⟨⟨h4, _⟩, h5⟩
            exact ⟨h4, h5⟩
          · rintro ⟨h4, h5⟩
            refine ⟨⟨h4, ?_⟩, h5⟩
            rw [mem_closedBall, mem_sphere.1 h5]
            exact ht.2.le
        rw [h3, not_le] at hlt
        obtain ⟨Y, g1, g2, g3, g4, g5, g6⟩ := exists_join_of_few hD (by linarith) ht2.le hW hlt
          (ih.trans (measure_mono (inter_subset_inter_right G (closedBall_subset_ball ht.1))))
        exact hcon ⟨t, ht1, ht2, Y, g1, g2, g3, g4, g5, g6⟩
      have h4 := card_mul_le_length (A := G ∩ closedBall x (radiusStep D (n + 1))) (LipschitzWith.dist_left x) hmany
      refine le_trans (le_of_eq ?_) h4
      rw [hsub, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      have h5 : (2 : ℝ) ^ n * (1 / 2) ^ (n + 1) = 1 / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        norm_num
      calc (longConst d : ℝ) * D * (2 ^ d) ^ (n + 1) =
          2 * 2 ^ d * longConst d * (2 ^ d) ^ n * D * (1 / 2) := by ring
        _ = 2 * 2 ^ d * longConst d * (2 ^ d) ^ n * D * (2 ^ n * (1 / 2) ^ (n + 1)) := by rw [h5]
        _ = 2 * 2 ^ d * longConst d * (2 ^ d) ^ n * 2 ^ n * (D * (1 / 2) ^ (n + 1)) := by ring
  -- so the length is not finite
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((μH[1] G).toReal / D) (by norm_num : (1 : ℝ) < 2)
  have h1 : ENNReal.ofReal (longConst d * D * (2 ^ d) ^ n) ≤ μH[1] G := (key n).trans (measure_mono inter_subset_left)
  have h2 : longConst d * D * (2 ^ d) ^ n ≤ (μH[1] G).toReal := by
    have h3 := ENNReal.toReal_mono hGl h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h3
  rw [div_lt_iff₀ hD] at hn
  have h4 : (2 : ℝ) ^ n ≤ (2 ^ d) ^ n := by
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have h5 : (2 : ℝ) ^ n * D ≤ longConst d * D * (2 ^ d) ^ n := by
    calc (2 : ℝ) ^ n * D ≤ (2 ^ d) ^ n * D := mul_le_mul_of_nonneg_right h4 hD.le
      _ = 1 * D * (2 ^ d) ^ n := by ring
      _ ≤ longConst d * D * (2 ^ d) ^ n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL1 hD.le) (by positivity)
  linarith

end LightRoadNetworks
