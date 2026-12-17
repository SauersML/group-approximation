/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Radius
public import LightRoadNetworks.Crowded.Replace
public import LightRoadNetworks.Report
/-!
# Crowded parts can be cut out

Let `G` be a compact connected set of finite length that is very long in some balls, of different sizes. Then a definite
part of the length of `G` in the union of these balls can be saved, by a connected set that still contains any given points
of `G` that are far from each other. The balls in which `G` is changed are chosen with Besicovitch's covering theorem.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {d : ℕ}

#report in /-- **Crowded parts can be cut out.** -/
theorem exists_shorter (hd : 1 ≤ d) {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsConnected G) (hGc : IsCompact G)
    (hGl : μH[1] G ≠ ∞) (J : ℤ) (F : Finset (ℤ × EuclideanSpace ℝ (Fin d))) (hF : ∀ p ∈ F, p.1 ≤ J)
    (hlong : ∀ p ∈ F, ENNReal.ofReal (longConst d * 2 ^ p.1) ≤ μH[1] (G ∩ closedBall p.2 (17 * 2 ^ p.1)))
    (W : Finset (EuclideanSpace ℝ (Fin d))) (hWG : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ G)
    (hW : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → (2 : ℝ) ^ (J + 7) ≤ dist v w) :
    ∃ G' : Set (EuclideanSpace ℝ (Fin d)), IsConnected G' ∧ IsCompact G' ∧
      (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ G' ∧ μH[1] G' ≤ μH[1] G ∧
      2 * (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * μH[1] G' +
        μH[1] (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1)) ≤
        2 * (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * μH[1] G := by
  classical
  have h2pos : ∀ j : ℤ, (0 : ℝ) < 2 ^ j := fun j ↦ zpow_pos (by norm_num) j
  have hL1 : (1 : ℝ) ≤ longConst d := by exact_mod_cast longConst_pos d
  have hEG : (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1)) ⊆ G := iUnion₂_subset fun p _ ↦ inter_subset_left
  rcases (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1)).eq_empty_or_nonempty with h0 | hne
  · refine ⟨G, hG, hGc, hWG, le_refl _, ?_⟩
    rw [h0, measure_empty, add_zero]
  -- a good radius at each point of the union
  have hgood : ∀ x ∈ ⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1), ∃ p : ℤ × EuclideanSpace ℝ (Fin d), p ∈ F ∧
      dist x p.2 ≤ 17 * 2 ^ p.1 ∧ ∃ t : ℝ, 34 * 2 ^ p.1 < t ∧ t < 35 * 2 ^ p.1 ∧
      ∃ Y : Set (EuclideanSpace ℝ (Fin d)), IsCompact Y ∧ IsConnected Y ∧ Y ⊆ closedBall x t ∧ G ∩ sphere x t ⊆ Y ∧
        (∀ w ∈ W, dist w x ≤ t → w ∈ Y) ∧ 2 * μH[1] Y ≤ μH[1] (G ∩ ball x t) := by
    intro x hx
    obtain ⟨p, hp, _, hxp⟩ := mem_iUnion₂.1 hx
    have hxp' : dist x p.2 ≤ 17 * 2 ^ p.1 := mem_closedBall.1 hxp
    have hWc : (W.filter fun y ↦ dist y x ≤ 35 * 2 ^ p.1).card ≤ 1 := by
      refine Finset.card_le_one.2 fun v hv w hw ↦ ?_
      by_contra hvw
      have h1 := hW v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 hvw
      have h2 := dist_triangle_right v w x
      have h3 := (Finset.mem_filter.1 hv).2
      have h4 := (Finset.mem_filter.1 hw).2
      have h5 : (2 : ℝ) ^ p.1 ≤ 2 ^ J := zpow_le_zpow_right₀ (by norm_num) (hF p hp)
      have h6 : (2 : ℝ) ^ (J + 7) = 128 * 2 ^ J := by
        rw [zpow_add₀ (by norm_num)]
        norm_num
        ring
      have h7 := h2pos J
      linarith
    have hlong' : ENNReal.ofReal (longConst d * 2 ^ p.1) ≤ μH[1] (G ∩ closedBall x (34 * 2 ^ p.1)) := by
      refine (hlong p hp).trans (measure_mono (inter_subset_inter_right G (closedBall_subset_closedBall' ?_)))
      rw [dist_comm]
      linarith
    obtain ⟨t, ht1, ht2, Y, hY⟩ := exists_good_radius hd hGl (h2pos p.1) hWc hlong'
    exact ⟨p, hp, hxp', t, ht1, ht2, Y, hY⟩
  choose! p hpF hpx t ht1 ht2 Y hY1 hY2 hY3 hY4 hY5 hY6 using hgood
  have htpos : ∀ x ∈ ⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1), 0 < t x := by
    intro x hx
    have h1 := ht1 x hx
    have h2 := h2pos (p x).1
    linarith
  -- Besicovitch's covering theorem
  let q : Besicovitch.BallPackage (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1) : Set (EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin d)) :=
    { c := fun z ↦ z.1
      r := fun z ↦ t z.1
      rpos := fun z ↦ htpos z.1 z.2
      r_bound := 35 * 2 ^ J
      r_le := fun z ↦ by
        have h1 := ht2 z.1 z.2
        have h2 : (2 : ℝ) ^ (p z.1).1 ≤ 2 ^ J := zpow_le_zpow_right₀ (by norm_num) (hF _ (hpF z.1 z.2))
        linarith }
  obtain ⟨s, hs1, hs2⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ (EuclideanSpace ℝ (Fin d)))
    (Besicovitch.isEmpty_satelliteConfig_multiplicity (EuclideanSpace ℝ (Fin d))) q
  have hcov : (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1)) ⊆ ⋃ i, ⋃ z ∈ s i, G ∩ ball z.1 (t z.1) := by
    intro x hx
    have h1 : x ∈ range q.c := ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hs2 h1)
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hi
    exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨z, hz, hEG hx, hxz⟩⟩
  have hN : Nonempty (Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, _⟩ := mem_iUnion.1 (hcov hx)
    exact ⟨i⟩
  -- one of the families carries its share of the length
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ μH[1] (⋃ z ∈ s i, G ∩ ball z.1 (t z.1))
  have hshare : μH[1] (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1)) ≤
      (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * μH[1] (⋃ z ∈ s i, G ∩ ball z.1 (t z.1)) := by
    refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hi j).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∀ u : Finset (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1) : Set (EuclideanSpace ℝ (Fin d))),
      (u : Set _) ⊆ s i → ∑ z ∈ u, μH[1] (G ∩ ball z.1 (t z.1)) ≤ μH[1] G := by
    intro u hu
    have h1 : (u : Set (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1) : Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint
        fun z ↦ G ∩ ball z.1 (t z.1) := by
      intro a ha b hb hab
      have h2 : Disjoint (closedBall a.1 (t a.1)) (closedBall b.1 (t b.1)) := hs1 i (hu ha) (hu hb) hab
      exact h2.mono (inter_subset_right.trans ball_subset_closedBall) (inter_subset_right.trans ball_subset_closedBall)
    refine (measure_biUnion_finset h1 fun z _ ↦ hGc.measurableSet.inter measurableSet_ball).ge.trans ?_
    exact measure_mono (iUnion₂_subset fun z _ ↦ inter_subset_left)
  -- this family is finite, because `G` is long in each of its balls
  have hfin : (s i).Finite := by
    by_contra hinf
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p₁, hp₁, hmin⟩ := F.exists_min_image (fun p ↦ p.1) ⟨p x, hpF x hx⟩
    have h1 : ENNReal.ofReal (longConst d * 2 ^ p₁.1) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (by linarith) (h2pos _)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h1 hGl
    obtain ⟨u, hu1, hu2⟩ := Set.Infinite.exists_subset_card_eq hinf n
    refine absurd hn (not_lt.2 (le_trans ?_ (hsum u hu1)))
    have h2 : ∀ z ∈ u, ENNReal.ofReal (longConst d * 2 ^ p₁.1) ≤ μH[1] (G ∩ ball z.1 (t z.1)) := by
      intro z _
      have h3 : (2 : ℝ) ^ p₁.1 ≤ 2 ^ (p z.1).1 := zpow_le_zpow_right₀ (by norm_num) (hmin _ (hpF z.1 z.2))
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h3 (by linarith))).trans
        ((hlong _ (hpF z.1 z.2)).trans (measure_mono (inter_subset_inter_right G ?_)))
      intro y hy
      have h4 := dist_triangle_right y z.1 (p z.1).2
      have h5 := mem_closedBall.1 hy
      have h6 := hpx z.1 z.2
      have h7 := ht1 z.1 z.2
      rw [mem_ball]
      linarith
    have h3 := Finset.card_nsmul_le_sum u _ _ h2
    rwa [hu2, nsmul_eq_mul] at h3
  -- replace `G` in these balls
  obtain ⟨G', g1, g2, g3, _, g5⟩ := exists_replace (W := (W : Set (EuclideanSpace ℝ (Fin d)))) hG hGc hWG
    (fun z : (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1) : Set (EuclideanSpace ℝ (Fin d))) ↦ z.1) (fun z ↦ t z.1)
    (fun z ↦ Y z.1) hfin.toFinset (fun z _ ↦ hEG z.2) (fun z _ ↦ htpos z.1 z.2)
    (fun a ha b hb hab ↦ hs1 i (hfin.mem_toFinset.1 ha) (hfin.mem_toFinset.1 hb) hab)
    (fun z _ ↦ hY1 z.1 z.2) (fun z _ ↦ hY2 z.1 z.2) (fun z _ ↦ hY3 z.1 z.2) (fun z _ ↦ hY4 z.1 z.2)
    (fun z _ w hw ↦ hY5 z.1 z.2 w hw.1 (mem_closedBall.1 hw.2))
  have hAle := hsum hfin.toFinset (by rw [hfin.coe_toFinset])
  have hAfin : ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) ≠ ∞ := ne_top_of_le_ne_top hGl hAle
  have hYA : 2 * ∑ z ∈ hfin.toFinset, μH[1] (Y z.1) ≤ ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ ↦ hY6 z.1 z.2
  have hU : μH[1] (⋃ z ∈ s i, G ∩ ball z.1 (t z.1)) ≤ ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) := by
    refine le_trans (measure_mono ?_) (measure_biUnion_finset_le hfin.toFinset fun z ↦ G ∩ ball z.1 (t z.1))
    refine iUnion₂_subset fun z hz ↦ ?_
    exact subset_biUnion_of_mem (u := fun z : (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1) :
      Set (EuclideanSpace ℝ (Fin d))) ↦ G ∩ ball z.1 (t z.1)) (Finset.mem_coe.2 (hfin.mem_toFinset.2 hz))
  have hsave : 2 * μH[1] G' + ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) ≤ 2 * μH[1] G := by
    refine ENNReal.le_of_add_le_add_right hAfin ?_
    calc 2 * μH[1] G' + ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) +
          ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) =
        2 * (μH[1] G' + ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1))) := by ring
      _ ≤ 2 * (μH[1] G + ∑ z ∈ hfin.toFinset, μH[1] (Y z.1)) := mul_le_mul' le_rfl g5
      _ = 2 * μH[1] G + 2 * ∑ z ∈ hfin.toFinset, μH[1] (Y z.1) := by ring
      _ ≤ 2 * μH[1] G + ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) := add_le_add le_rfl hYA
  refine ⟨G', g1, g2, g3, ?_, ?_⟩
  · have h1 : 2 * μH[1] G' ≤ 2 * μH[1] G := le_self_add.trans hsave
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h1
  · calc 2 * (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * μH[1] G' +
          μH[1] (⋃ p ∈ F, G ∩ closedBall p.2 (17 * 2 ^ p.1))
        ≤ 2 * (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * μH[1] G' +
          (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
            ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1)) :=
          add_le_add le_rfl (hshare.trans (mul_le_mul' le_rfl hU))
      _ = (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
            (2 * μH[1] G' + ∑ z ∈ hfin.toFinset, μH[1] (G ∩ ball z.1 (t z.1))) := by ring
      _ ≤ (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * (2 * μH[1] G) := mul_le_mul' le_rfl hsave
      _ = 2 * (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * μH[1] G := by ring

end LightRoadNetworks
