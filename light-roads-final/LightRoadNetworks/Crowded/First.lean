/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Statement
public import LightRoadNetworks.Crowded.Surgery
public import LightRoadNetworks.Crowded.Minimal
public import LightRoadNetworks.Report
/-!
# The first bound: net points at crowded places

At a crowded place every connected set that contains the net is long, so a part of it can be cut out if only the points of
a much coarser net have to stay. So the least length for the net falls by a definite amount, and these amounts add up to at
most the number of the depths times the length.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {d : ℕ}

/-- The constant in the definition of crowded places. -/
def crowdConst (d : ℕ) : ℕ := 2 * longConst d

/-- How many balls of radius `17 * 2 ^ j` around the points of one net have a point in common. -/
def overlap (d : ℕ) : ℕ := (36 * (d + 1)) ^ d

variable {P : Finset (EuclideanSpace ℝ (Fin d))} {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))}

#report in theorem crowdConst_eq (d : ℕ) : (crowdConst d : ℝ) = 2 * longConst d := by
  unfold crowdConst
  push_cast
  ring

#report in /-- There are at least two net points near a crowded place. -/
theorem two_le_netCount {k : ℕ} {x : ℤ × EuclideanSpace ℝ (Fin d)} (hx : Crowded N (crowdConst d) k x) :
    2 ≤ netCount N (x.1 - k) x := by
  have hδ : (0 : ℝ) < 2 ^ (x.1 - k) := zpow_pos (by norm_num) _
  have hδD : (2 : ℝ) ^ (x.1 - k) ≤ 2 ^ x.1 := by
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have h1 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith
  have hL1 : (1 : ℝ) ≤ longConst d := by exact_mod_cast longConst_pos d
  have hx' : (crowdConst d : ℝ) * 2 ^ x.1 < netCount N (x.1 - k) x * 2 ^ (x.1 - k) := hx
  rw [crowdConst_eq] at hx'
  have h3 : (2 : ℝ) * 2 ^ (x.1 - k) < netCount N (x.1 - k) x * 2 ^ (x.1 - k) := by
    refine lt_of_le_of_lt ?_ hx'
    nlinarith
  have h4 : (2 : ℝ) < netCount N (x.1 - k) x := lt_of_mul_lt_mul_right h3 hδ.le
  have h5 : 2 < netCount N (x.1 - k) x := by exact_mod_cast h4
  exact h5.le

#report in /-- A connected set that contains the net is long near a crowded place. -/
theorem crowded_length (hN : IsNet P N) {k : ℕ} {x : ℤ × EuclideanSpace ℝ (Fin d)}
    (hx : Crowded N (crowdConst d) k x) {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsConnected G) (hGc : IsCompact G)
    (hNG : (N (x.1 - k) : Set (EuclideanSpace ℝ (Fin d))) ⊆ G) :
    ENNReal.ofReal (netCount N (x.1 - k) x * 2 ^ (x.1 - k) / 2) ≤ μH[1] (G ∩ closedBall x.2 (17 * 2 ^ x.1)) ∧
      ENNReal.ofReal (longConst d * 2 ^ x.1) ≤ μH[1] (G ∩ closedBall x.2 (17 * 2 ^ x.1)) := by
  have hD : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
  have hδ : (0 : ℝ) < 2 ^ (x.1 - k) := zpow_pos (by norm_num) _
  have hδD : (2 : ℝ) ^ (x.1 - k) ≤ 2 ^ x.1 := by
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    have h1 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith
  have hx' : (crowdConst d : ℝ) * 2 ^ x.1 < netCount N (x.1 - k) x * 2 ^ (x.1 - k) := hx
  rw [crowdConst_eq] at hx'
  have h2 := two_le_netCount hx
  have h6 := card_mul_le_length_of_separated hG.isPreconnected hGc.measurableSet
    ((N (x.1 - k)).filter fun y ↦ dist y x.2 ≤ 16 * 2 ^ x.1)
    (fun y hy ↦ hNG (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1)) h2 hδ x.2
    (fun y hy ↦ (Finset.mem_filter.1 hy).2)
    (fun y hy z hz ↦ hN.separated _ y (Finset.mem_filter.1 hy).1 z (Finset.mem_filter.1 hz).1)
  have h7 : G ∩ closedBall x.2 (16 * 2 ^ x.1 + 2 ^ (x.1 - k) / 2) ⊆ G ∩ closedBall x.2 (17 * 2 ^ x.1) := by
    refine inter_subset_inter_right G (closedBall_subset_closedBall ?_)
    linarith
  have h8 : ENNReal.ofReal (netCount N (x.1 - k) x * 2 ^ (x.1 - k) / 2) ≤
      μH[1] (G ∩ closedBall x.2 (17 * 2 ^ x.1)) := by
    refine le_trans (le_of_eq ?_) (h6.trans (measure_mono h7))
    rw [mul_div_assoc]
    rfl
  refine ⟨h8, (ENNReal.ofReal_le_ofReal ?_).trans h8⟩
  linarith

#report in /-- At most `overlap d` balls of radius `17 * 2 ^ j` around points of one net have a common point. -/
theorem card_le_overlap (hN : IsNet P N) (j : ℤ) (z : EuclideanSpace ℝ (Fin d))
    (u : Finset (ℤ × EuclideanSpace ℝ (Fin d))) (hu : ∀ x ∈ u, x.1 = j ∧ x.2 ∈ N j) {R : ℝ} (hR : R ≤ 17 * 2 ^ j)
    (hz : ∀ x ∈ u, dist z x.2 ≤ R) : u.card ≤ overlap d := by
  classical
  have hD : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have hinj : Set.InjOn (fun x : ℤ × EuclideanSpace ℝ (Fin d) ↦ x.2) (u : Set (ℤ × EuclideanSpace ℝ (Fin d))) := by
    intro x hx y hy hxy
    exact Prod.ext ((hu x (Finset.mem_coe.1 hx)).1.trans (hu y (Finset.mem_coe.1 hy)).1.symm) hxy
  have h1 := card_le_of_separated (u.image fun x ↦ x.2) z (r := 2 ^ j) (R := 17 * 2 ^ j) hD (by linarith)
    (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [dist_comm]
      exact (hz x hx).trans hR)
    (fun y hy y' hy' ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
      exact hN.separated j _ (hu x hx).2 _ (hu x' hx').2)
  rw [Finset.card_image_of_injOn hinj] at h1
  have h2 : 2 * (17 * 2 ^ j) * (d + 1) / 2 ^ j + 2 ≤ (36 * (d + 1) : ℝ) := by
    have h3 : 2 * (17 * 2 ^ j) * (d + 1) / 2 ^ j = (34 * (d + 1) : ℝ) := by
      rw [div_eq_iff hD.ne']
      ring
    have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [h3]
    linarith
  have h5 : (u.card : ℝ) ≤ (overlap d : ℕ) := by
    refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 d).trans (le_of_eq ?_))
    unfold overlap
    push_cast
    ring
  exact_mod_cast h5

/-- The least length for the net `N j`, as a real number. -/
noncomputable def netLength (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (j : ℤ) : ℝ :=
  (minLength (N j : Set (EuclideanSpace ℝ (Fin d)))).toReal

section NetLength

variable {K : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ}

#report in theorem minLength_net_le (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM : μH[1] K ≤ ENNReal.ofReal M) (j : ℤ) :
    minLength (N j : Set (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal M :=
  (minLength_le hK hKc fun _ hy ↦ hPK (Finset.mem_coe.2 (hN.subset j (Finset.mem_coe.1 hy)))).trans hM

#report in theorem netLength_le (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM0 : 0 ≤ M) (hM : μH[1] K ≤ ENNReal.ofReal M) (j : ℤ) :
    netLength N j ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM0 (minLength_net_le hN hK hKc hPK hM j)

#report in theorem netLength_antitone (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM : μH[1] K ≤ ENNReal.ofReal M) : Antitone (netLength N) := by
  intro i j hij
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minLength_net_le hN hK hKc hPK hM i)) ?_
  exact minLength_mono fun y hy ↦ Finset.mem_coe.2 (hN.anti i j hij (Finset.mem_coe.1 hy))

#report in /-- **The crowded parts are paid by the fall of the least length.** Let `F` be a finite set of places that are crowded at
depth `k`, with classes at most `J` and depths that stay above `l`. For every `η > 0` there is a compact connected set `G`
that contains `N l` such that the length of `G` in the balls of radius `17 * 2 ^ j` around the places is at most a constant
times the fall of the least length from `N l` to `N (J + 7)`, plus `η`. -/
theorem exists_paying_set (hd : 1 ≤ d) (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM : μH[1] K ≤ ENNReal.ofReal M) {k : ℕ} {l J : ℤ}
    (hlJ : l ≤ J + 7) (F : Finset (ℤ × EuclideanSpace ℝ (Fin d)))
    (hF : ∀ x ∈ F, x.1 ≤ J ∧ l ≤ x.1 - k ∧ Crowded N (crowdConst d) k x) {η : ℝ} (hη : 0 < η) :
    ∃ G : Set (EuclideanSpace ℝ (Fin d)), IsConnected G ∧ IsCompact G ∧ μH[1] G ≠ ∞ ∧
      (N l : Set (EuclideanSpace ℝ (Fin d))) ⊆ G ∧
      (μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1))).toReal ≤
        2 * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) * (netLength N l - netLength N (J + 7) + η) := by
  have hfin : ∀ j, minLength (N j : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ := fun j ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (minLength_net_le hN hK hKc hPK hM j)
  have hη' : ENNReal.ofReal η ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hη
  obtain ⟨G, g1, g2, g3, g4⟩ := exists_near_minLength (hfin l) hη'
  have hGl : μH[1] G ≠ ∞ := ne_top_of_lt g4
  have hsub : ∀ j, l ≤ j → (N j : Set (EuclideanSpace ℝ (Fin d))) ⊆ G := fun j hj y hy ↦
    g3 (Finset.mem_coe.2 (hN.anti l j hj (Finset.mem_coe.1 hy)))
  obtain ⟨G', f1, f2, f3, f4, f5⟩ := exists_shorter hd g2 g1 hGl J F (fun x hx ↦ (hF x hx).1)
    (fun x hx ↦ (crowded_length hN (hF x hx).2.2 g2 g1 (hsub _ (hF x hx).2.1)).2) (N (J + 7)) (hsub _ hlJ)
    (hN.separated (J + 7))
  refine ⟨G, g2, g1, hGl, g3, ?_⟩
  have hG'l : μH[1] G' ≠ ∞ := ne_top_of_le_ne_top hGl f4
  have hEl : μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1)) ≠ ∞ :=
    ne_top_of_le_ne_top hGl (measure_mono (iUnion₂_subset fun x _ ↦ inter_subset_left))
  have hBf : ∀ a : ℝ≥0∞, a ≠ ∞ → 2 * (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * a ≠ ∞ := fun a ha ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) ha
  -- everything as real numbers
  have h1 := ENNReal.toReal_mono (hBf _ hGl) f5
  rw [ENNReal.toReal_add (hBf _ hG'l) hEl] at h1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h1
  have h2 : (μH[1] G).toReal ≤ netLength N l + η := by
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin l, ENNReal.ofReal_ne_top⟩) g4.le
    rwa [ENNReal.toReal_add (hfin l) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h3
  have h4 : netLength N (J + 7) ≤ (μH[1] G').toReal := ENNReal.toReal_mono hG'l (minLength_le f2 f1 f3)
  have h5 : (0 : ℝ) ≤ 2 * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h2 h5
  have h7 := mul_le_mul_of_nonneg_left h4 h5
  linarith

#report in /-- The first bound for the places of one class. -/
theorem sum_netCount_class_le (hd : 1 ≤ d) (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM : μH[1] K ≤ ENNReal.ofReal M) (k : ℕ) (j : ℤ)
    (F : Finset (ℤ × EuclideanSpace ℝ (Fin d)))
    (hF : ∀ x ∈ F, x.1 = j ∧ x.2 ∈ N j ∧ Crowded N (crowdConst d) k x) :
    ∑ x ∈ F, (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k) ≤
      4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) *
        (netLength N (j - k) - netLength N (j - k + (k + 7 : ℕ))) := by
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hj7 : j - k + ((k + 7 : ℕ) : ℤ) = j + 7 := by
    push_cast
    ring
  rw [hj7]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hB : (0 : ℝ) ≤ 4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) := by positivity
  have hη1 : 0 < η / (4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) + 1) := by positivity
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_paying_set hd hN hK hKc hPK hM (k := k) (l := j - k) (J := j) (by linarith) F
    (fun x hx ↦ ⟨(hF x hx).1.le, by rw [(hF x hx).1], (hF x hx).2.2⟩) hη1
  have hEl : μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1)) ≠ ∞ :=
    ne_top_of_le_ne_top g3 (measure_mono (iUnion₂_subset fun x _ ↦ inter_subset_left))
  have h1 : ∑ x ∈ F, μH[1] (G ∩ closedBall x.2 (17 * 2 ^ x.1)) ≤
      (overlap d : ℕ) * μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1)) := by
    refine sum_measure_le _ F _ (fun x _ ↦ g2.measurableSet.inter measurableSet_closedBall) _ fun z u hu hz ↦ ?_
    refine card_le_overlap hN j z u (fun x hx ↦ ⟨(hF x (hu hx)).1, (hF x (hu hx)).2.1⟩) (le_refl _) fun x hx ↦ ?_
    have h2 := mem_closedBall.1 (hz x hx).2
    rwa [(hF x (hu hx)).1] at h2
  have h3 : ∑ x ∈ F, ENNReal.ofReal (netCount N (x.1 - k) x * 2 ^ (x.1 - k) / 2) ≤
      (overlap d : ℕ) * μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1)) := by
    refine le_trans (Finset.sum_le_sum fun x hx ↦ ?_) h1
    refine (crowded_length hN (hF x hx).2.2 g1 g2 ?_).1
    rw [(hF x hx).1]
    exact g4
  have h4 : ∀ x ∈ F, (0 : ℝ) ≤ netCount N (x.1 - k) x * 2 ^ (x.1 - k) / 2 := fun x _ ↦ by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg h4] at h3
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hEl) h3
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg h4), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Finset.sum_div] at h5
  have h6 : (0 : ℝ) ≤ overlap d := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left g5 h6
  have h8 : 4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) *
      (η / (4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

#report in /-- **The first bound.** -/
theorem sum_netCount_le (hd : 1 ≤ d) (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM0 : 0 ≤ M) (hM : μH[1] K ≤ ENNReal.ofReal M) (k : ℕ)
    (F : Finset (ℤ × EuclideanSpace ℝ (Fin d))) (hF : ∀ x ∈ F, x.2 ∈ N x.1 ∧ Crowded N (crowdConst d) k x) :
    ∑ x ∈ F, (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k) ≤
      8 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) * (k + 6) * M := by
  classical
  have hB : (0 : ℝ) ≤ 4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) := by positivity
  have h1 : ∑ x ∈ F, (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k) =
      ∑ j ∈ F.image fun x ↦ x.1, ∑ x ∈ F with x.1 = j, (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k) :=
    (Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image fun x ↦ x.1) (g := fun x ↦ x.1)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx) fun x ↦ (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k)).symm
  have h2 : ∀ j ∈ F.image fun x ↦ x.1, ∑ x ∈ F with x.1 = j, (netCount N (x.1 - k) x : ℝ) * 2 ^ (x.1 - k) ≤
      4 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) *
        (netLength N (j - k) - netLength N (j - k + (k + 7 : ℕ))) := by
    intro j _
    refine sum_netCount_class_le hd hN hK hKc hPK hM k j _ fun x hx ↦ ?_
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hx
    have h5 := hF x h3
    rw [h4] at h5
    exact ⟨h4, h5.1, h5.2⟩
  have hanti := netLength_antitone hN hK hKc hPK hM
  have h3 : ∑ j ∈ F.image fun x ↦ x.1, (netLength N (j - k) - netLength N (j - k + (k + 7 : ℕ))) ≤ (k + 7 : ℕ) * M := by
    have hanti' : Antitone fun j : ℤ ↦ netLength N (j - k) := fun a b hab ↦ hanti (by linarith)
    have h4 := sum_sub_shift_le hanti' (fun j ↦ ENNReal.toReal_nonneg) (fun j ↦ netLength_le hN hK hKc hPK hM0 hM _)
      (k + 7) (F.image fun x ↦ x.1)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) h4
    have h5 : j - (k : ℤ) + ((k + 7 : ℕ) : ℤ) = j + ((k + 7 : ℕ) : ℤ) - k := by ring
    rw [h5]
  rw [h1]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h3 hB).trans ?_
  push_cast
  have h6 : (k + 7 : ℝ) * M ≤ 2 * (k + 6) * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM0
    have h7 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h8 := mul_le_mul_of_nonneg_left h6 hB
  linarith

end NetLength

end LightRoadNetworks
