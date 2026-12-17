/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Window
public import LightRoadNetworks.Report
/-!
# Crowded places are paid for by the length

This file proves the statement `CrowdedPlaces`. The first bound is `sum_netCount_le`. For the second the scales are divided
into windows of `k` scales, where `k` is the depth, and in one window the places into types, according to the sum of their
weights. `sum_type_le` bounds the sums of the weights by the length of the crowded parts, and `exists_paying_set` bounds
this length by the fall of the least length of a connected set that contains the net.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {d : ℕ}

/-- The constant for one window. -/
noncomputable def windowConst (d B₀ : ℕ) : ℕ :=
  8 * countConst d * (2 * overlap d) * (2 * B₀ + 2 * d + 2) *
    (2 * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)))

section

variable {P : Finset (EuclideanSpace ℝ (Fin d))} {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))}
  {K : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ}

#report in /-- The second bound for the places of one window. -/
theorem sum_window_le (hd : 3 ≤ d) (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM : μH[1] K ≤ ENNReal.ofReal M) {c₁ : ℝ} (hc : 0 < c₁)
    (hc1 : c₁ ≤ 1 / (64 * d * (d + 1))) {B₀ : ℕ} (hB1 : 1 ≤ B₀)
    (hB : 16 * 16 ^ d * 2 ^ (d - 1) * (c₁⁻¹) ^ (d - 1) + c₁⁻¹ ≤ 2 ^ B₀) (i : ℕ) {φ : ℝ} (hφ : 0 < φ) (hφ2 : φ < 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hS1 : 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ φ * (c₁ * 2 ^ (-(i : ℤ))))
    (hS2 : φ * (c₁ * 2 ^ (-(i : ℤ))) < 4 * (2 : ℝ) ^ (-(k : ℤ))) {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hV : ∀ w ∈ V, ‖w‖ = 1) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w)
    {frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {o : Fin d}
    (hframe : ∀ w ∈ V, frame w o = w) (J : ℤ) (F : Finset (ℤ × EuclideanSpace ℝ (Fin d)))
    (hF : ∀ x ∈ F, J - k < x.1 ∧ x.1 ≤ J ∧ x.2 ∈ N x.1 ∧ Crowded N (crowdConst d) k x) :
    ∑ x ∈ F, c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 *
      ((roadBoxes P V frame o φ (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) (φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1)) (2 ^ x.1)
        x.2).ncard : ℝ) ≤
      windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ * (netLength N (J - 2 * k) - netLength N (J + 7)) := by
  classical
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hk0 : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hH : 0 < c₁ * (2 : ℝ) ^ (-(i : ℤ)) := mul_pos hc (zpow_pos (by norm_num) _)
  have hHc : c₁ * (2 : ℝ) ^ (-(i : ℤ)) ≤ c₁ := mul_le_of_le_one_right hc.le (two_zpow_neg_le_one i)
  have hφi : 0 < φ⁻¹ := inv_pos.2 hφ
  have hΦ : 0 < (φ⁻¹) ^ (d - 1) := pow_pos hφi _
  have hdd : d - 1 + 1 = d := Nat.sub_add_cancel hd1
  have hφd : (φ⁻¹) ^ (d - 1) * φ⁻¹ = (φ ^ d)⁻¹ := by rw [← pow_succ, hdd, inv_pow]
  have hKc0 : (0 : ℝ) ≤ windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hη1 : 0 < η / (windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ + 1) := div_pos hη (by linarith)
  -- a connected set that pays for the crowded parts
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_paying_set hd1 hN hK hKc hPK hM (k := k) (l := J - 2 * k) (J := J)
    (by linarith) F (fun x hx ↦ ⟨(hF x hx).2.1, by linarith [(hF x hx).1], (hF x hx).2.2.2⟩) hη1
  have hEm : MeasurableSet (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1)) :=
    F.measurableSet_biUnion fun x _ ↦ g2.measurableSet.inter measurableSet_closedBall
  have hEG : (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1)) ⊆ G := iUnion₂_subset fun x _ ↦ inter_subset_left
  -- the largest cubes
  obtain ⟨A, hA1, hA2⟩ := exists_nat_pow_near ((one_le_div hφ).2 hφ2.le) (one_lt_two : (1 : ℝ) < 2)
  have hA3 : 2 ^ A * φ ≤ 2 := (le_div_iff₀ hφ).1 hA1
  have hA4 : ∀ a : ℕ, 2 ^ a * φ ≤ 2 → a ≤ A := by
    intro a ha
    have h1 : (2 : ℝ) ^ a < 2 ^ (A + 1) := ((le_div_iff₀ hφ).2 ha).trans_lt hA2
    exact Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h1)
  -- the weights
  have hw : ∀ x : ℤ × EuclideanSpace ℝ (Fin d), ∃ (p : EuclideanSpace ℝ (Fin d) → ℝ)
      (κ : EuclideanSpace ℝ (Fin d) → ℕ), FullCells (placeNet N k x)
        (fun a ↦ cubeIndex (2 ^ a * (φ * (c₁ * 2 ^ (-(i : ℤ))) * 2 ^ x.1))) (fun a ↦ ((2 : ℝ) ^ a) ^ (d - 1)) A p κ :=
    fun x ↦ exists_fullCells (placeNet N k x) (fun a ↦ cubeIndex (2 ^ a * (φ * (c₁ * 2 ^ (-(i : ℤ))) * 2 ^ x.1)))
      (fun a b hab y z h ↦ cubeIndex_mono hab h) (fun a ↦ ((2 : ℝ) ^ a) ^ (d - 1)) (by
      change ((2 : ℝ) ^ 0) ^ (d - 1) = 1
      rw [pow_zero, one_pow]) (fun a ↦ pow_pos (pow_pos two_pos a) _) A
  choose p κ hp using hw
  have hT1 : ∀ x ∈ F, 1 ≤ ∑ v ∈ placeNet N k x, p x v := by
    intro x hx
    have h1 : x.2 ∈ placeNet N k x := by
      refine Finset.mem_filter.2 ⟨hN.anti _ _ (by linarith) (hF x hx).2.2.1, ?_⟩
      rw [dist_self]
      have h2 : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
      linarith
    refine le_trans ?_ ((hp x).cap_le_sum h1)
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  -- the types
  have hty : ∀ x ∈ F, ∃ u : ℕ, (φ⁻¹) ^ (d - 1) ≤ 2 ^ (u + 1) * ∑ v ∈ placeNet N k x, p x v ∧
      (u = 0 ∨ 2 ^ u * ∑ v ∈ placeNet N k x, p x v ≤ (φ⁻¹) ^ (d - 1)) := fun x hx ↦
    exists_type (zero_lt_one.trans_le (hT1 x hx))
  choose! u hu1 hu2 using hty
  have hcc0 : (0 : ℝ) ≤ countConst d := Nat.cast_nonneg _
  -- the boxes of one place
  have hone : ∀ x ∈ F, c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 *
      ((roadBoxes P V frame o φ (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) (φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1)) (2 ^ x.1)
        x.2).ncard : ℝ) ≤ 8 * countConst d * (φ ^ d)⁻¹ *
          (((2 : ℝ) ^ u x)⁻¹ * (2 ^ (x.1 - k) / 2 * ∑ v ∈ placeNet N k x, p x v)) := by
    intro x hx
    have hX : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
    have hT0 : 0 ≤ ∑ v ∈ placeNet N k x, p x v := zero_le_one.trans (hT1 x hx)
    have hhx : 0 < c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 := mul_pos hH hX
    have hss : φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) = φ * (c₁ * 2 ^ (-(i : ℤ))) * 2 ^ x.1 := by ring
    have hpx := hp x
    rw [← hss] at hpx
    have h1 := ncard_roadBoxes_le (P := P) (q := x.2) (D := 2 ^ x.1) hV hφ hφ2 hsep hframe hX hhx
      (by
        have g6 := mul_le_mul_of_nonneg_right (hHc.trans hc1) hX.le
        rwa [one_div_mul_eq_div] at g6) rfl
      (fun a ha haq ↦ by
        obtain ⟨y, hy, hay⟩ := hN.dense (x.1 - k) a ha
        rw [zpow_add_one₀ (by norm_num)] at hay
        have g6 : (2 : ℝ) ^ (x.1 - k) * 2 ≤ 2 ^ x.1 := by
          rw [← zpow_add_one₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by linarith)
        refine ⟨y, Finset.mem_filter.2 ⟨hy, ?_⟩, hay.trans ?_⟩
        · have g7 := dist_triangle_left y x.2 a
          linarith
        · rw [two_zpow_sub, hss]
          have g7 := mul_le_mul_of_nonneg_right hS1 hX.le
          linarith)
      (A := A) (by
        have g6 := mul_le_mul_of_nonneg_right hA3 hhx.le
        linarith) hpx
    -- the smaller of the two bounds
    have h2 : ((roadBoxes P V frame o φ (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) (φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1)) (2 ^ x.1)
        x.2).ncard : ℝ) ≤ countConst d * (φ⁻¹) ^ (d - 1) * (∑ v ∈ placeNet N k x, p x v) * ((2 : ℝ) ^ u x)⁻¹ := by
      rw [le_mul_inv_iff₀ (by positivity)]
      rcases hu2 x hx with h3 | h3
      · rw [h3, pow_zero, mul_one]
        exact h1.1
      · refine (mul_le_mul_of_nonneg_right h1.2 (by positivity)).trans ?_
        have g6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hcc0 hT0)
        linarith
    have h3 : c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 ≤ 8 * φ⁻¹ * (2 ^ (x.1 - k) / 2) := by
      rw [two_zpow_sub]
      have g6 := mul_le_mul_of_nonneg_right hS2.le (mul_nonneg hφi.le hX.le)
      have g7 : φ * (c₁ * 2 ^ (-(i : ℤ))) * (φ⁻¹ * 2 ^ x.1) = φ * φ⁻¹ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) := by ring
      rw [g7, mul_inv_cancel₀ hφ.ne', one_mul] at g6
      exact g6.trans (le_of_eq (by ring))
    refine (mul_le_mul h3 h2 (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← hφd]
    ring
  -- the sum over one type
  have htype : ∀ v ∈ F.image u, ∑ x ∈ F with u x = v, 2 ^ (x.1 - k) / 2 * ∑ y ∈ placeNet N k x, p x y ≤
      2 * overlap d * (B₀ + i * (d - 1) + v) * (μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1))).toReal := by
    intro v _
    have hFv : ∀ x ∈ F.filter fun x ↦ u x = v, x ∈ F := fun x hx ↦ (Finset.mem_filter.1 hx).1
    have hWin : IsWindow P N k G (F.filter fun x ↦ u x = v) :=
      { net := hN
        conn := g1
        comp := g2
        fin := g3
        sub := fun x hx y hy ↦ g4 (Finset.mem_coe.2 (hN.anti _ _ (by linarith [(hF x (hFv x hx)).1])
          (Finset.mem_coe.1 hy)))
        mem := fun x hx ↦ (hF x (hFv x hx)).2.2.1
        crowded := fun x hx ↦ (hF x (hFv x hx)).2.2.2
        close := fun x hx y hy ↦ by
          have h1 := Int.add_one_le_iff.2 (hF x (hFv x hx)).1
          have h2 := (hF y (hFv y hy)).2.1
          linarith }
    have hHi : (c₁ * (2 : ℝ) ^ (-(i : ℤ)))⁻¹ = c₁⁻¹ * 2 ^ i := by
      rw [mul_inv, zpow_neg, inv_inv, zpow_natCast]
    have h2b : (2 : ℝ) ^ (B₀ + i * (d - 1) + v) = 2 ^ B₀ * (2 ^ i) ^ (d - 1) * 2 ^ v := by
      rw [pow_add, pow_add, pow_mul]
    have hC0 : 0 ≤ 16 * 16 ^ d * 2 ^ (d - 1) * (c₁⁻¹) ^ (d - 1) := by positivity
    have hc0 : 0 ≤ c₁⁻¹ := (inv_pos.2 hc).le
    have h1 := sum_type_le hd hWin hφ hH rfl hS1 hS2 hA4 (p := p) (κ := κ) (fun x _ ↦ hp x) (u := v)
      (fun x hx ↦ by
        have g6 := hu1 x (hFv x hx)
        rwa [(Finset.mem_filter.1 hx).2] at g6)
      (b := B₀ + i * (d - 1) + v) (le_trans hB1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (by
        -- `2 ^ b * H ≥ 1`
        have g6 : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
        have g7 : (2 : ℝ) ^ i ≤ (2 ^ i) ^ (d - 1) :=
          le_self_pow₀ (one_le_pow₀ (by norm_num)) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) hd)).ne'
        have g8 : c₁⁻¹ * 2 ^ i ≤ 2 ^ (B₀ + i * (d - 1) + v) := by
          have g9 : c₁⁻¹ ≤ 2 ^ B₀ := (le_add_of_nonneg_left hC0).trans hB
          have g10 : c₁⁻¹ * 2 ^ i ≤ 2 ^ B₀ * (2 ^ i) ^ (d - 1) := mul_le_mul g9 g7 (by positivity) (by positivity)
          rw [h2b]
          exact g10.trans (le_mul_of_one_le_right (by positivity) g6)
        rw [← hHi] at g8
        have g9 := mul_le_mul_of_nonneg_right g8 hH.le
        rwa [inv_mul_cancel₀ hH.ne'] at g9)
      (by
        rw [hHi, h2b, mul_pow]
        have g6 : 16 * 16 ^ d * 2 ^ (d - 1) * (c₁⁻¹) ^ (d - 1) ≤ 2 ^ B₀ :=
          (le_add_of_nonneg_right hc0).trans hB
        have g7 := mul_le_mul_of_nonneg_right g6 (by positivity : (0 : ℝ) ≤ (2 ^ i) ^ (d - 1) * 2 ^ v)
        linarith only [g7]) hEm hEG
      (fun x hx y hy ↦ mem_iUnion₂.2 ⟨x, hFv x hx, hy⟩)
    refine h1.trans (le_of_eq ?_)
    have h3 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, h3]
  -- the sum over all types
  have hE0 : 0 ≤ (μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1))).toReal := ENNReal.toReal_nonneg
  have hsum : ∑ x ∈ F, ((2 : ℝ) ^ u x)⁻¹ * (2 ^ (x.1 - k) / 2 * ∑ v ∈ placeNet N k x, p x v) ≤
      2 * overlap d * (2 * B₀ + 2 * d + 2) * (1 + i) *
        (μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1))).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := u) (t := F.image u) fun x hx ↦ Finset.mem_image_of_mem _ hx]
    have h1 : ∀ v ∈ F.image u, ∑ x ∈ F with u x = v,
        ((2 : ℝ) ^ u x)⁻¹ * (2 ^ (x.1 - k) / 2 * ∑ y ∈ placeNet N k x, p x y) ≤
          2 * overlap d * (μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1))).toReal *
            (((2 : ℝ) ^ v)⁻¹ * (B₀ + i * (d - 1) + v)) := by
      intro v hv
      have h2 : ∑ x ∈ F with u x = v, ((2 : ℝ) ^ u x)⁻¹ * (2 ^ (x.1 - k) / 2 * ∑ y ∈ placeNet N k x, p x y) =
          ((2 : ℝ) ^ v)⁻¹ * ∑ x ∈ F with u x = v, 2 ^ (x.1 - k) / 2 * ∑ y ∈ placeNet N k x, p x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.1 hx).2]
      rw [h2]
      refine (mul_le_mul_of_nonneg_left (htype v hv) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : (0 : ℝ) ≤ B₀ + i * (d - 1) := add_nonneg (Nat.cast_nonneg _) (mul_nonneg hi0 (by linarith))
    have h3 := sum_linear_mul_le h2 (F.image u)
    have h4 : 2 * (B₀ + i * (d - 1) : ℝ) + 2 ≤ (2 * B₀ + 2 * d + 2) * (1 + i) := by
      have g6 : (0 : ℝ) ≤ B₀ * i := mul_nonneg (Nat.cast_nonneg _) hi0
      have g7 : (0 : ℝ) ≤ d := by linarith
      linarith
    have h5 : (0 : ℝ) ≤ 2 * overlap d * (μH[1] (⋃ x ∈ F, G ∩ closedBall x.2 (17 * 2 ^ x.1))).toReal :=
      mul_nonneg (by positivity) hE0
    refine (mul_le_mul_of_nonneg_left (h3.trans h4) h5).trans (le_of_eq ?_)
    ring
  -- together
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  have h1 : (0 : ℝ) ≤ 8 * countConst d * (φ ^ d)⁻¹ := by positivity
  have h2 : (0 : ℝ) ≤ 2 * overlap d * (2 * B₀ + 2 * d + 2) * (1 + i) := by positivity
  refine (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left g5 h2)) h1).trans ?_
  have h3 : (windowConst d B₀ : ℝ) = 32 * countConst d * overlap d * (2 * B₀ + 2 * d + 2) *
      Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)) := by
    unfold windowConst
    push_cast
    ring
  have h4 : windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ * (η / (windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    refine (le_of_eq (mul_comm _ η)).trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    exact le_add_of_nonneg_right zero_le_one
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl h4)
  generalize η / (windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ + 1) = ε
  rw [h3]
  ring

#report in /-- **The second bound.** -/
theorem sum_roadBoxes_le (hd : 3 ≤ d) (hN : IsNet P N) (hK : IsCompact K) (hKc : IsConnected K)
    (hPK : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hM0 : 0 ≤ M) (hM : μH[1] K ≤ ENNReal.ofReal M) {c₁ : ℝ}
    (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / (64 * d * (d + 1))) {B₀ : ℕ} (hB1 : 1 ≤ B₀)
    (hB : 16 * 16 ^ d * 2 ^ (d - 1) * (c₁⁻¹) ^ (d - 1) + c₁⁻¹ ≤ 2 ^ B₀) (i : ℕ) {φ : ℝ} (hφ : 0 < φ) (hφ2 : φ < 2)
    {k : ℕ} (hS1 : 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ φ * (c₁ * 2 ^ (-(i : ℤ))))
    (hS2 : φ * (c₁ * 2 ^ (-(i : ℤ))) < 4 * (2 : ℝ) ^ (-(k : ℤ))) {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hV : ∀ w ∈ V, ‖w‖ = 1) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → φ ≤ dist v w)
    {frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))} {o : Fin d}
    (hframe : ∀ w ∈ V, frame w o = w) (F : Finset (ℤ × EuclideanSpace ℝ (Fin d)))
    (hF : ∀ x ∈ F, x.2 ∈ N x.1 ∧ Crowded N (crowdConst d) k x) :
    ∑ x ∈ F, c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 *
      ((roadBoxes P V frame o φ (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) (φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1)) (2 ^ x.1)
        x.2).ncard : ℝ) ≤ 5 * windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ * M := by
  classical
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- the depth is at least `3`
  have hk3 : 3 ≤ k := by
    by_contra hcon
    have h1 : k ≤ 2 := Nat.lt_succ_iff.1 (not_le.1 hcon)
    have h2 : (2 : ℝ) ^ (-(2 : ℤ)) ≤ 2 ^ (-(k : ℤ)) := by
      refine zpow_le_zpow_right₀ (by norm_num) (neg_le_neg ?_)
      exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
    have h4 : c₁ * (2 : ℝ) ^ (-(i : ℤ)) ≤ c₁ := mul_le_of_le_one_right hc.le (two_zpow_neg_le_one i)
    have h5 : φ * (c₁ * 2 ^ (-(i : ℤ))) ≤ 2 * c₁ :=
      mul_le_mul hφ2.le h4 (mul_nonneg hc.le (zpow_pos (by norm_num) _).le) (by norm_num)
    have h6 : 1 / (64 * d * (d + 1)) ≤ (1 / 8 : ℝ) := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith
    have h7 : c₁ ≤ 1 / 8 := hc1.trans h6
    have h8 : 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * c₁ := hS1.trans h5
    have h9 : (1 / 4 : ℝ) ≤ 2 ^ (-(k : ℤ)) := h3.symm.le.trans h2
    linarith only [h7, h8, h9]
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk3
  have hk3' : (3 : ℤ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℤ) < k := by linarith
  have hKc0 : (0 : ℝ) ≤ windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ := by positivity
  have hanti := netLength_antitone hN hK hKc hPK hM
  -- the windows
  have hwin : ∀ a ∈ F.image fun x ↦ (x.1 - 1) / (k : ℤ), ∑ x ∈ F with (x.1 - 1) / (k : ℤ) = a,
      c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1 *
        ((roadBoxes P V frame o φ (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1) (φ * (c₁ * 2 ^ (-(i : ℤ)) * 2 ^ x.1)) (2 ^ x.1)
          x.2).ncard : ℝ) ≤
        windowConst d B₀ * (1 + i) * (φ ^ d)⁻¹ * (netLength N (k * (a - 1)) - netLength N (k * (a + (5 : ℕ) - 1))) := by
    intro a _
    refine (sum_window_le hd hN hK hKc hPK hM hc hc1 hB1 hB i hφ hφ2 hk1 hS1 hS2 hV hsep hframe (k * (a + 1)) _
      fun x hx ↦ ?_).trans (mul_le_mul_of_nonneg_left ?_ hKc0)
    · obtain ⟨hxF, hxa⟩ := Finset.mem_filter.1 hx
      have h1 : a * k ≤ x.1 - 1 := (Int.le_ediv_iff_mul_le hk0).1 hxa.ge
      have h2 : x.1 - 1 < (a + 1) * k := (Int.ediv_lt_iff_lt_mul hk0).1 (hxa.trans_lt (lt_add_one a))
      refine ⟨by linarith, ?_, (hF x hxF).1, (hF x hxF).2⟩
      refine Int.lt_add_one_iff.1 ?_
      linarith
    · have h1 : (k : ℤ) * (a + 1) - 2 * k = k * (a - 1) := by ring
      have h2 : netLength N (k * (a + (5 : ℕ) - 1)) ≤ netLength N (k * (a + 1) + 7) := by
        refine hanti ?_
        push_cast
        linarith
      rw [h1]
      linarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℤ × EuclideanSpace ℝ (Fin d) ↦ (x.1 - 1) / (k : ℤ))
    (t := F.image fun x ↦ (x.1 - 1) / (k : ℤ)) fun x hx ↦ Finset.mem_image_of_mem _ hx]
  refine (Finset.sum_le_sum hwin).trans ?_
  rw [← Finset.mul_sum]
  have h1 := sum_sub_shift_le (σ := fun a ↦ netLength N (k * (a - 1)))
    (fun a b hab ↦ hanti (mul_le_mul_of_nonneg_left (by linarith) hk0.le)) (fun a ↦ ENNReal.toReal_nonneg)
    (fun a ↦ netLength_le hN hK hKc hPK hM0 hM _) 5 (F.image fun x ↦ (x.1 - 1) / (k : ℤ))
  refine (mul_le_mul_of_nonneg_left h1 hKc0).trans (le_of_eq ?_)
  push_cast
  ring

end

#report in /-- **Crowded places are paid for by the length.** -/
theorem crowdedPlaces : CrowdedPlaces := by
  intro d hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  refine ⟨crowdConst d, ?_, ⟨8 * overlap d * Besicovitch.multiplicity (EuclideanSpace ℝ (Fin d)), ?_⟩,
    1 / (64 * d * (d + 1)), by positivity, fun c₁ hc hc1 ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ longConst d := by exact_mod_cast longConst_pos d
    rw [crowdConst_eq]
    linarith
  · intro P N hN K hK hKc hPK M hM0 hM k F hF
    exact sum_netCount_le hd1 hN hK hKc hPK hM0 hM k F hF
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 * 16 ^ d * 2 ^ (d - 1) * (c₁⁻¹) ^ (d - 1) + c₁⁻¹)
      (one_lt_two : (1 : ℝ) < 2)
    refine ⟨5 * windowConst d (n + 1), ?_⟩
    intro P N hN K hK hKc hPK M hM0 hM i φ hφ hφ2 k hk1 hk2 V hV hsep frame o hframe F hF
    exact sum_roadBoxes_le hd hN hK hKc hPK hM0 hM hc hc1 (Nat.succ_le_succ (Nat.zero_le n))
      (hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))) i hφ hφ2 hk1 hk2 hV hsep hframe F hF

end LightRoadNetworks
