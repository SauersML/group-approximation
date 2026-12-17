/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.First
public import LightRoadNetworks.Crowded.Count
public import LightRoadNetworks.Crowded.Charge
public import LightRoadNetworks.Crowded.Spread
public import LightRoadNetworks.Report
/-!
# Each piece of the connected set pays at few scales

Let `G` be a connected set that contains the nets of all places in a finite set `Q`, and let the scales of these places
differ by less than the factor `2 ^ k`, where `k` is the depth. Each place `x` has weights on the net points near it, and
`placeFun x` spreads them over `G`. The weights near a place are spread like a set of dimension `d - 1`. So a ball that is
`2 ^ n` times smaller has a part of at most about `2 ^ (-n * (d - 1))` of them, while the scale falls only by the factor
`2 ^ n`. For `d ≥ 3` this can be summed over `n`, and `sum_integral_le` applies.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {d : ℕ}

/-- The net points near the place `x`, at depth `k`. -/
noncomputable def placeNet (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (x : ℤ × EuclideanSpace ℝ (Fin d)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (N (x.1 - k)).filter fun y ↦ dist y x.2 ≤ 5 * 2 ^ x.1

/-- The weights `p x` of the net points near `x`, spread over the parts of `G` in small balls around them. -/
noncomputable def placeFun (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (G : Set (EuclideanSpace ℝ (Fin d)))
    (p : ℤ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (x : ℤ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  spread ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G) (fun y ↦ G ∩ ball y (2 ^ (x.1 - k) / 2))
    (2 ^ (x.1 - k) / 2) (p x) (placeNet N k x)

/-- What is assumed of the set `G` and the finite set `Q` of places: `G` is compact, connected, of finite length, and
contains the nets that belong to the places; the places are on the nets and crowded; the scales differ by less than
`2 ^ k`. -/
structure IsWindow (P : Finset (EuclideanSpace ℝ (Fin d))) (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (G : Set (EuclideanSpace ℝ (Fin d))) (Q : Finset (ℤ × EuclideanSpace ℝ (Fin d))) : Prop where
  net : IsNet P N
  conn : IsConnected G
  comp : IsCompact G
  fin : μH[1] G ≠ ∞
  sub : ∀ x ∈ Q, (N (x.1 - k) : Set (EuclideanSpace ℝ (Fin d))) ⊆ G
  mem : ∀ x ∈ Q, x.2 ∈ N x.1
  crowded : ∀ x ∈ Q, Crowded N (crowdConst d) k x
  close : ∀ x ∈ Q, ∀ y ∈ Q, y.1 - k + 1 ≤ x.1

#report in theorem two_zpow_sub (j : ℤ) (k : ℕ) : (2 : ℝ) ^ (j - k) = 2 ^ j * 2 ^ (-(k : ℤ)) := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]

#report in theorem two_zpow_neg_le_one (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
  have h1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 ^ (0 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (neg_nonpos.2 (Int.natCast_nonneg k))
  rwa [zpow_zero] at h1

section

variable {P : Finset (EuclideanSpace ℝ (Fin d))} {N : ℤ → Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
  {G : Set (EuclideanSpace ℝ (Fin d))} {Q : Finset (ℤ × EuclideanSpace ℝ (Fin d))}
  {p : ℤ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {x y : ℤ × EuclideanSpace ℝ (Fin d)}

#report in theorem place_measurable (hW : IsWindow P N k G Q) (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (G ∩ ball v r) :=
  hW.comp.measurableSet.inter measurableSet_ball

#report in theorem place_length (hW : IsWindow P N k G Q) (hx : x ∈ Q) : ∀ v ∈ placeNet N k x,
    2 ^ (x.1 - k) / 2 ≤ ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G).real
      (G ∩ ball v (2 ^ (x.1 - k) / 2)) := by
  intro v hv
  have hv' := (Finset.mem_filter.1 hv).1
  have hr : (0 : ℝ) < 2 ^ (x.1 - k) := zpow_pos (by norm_num) _
  have h0 : 1 < ((N (x.1 - k)).filter fun y ↦ dist y x.2 ≤ 16 * 2 ^ x.1).card :=
    lt_of_lt_of_le one_lt_two (two_le_netCount (hW.crowded x hx))
  obtain ⟨z, hz, hzv⟩ := Finset.exists_mem_ne h0 v
  have hz' := (Finset.mem_filter.1 hz).1
  have h1 := hW.net.separated _ z hz' v hv' hzv
  have h2 := le_length_inter_ball hW.conn.isPreconnected (hW.sub x hx (Finset.mem_coe.2 hv'))
    (hW.sub x hx (Finset.mem_coe.2 hz')) (r := 2 ^ (x.1 - k) / 2) (by linarith)
  rw [measureReal_restrict_apply (place_measurable hW v _), inter_eq_left.2 inter_subset_left]
  exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top hW.fin (measure_mono inter_subset_left))).1 h2

#report in theorem place_disjoint (hW : IsWindow P N k G Q) : ∀ v ∈ placeNet N k x, ∀ w ∈ placeNet N k x, v ≠ w →
    Disjoint (G ∩ ball v (2 ^ (x.1 - k) / 2)) (G ∩ ball w (2 ^ (x.1 - k) / 2)) := by
  intro v hv w hw hvw
  refine (ball_disjoint_ball ?_).mono inter_subset_right inter_subset_right
  rw [add_halves]
  exact hW.net.separated _ v (Finset.mem_filter.1 hv).1 w (Finset.mem_filter.1 hw).1 hvw

#report in /-- The function of a place lives on `G`, in a ball around the place. -/
theorem placeFun_eq_zero {z : EuclideanSpace ℝ (Fin d)} (hz : ¬(z ∈ G ∧ dist z x.2 ≤ 6 * 2 ^ x.1)) :
    placeFun N k G p x z = 0 := by
  refine spread_eq_zero fun v hv hzv ↦ hz ⟨hzv.1, ?_⟩
  have h1 := (Finset.mem_filter.1 hv).2
  have h2 := mem_ball.1 hzv.2
  have h3 := dist_triangle z v x.2
  have h4 : (2 : ℝ) ^ (x.1 - k) ≤ 2 ^ x.1 := by
    rw [two_zpow_sub]
    exact mul_le_of_le_one_right (zpow_pos (by norm_num) _).le (two_zpow_neg_le_one k)
  have h5 : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
  linarith

#report in theorem placeFun_nonneg (hp : ∀ v, 0 ≤ p x v) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ placeFun N k G p x z :=
  spread_nonneg (div_nonneg (zpow_pos (by norm_num) _).le (by norm_num)) hp z

#report in theorem placeFun_le_one (hW : IsWindow P N k G Q) (hx : x ∈ Q) (hp1 : ∀ v, p x v ≤ 1)
    (z : EuclideanSpace ℝ (Fin d)) : placeFun N k G p x z ≤ 1 :=
  spread_le_one (half_pos (zpow_pos (by norm_num) _)) (place_length hW hx) hp1 (place_disjoint hW) z

#report in theorem placeFun_measurable (hW : IsWindow P N k G Q) : Measurable (placeFun N k G p x) :=
  measurable_spread fun v _ ↦ place_measurable hW v _

#report in theorem placeFun_integral (hW : IsWindow P N k G Q) (hx : x ∈ Q) :
    ∫ z, placeFun N k G p x z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G =
      2 ^ (x.1 - k) / 2 * ∑ v ∈ placeNet N k x, p x v := by
  have : IsFiniteMeasure ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G) :=
    isFiniteMeasure_restrict.2 hW.fin
  exact integral_spread (half_pos (zpow_pos (by norm_num) _)) (fun v _ ↦ place_measurable hW v _) (place_length hW hx)

/-- The constant in `integral_mul_placeFun_le`. -/
noncomputable def pairWeight (d : ℕ) (S : ℝ) : ℝ := 16 ^ d * 2 ^ (d - 1) / 4 * (S * (S⁻¹) ^ (d - 1))

#report in /-- **A place of a much larger scale has little weight near a place of a smaller scale.** -/
theorem integral_mul_placeFun_le (hd : 3 ≤ d) (hW : IsWindow P N k G Q) (hx : x ∈ Q) (hy : y ∈ Q) {φ H S : ℝ}
    (hφ : 0 < φ) (hH : 0 < H) (hS : S = φ * H) (hS1 : 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ S) (hS2 : S < 4 * (2 : ℝ) ^ (-(k : ℤ)))
    {A : ℕ} (hA : ∀ a : ℕ, 2 ^ a * φ ≤ 2 → a ≤ A) {b : ℕ} (hbH : 1 ≤ 2 ^ b * H) (hxy : x.1 + b ≤ y.1)
    {κ : EuclideanSpace ℝ (Fin d) → ℕ} (hpx : ∀ v, 0 ≤ p x v) (hpx1 : ∀ v, p x v ≤ 1)
    (hpy : FullCells (placeNet N k y) (fun a ↦ cubeIndex (2 ^ a * (S * 2 ^ y.1))) (fun a ↦ ((2 : ℝ) ^ a) ^ (d - 1)) A
      (p y) κ) :
    ∫ z, placeFun N k G p x z * placeFun N k G p y z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G ≤
      if dist x.2 y.2 ≤ 17 * 2 ^ y.1 then pairWeight d S * (2 ^ x.1) ^ 2 * 2 ^ (-y.1) else 0 := by
  classical
  have : IsFiniteMeasure ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G) :=
    isFiniteMeasure_restrict.2 hW.fin
  have hX : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
  have hY : (0 : ℝ) < 2 ^ y.1 := zpow_pos (by norm_num) _
  have hr : (0 : ℝ) < 2 ^ (y.1 - k) := zpow_pos (by norm_num) _
  have hS0 : 0 < S := by
    rw [hS]
    exact mul_pos hφ hH
  have hs : 0 < S * 2 ^ y.1 := mul_pos hS0 hY
  have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hXY : (2 : ℝ) ^ x.1 ≤ 2 ^ y.1 := zpow_le_zpow_right₀ (by norm_num) (by linarith)
  -- the scale of `x` is above the distance of the net points for `y`
  have hrX : 2 * (2 : ℝ) ^ (y.1 - k) ≤ 2 ^ x.1 := by
    have h1 : (2 : ℝ) ^ (y.1 - k + 1) ≤ 2 ^ x.1 := zpow_le_zpow_right₀ (by norm_num) (hW.close x hx y hy)
    rw [zpow_add_one₀ (by norm_num)] at h1
    linarith
  have h1 : ∫ z, placeFun N k G p x z * placeFun N k G p y z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G ≤
      2 ^ (y.1 - k) / 2 * ∑ v ∈ (placeNet N k y).filter (fun v ↦ dist v x.2 ≤ 7 * 2 ^ x.1), p y v := by
    refine integral_mul_spread_le (half_pos hr) (fun v _ ↦ place_measurable hW v _) (place_length hW hy) hpy.nonneg
      hpy.le_one (place_disjoint hW) (placeFun_measurable hW) (placeFun_nonneg hpx) (placeFun_le_one hW hx hpx1)
      (Finset.filter_subset _ _) fun v hv hvZ z hz ↦ placeFun_eq_zero fun h2 ↦ hvZ (Finset.mem_filter.2 ⟨hv, ?_⟩)
    have h3 := mem_ball.1 hz.2
    have h4 := dist_triangle_left v x.2 z
    have h5 := h2.2
    linarith
  refine h1.trans ?_
  by_cases hdist : dist x.2 y.2 ≤ 17 * 2 ^ y.1
  · rw [ite_eq_left hdist]
    -- the level of cubes that are as large as the scale of `x`
    have h2 : S * 2 ^ y.1 ≤ 2 * 2 ^ x.1 := by
      have h3 : S * 2 ^ y.1 ≤ 4 * (2 : ℝ) ^ (-(k : ℤ)) * 2 ^ y.1 := mul_le_mul_of_nonneg_right hS2.le hY.le
      rw [two_zpow_sub] at hrX
      linarith
    obtain ⟨a, ha1, ha2⟩ := exists_nat_pow_near ((one_le_div hs).2 h2) (one_lt_two : (1 : ℝ) < 2)
    have ha3 : 2 ^ a * (S * 2 ^ y.1) ≤ 2 * 2 ^ x.1 := (le_div_iff₀ hs).1 ha1
    have ha4 : 2 ^ x.1 ≤ 2 ^ a * (S * 2 ^ y.1) := by
      have h3 := (div_lt_iff₀ hs).1 ha2
      rw [pow_succ] at h3
      linarith
    have haA : a ≤ A := by
      refine hA a ?_
      have h3 : 2 ^ x.1 ≤ H * 2 ^ y.1 := by
        have h4 : (2 : ℝ) ^ x.1 * 2 ^ b ≤ 2 ^ y.1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) hxy
        have h5 := mul_le_mul_of_nonneg_left hbH hX.le
        have h6 := mul_le_mul_of_nonneg_left h4 hH.le
        linarith
      have h4 : 0 < H * 2 ^ y.1 := mul_pos hH hY
      refine le_of_mul_le_mul_right ?_ h4
      rw [hS] at ha3
      linarith
    have h3 : ∑ v ∈ (placeNet N k y).filter (fun v ↦ dist v x.2 ≤ 7 * 2 ^ x.1), p y v ≤ 16 ^ d * ((2 : ℝ) ^ a) ^ (d - 1) := by
      refine (hpy.sum_le_card haA (Finset.filter_subset _ _)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg zero_le_two a) _)
      refine card_image_cubeIndex_le (R := 7 * 2 ^ x.1) (mul_pos (by positivity) hs) (by positivity) ?_ x.2 _
        fun v hv ↦ (Finset.mem_filter.1 hv).2
      have h4 : 2 * (7 * 2 ^ x.1) / (2 ^ a * (S * 2 ^ y.1)) ≤ 14 := by
        rw [div_le_iff₀ (mul_pos (by positivity) hs)]
        linarith
      linarith
    -- the size of `2 ^ a`
    have h5 : (2 : ℝ) ^ a ≤ 2 * S⁻¹ * (2 ^ x.1 * (2 ^ y.1)⁻¹) := by
      refine ha1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, mul_inv]
      ring
    have h6 : 0 ≤ 2 ^ x.1 * ((2 : ℝ) ^ y.1)⁻¹ := by positivity
    have h7 : 2 ^ x.1 * ((2 : ℝ) ^ y.1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hY).2 hXY
    have hS0' : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
    have h8 : ((2 : ℝ) ^ a) ^ (d - 1) ≤ 2 ^ (d - 1) * (S⁻¹) ^ (d - 1) * (2 ^ x.1 * (2 ^ y.1)⁻¹) ^ 2 := by
      refine (pow_le_pow_left₀ (by positivity) h5 (d - 1)).trans ?_
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h6 h7 ?_) (by positivity)
      exact Nat.le_sub_of_add_le hd
    have h9 : (2 : ℝ) ^ (y.1 - k) / 2 ≤ S * 2 ^ y.1 / 4 := by
      rw [two_zpow_sub]
      have h10 := mul_le_mul_of_nonneg_right hS1 hY.le
      linarith
    calc 2 ^ (y.1 - k) / 2 * ∑ v ∈ (placeNet N k y).filter (fun v ↦ dist v x.2 ≤ 7 * 2 ^ x.1), p y v ≤
          S * 2 ^ y.1 / 4 * (16 ^ d * (2 ^ (d - 1) * (S⁻¹) ^ (d - 1) * (2 ^ x.1 * (2 ^ y.1)⁻¹) ^ 2)) :=
          mul_le_mul h9 (h3.trans (mul_le_mul_of_nonneg_left h8 (by positivity)))
            (Finset.sum_nonneg fun v _ ↦ hpy.nonneg v) (by positivity)
      _ = 16 ^ d * 2 ^ (d - 1) / 4 * (S * (S⁻¹) ^ (d - 1)) * (2 ^ x.1) ^ 2 * (2 ^ y.1 * ((2 : ℝ) ^ y.1)⁻¹) * (2 ^ y.1)⁻¹ := by
          ring
      _ = pairWeight d S * (2 ^ x.1) ^ 2 * 2 ^ (-y.1) := by
          rw [mul_inv_cancel₀ hY.ne', mul_one, zpow_neg]
          rfl
  · rw [ite_eq_right hdist]
    have h2 : (placeNet N k y).filter (fun v ↦ dist v x.2 ≤ 7 * 2 ^ x.1) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv ↦ hdist ?_
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hv
      have h5 := (Finset.mem_filter.1 h3).2
      have h6 := dist_triangle_left x.2 y.2 v
      linarith
    rw [h2, Finset.sum_empty, mul_zero]

#report in /-- **Each piece pays at few scales.** For places of one type: `u` says how small the sums of the weights are. -/
theorem sum_type_le (hd : 3 ≤ d) (hW : IsWindow P N k G Q) {φ H S : ℝ}
    (hφ : 0 < φ) (hH : 0 < H) (hS : S = φ * H) (hS1 : 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ S) (hS2 : S < 4 * (2 : ℝ) ^ (-(k : ℤ)))
    {A : ℕ} (hA : ∀ a : ℕ, 2 ^ a * φ ≤ 2 → a ≤ A) {κ : ℤ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ}
    (hp : ∀ x ∈ Q, FullCells (placeNet N k x) (fun a ↦ cubeIndex (2 ^ a * (S * 2 ^ x.1)))
      (fun a ↦ ((2 : ℝ) ^ a) ^ (d - 1)) A (p x) (κ x)) {u : ℕ}
    (hu : ∀ x ∈ Q, (φ⁻¹) ^ (d - 1) ≤ 2 ^ (u + 1) * ∑ v ∈ placeNet N k x, p x v) {b : ℕ} (hb : 1 ≤ b)
    (hbH : 1 ≤ 2 ^ b * H) (hbC : 16 * 16 ^ d * 2 ^ (d - 1) * 2 ^ u * (H⁻¹) ^ (d - 1) ≤ 2 ^ b)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) (hEG : E ⊆ G)
    (hQE : ∀ x ∈ Q, G ∩ closedBall x.2 (17 * 2 ^ x.1) ⊆ E) :
    ∑ x ∈ Q, 2 ^ (x.1 - k) / 2 * ∑ v ∈ placeNet N k x, p x v ≤ 2 * overlap d * b * (μH[1] E).toReal := by
  classical
  have : IsFiniteMeasure ((μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G) :=
    isFiniteMeasure_restrict.2 hW.fin
  have hS0 : 0 < S := by
    rw [hS]
    exact mul_pos hφ hH
  have hm : 1 ≤ overlap d := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos d)) d)
  have hW0 : 0 ≤ pairWeight d S := by
    unfold pairWeight
    positivity
  have hzero : ∀ x ∈ Q, ∀ z, z ∉ E → placeFun N k G p x z = 0 := by
    intro x hx z hz
    refine placeFun_eq_zero fun h1 ↦ hz (hQE x hx ⟨h1.1, mem_closedBall.2 (h1.2.trans ?_)⟩)
    have h2 : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
    linarith
  -- in one class only few functions are not `0` at a given point
  have hover : ∀ (j : ℤ) (z : EuclideanSpace ℝ (Fin d)),
      ∑ x ∈ Q with x.1 = j, placeFun N k G p x z ≤ (overlap d : ℕ) := by
    intro j z
    have h1 : ∀ x ∈ Q.filter fun x ↦ x.1 = j, placeFun N k G p x z ≤ if dist z x.2 ≤ 17 * 2 ^ j then 1 else 0 := by
      intro x hx
      obtain ⟨hxQ, hxj⟩ := Finset.mem_filter.1 hx
      by_cases h2 : dist z x.2 ≤ 17 * 2 ^ j
      · rw [ite_eq_left h2]
        exact placeFun_le_one hW hxQ (hp x hxQ).le_one z
      · rw [ite_eq_right h2]
        refine le_of_eq (placeFun_eq_zero fun h3 ↦ h2 (h3.2.trans ?_))
        have h4 : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
        rw [hxj]
        linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_boole]
    have h2 := card_le_overlap hW.net j z ((Q.filter fun x ↦ x.1 = j).filter fun x ↦ dist z x.2 ≤ 17 * 2 ^ j)
      (fun x hx ↦ by
        obtain ⟨hxQ, hxj⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hx).1
        have h3 := hW.mem x hxQ
        rw [hxj] at h3
        exact ⟨hxj, h3⟩) (R := 17 * 2 ^ j) le_rfl fun x hx ↦ (Finset.mem_filter.1 hx).2
    exact_mod_cast h2
  -- the classes that are much higher
  have hhigh : ∀ x ∈ Q, ∑ y ∈ Q with x.1 + b ≤ y.1,
      ∫ z, placeFun N k G p x z * placeFun N k G p y z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G ≤
        (overlap d : ℕ) * (1 / 2) *
          ∫ z, placeFun N k G p x z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G := by
    intro x hx
    have hX : (0 : ℝ) < 2 ^ x.1 := zpow_pos (by norm_num) _
    have hB0 : ∀ j : ℤ, 0 ≤ pairWeight d S * (2 ^ x.1) ^ 2 * 2 ^ (-j) := fun j ↦
      mul_nonneg (mul_nonneg hW0 (sq_nonneg _)) (zpow_pos (by norm_num) _).le
    have h1 : ∀ j ∈ (Q.filter fun y ↦ x.1 + b ≤ y.1).image fun y ↦ y.1,
        ∑ y ∈ (Q.filter fun y ↦ x.1 + b ≤ y.1) with y.1 = j,
          ∫ z, placeFun N k G p x z * placeFun N k G p y z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G ≤
        overlap d * (pairWeight d S * (2 ^ x.1) ^ 2 * 2 ^ (-j)) := by
      intro j _
      have h2 : ∀ y ∈ (Q.filter fun y ↦ x.1 + b ≤ y.1).filter fun y ↦ y.1 = j,
          ∫ z, placeFun N k G p x z * placeFun N k G p y z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G ≤
            if dist x.2 y.2 ≤ 17 * 2 ^ j then pairWeight d S * (2 ^ x.1) ^ 2 * 2 ^ (-j) else 0 := by
        intro y hy
        obtain ⟨hy1, hyj⟩ := Finset.mem_filter.1 hy
        obtain ⟨hyQ, hxy⟩ := Finset.mem_filter.1 hy1
        have h3 := integral_mul_placeFun_le hd hW hx hyQ hφ hH hS hS1 hS2 hA hbH hxy (hp x hx).nonneg (hp x hx).le_one
          (hp y hyQ)
        rwa [hyj] at h3
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hB0 j)
      have h3 := card_le_overlap hW.net j x.2
        (((Q.filter fun y ↦ x.1 + b ≤ y.1).filter fun y ↦ y.1 = j).filter fun y ↦ dist x.2 y.2 ≤ 17 * 2 ^ j)
        (fun y hy ↦ by
          obtain ⟨hy1, hyj⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hy).1
          have h4 := hW.mem y (Finset.mem_filter.1 hy1).1
          rw [hyj] at h4
          exact ⟨hyj, h4⟩) (R := 17 * 2 ^ j) le_rfl fun y hy ↦ (Finset.mem_filter.1 hy).2
      exact_mod_cast h3
    have h2 : ∑ y ∈ Q with x.1 + b ≤ y.1,
        ∫ z, placeFun N k G p x z * placeFun N k G p y z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G ≤
          overlap d * (pairWeight d S * (2 ^ x.1) ^ 2) * (2 * 2 ^ (-(x.1 + b))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : ℤ × EuclideanSpace ℝ (Fin d) ↦ y.1)
        (t := (Q.filter fun y ↦ x.1 + b ≤ y.1).image fun y ↦ y.1) fun y hy ↦ Finset.mem_image_of_mem _ hy]
      refine (Finset.sum_le_sum h1).trans ?_
      have h3 := sum_two_zpow_neg_le ((Q.filter fun y ↦ x.1 + b ≤ y.1).image fun y ↦ y.1) (x.1 + b) fun j hj ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
        exact (Finset.mem_filter.1 hy).2
      have h4 : ∑ j ∈ (Q.filter fun y ↦ x.1 + b ≤ y.1).image fun y ↦ y.1,
          (overlap d : ℝ) * (pairWeight d S * (2 ^ x.1) ^ 2 * 2 ^ (-j)) = overlap d * (pairWeight d S * (2 ^ x.1) ^ 2) *
            ∑ j ∈ (Q.filter fun y ↦ x.1 + b ≤ y.1).image fun y ↦ y.1, (2 : ℝ) ^ (-j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hW0 (sq_nonneg _)))
    refine h2.trans ?_
    rw [placeFun_integral hW hx]
    -- compare the numbers
    have h2b : (0 : ℝ) < 2 ^ b := by positivity
    have h2u : (0 : ℝ) < 2 ^ u := by positivity
    have h3 : 32 * pairWeight d S ≤ S * 2 ^ b * ∑ v ∈ placeNet N k x, p x v := by
      have g1 : (S⁻¹) ^ (d - 1) = (H⁻¹) ^ (d - 1) * (φ⁻¹) ^ (d - 1) := by
        rw [hS, mul_inv, mul_pow, mul_comm]
      have g2 : 0 ≤ S * (φ⁻¹) ^ (d - 1) := mul_nonneg hS0.le (pow_nonneg (inv_nonneg.2 hφ.le) _)
      have g3 := mul_le_mul_of_nonneg_right hbC g2
      have g4 : 0 ≤ S * 2 ^ b := by positivity
      have g5 := mul_le_mul_of_nonneg_left (hu x hx) g4
      have g6 : 32 * pairWeight d S * (2 * 2 ^ u) =
          16 * 16 ^ d * 2 ^ (d - 1) * 2 ^ u * (H⁻¹) ^ (d - 1) * (S * (φ⁻¹) ^ (d - 1)) := by
        unfold pairWeight
        rw [g1]
        ring
      have g7 : S * 2 ^ b * (2 ^ (u + 1) * ∑ v ∈ placeNet N k x, p x v) =
          S * 2 ^ b * (∑ v ∈ placeNet N k x, p x v) * (2 * 2 ^ u) := by
        rw [pow_succ]
        ring
      refine le_of_mul_le_mul_right ?_ (mul_pos two_pos h2u)
      rw [g6, ← g7]
      refine g3.trans (le_trans (le_of_eq ?_) g5)
      ring
    have h4 : (2 : ℝ) ^ (-(x.1 + b)) = (2 ^ x.1)⁻¹ * (2 ^ b)⁻¹ := by
      rw [zpow_neg, zpow_add₀ (by norm_num), zpow_natCast, mul_inv]
    have h5 : S / 8 * 2 ^ x.1 ≤ 2 ^ (x.1 - k) / 2 := by
      rw [two_zpow_sub]
      have g1 := mul_le_mul_of_nonneg_right hS2.le hX.le
      linarith
    have hT0 : 0 ≤ ∑ v ∈ placeNet N k x, p x v := Finset.sum_nonneg fun v _ ↦ (hp x hx).nonneg v
    have h6 : pairWeight d S * (2 ^ x.1) ^ 2 * (2 * 2 ^ (-(x.1 + b))) = 2 * pairWeight d S * 2 ^ x.1 * (2 ^ b)⁻¹ := by
      have g1 : pairWeight d S * (2 ^ x.1) ^ 2 * (2 * ((2 ^ x.1)⁻¹ * (2 ^ b)⁻¹)) =
          2 * pairWeight d S * 2 ^ x.1 * (2 ^ x.1 * ((2 : ℝ) ^ x.1)⁻¹) * (2 ^ b)⁻¹ := by ring
      rw [h4, g1, mul_inv_cancel₀ hX.ne', mul_one]
    have h7 : 2 * pairWeight d S * 2 ^ x.1 * (2 ^ b)⁻¹ ≤
        1 / 2 * (2 ^ (x.1 - k) / 2 * ∑ v ∈ placeNet N k x, p x v) := by
      rw [mul_inv_le_iff₀ h2b]
      have g1 := mul_le_mul_of_nonneg_right h3 hX.le
      have g2 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hT0 h2b.le)
      linarith
    have h8 : (0 : ℝ) ≤ overlap d := Nat.cast_nonneg _
    have h9 := mul_le_mul_of_nonneg_left (h6.trans_le h7) h8
    linarith
  have hsum := sum_integral_le (μ := (μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G) Q (fun x ↦ x.1)
    (placeFun N k G p) (fun x _ ↦ placeFun_measurable hW) (fun x hx ↦ placeFun_nonneg (hp x hx).nonneg)
    (fun x hx ↦ placeFun_le_one hW hx (hp x hx).le_one) hE hzero hm hover hb hhigh
  have hint : ∑ x ∈ Q, ∫ z, placeFun N k G p x z ∂(μH[1] : Measure (EuclideanSpace ℝ (Fin d))).restrict G =
      ∑ x ∈ Q, 2 ^ (x.1 - k) / 2 * ∑ v ∈ placeNet N k x, p x v :=
    Finset.sum_congr rfl fun x hx ↦ placeFun_integral hW hx
  rw [hint, measureReal_restrict_apply hE, inter_eq_left.2 hEG] at hsum
  exact hsum

end

end LightRoadNetworks
