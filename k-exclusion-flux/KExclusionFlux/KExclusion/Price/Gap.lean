/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Concave
public import KExclusionFlux.KExclusion.SpeedEnds
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A corner of the flux gives a cone of directions with the same price

Let `f` be a strictly concave function on `[0, K]` that is never negative and at most the distance
to the two ends (`Shape`).  The speed of K-exclusion is one (`shape_speed`).  For `p` in `[0, K]`
let

`gap f K p v = sup over u in [0, K] of f u - f p + (u - p) * v`.

This is a convex function of `v` that is never negative (`convexOn_gap`, `gap_nonneg`).  Let
`0 < p < K`.  Then it vanishes exactly on a closed interval inside `(-1, 1)`, and if `f` has no
derivative at `p`, this interval is not a single point (`exists_cone_of_corner`).

If `f` is the flux and `p` the density, then `f p + gap f K p v` is the price for each unit of time
of long ways in the direction `v`.  So at a corner of the flux there is a whole cone of directions
with the same price.  This file is about concave functions only; the prices come later.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-- What is used about the flux as a function of the density. -/
structure Shape (f : ℝ → ℝ) (K : ℝ) : Prop where
  concave : StrictConcaveOn ℝ (Icc 0 K) f
  nonneg : ∀ u ∈ Icc 0 K, 0 ≤ f u
  le_left : ∀ u ∈ Icc 0 K, f u ≤ u
  le_right : ∀ u ∈ Icc 0 K, f u ≤ K - u

/-- **The speed of K-exclusion has this shape.** -/
theorem shape_speed (K : ℕ) : Shape (speed K) K where
  concave := strictConcaveOn_speed K
  nonneg _ hu := speed_nonneg hu.1 hu.2
  le_left _ hu := speed_le hu.1 hu.2
  le_right _ hu := speed_le_sub hu.1 hu.2

/-- How much more a long way in the direction `v` costs for each unit of time than the cheapest
one. -/
noncomputable def gap (f : ℝ → ℝ) (K p v : ℝ) : ℝ :=
  sSup ((fun u ↦ f u - f p + (u - p) * v) '' Icc 0 K)

variable {f : ℝ → ℝ} {K p u v : ℝ}

/-! ### The gap as a function of the direction -/

theorem bddAbove_gap (hf : Shape f K) (p v : ℝ) :
    BddAbove ((fun u ↦ f u - f p + (u - p) * v) '' Icc 0 K) := by
  refine ⟨K - f p + (K + |p|) * |v|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h1 := (hf.le_left u hu).trans hu.2
  have h2 : |u - p| ≤ K + |p| :=
    abs_le.2 ⟨by linarith [le_abs_self p, hu.1, hu.2], by linarith [neg_abs_le p, hu.2]⟩
  have h3 : (u - p) * v ≤ (K + |p|) * |v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg v)
  exact add_le_add (sub_le_sub_right h1 _) h3

theorem le_gap (hf : Shape f K) (hu : u ∈ Icc 0 K) (p v : ℝ) :
    f u - f p + (u - p) * v ≤ gap f K p v :=
  le_csSup (bddAbove_gap hf p v) ⟨u, hu, rfl⟩

theorem gap_le (hp : p ∈ Icc 0 K) {c : ℝ} (h : ∀ u ∈ Icc 0 K, f u - f p + (u - p) * v ≤ c) :
    gap f K p v ≤ c := by
  refine csSup_le ⟨_, p, hp, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem gap_nonneg (hf : Shape f K) (hp : p ∈ Icc 0 K) (v : ℝ) : 0 ≤ gap f K p v := by
  have h1 := le_gap hf hp p v
  rwa [sub_self, sub_self, zero_mul, add_zero] at h1

theorem convexOn_gap (hf : Shape f K) (hp : p ∈ Icc 0 K) : ConvexOn ℝ univ (gap f K p) := by
  refine ⟨convex_univ, fun v _ v' _ a b ha hb hab ↦ gap_le hp fun u hu ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_gap hf hu p v) ha
  have h2 := mul_le_mul_of_nonneg_left (le_gap hf hu p v') hb
  have h3 : f u - f p + (u - p) * (a * v + b * v') =
      a * (f u - f p + (u - p) * v) + b * (f u - f p + (u - p) * v') +
        (1 - (a + b)) * (f u - f p) := by ring
  rw [h3, hab, sub_self, zero_mul, add_zero]
  exact add_le_add h1 h2

theorem gap_eq_zero_iff (hf : Shape f K) (hp : p ∈ Icc 0 K) :
    gap f K p v = 0 ↔ ∀ u ∈ Icc 0 K, f u - f p + (u - p) * v ≤ 0 :=
  ⟨fun h _ hu ↦ (le_gap hf hu p v).trans h.le,
    fun h ↦ le_antisymm (gap_le hp h) (gap_nonneg hf hp v)⟩

/-- In directions beyond `-1` and `1` the steps alone cost the whole price. -/
theorem add_gap_le (hf : Shape f K) (hp : p ∈ Icc 0 K) (hv : 1 ≤ |v|) :
    f p + gap f K p v ≤ max ((K - p) * v) (-(p * v)) := by
  have h1 : gap f K p v ≤ max ((K - p) * v) (-(p * v)) - f p := by
    refine gap_le hp fun u hu ↦ ?_
    rcases le_abs.1 hv with h | h
    · have h2 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hu.2)
      have h3 := hf.le_right u hu
      have h4 := le_max_left ((K - p) * v) (-(p * v))
      linarith
    · have h2 := mul_le_mul_of_nonneg_left h hu.1
      have h3 := hf.le_left u hu
      have h4 := le_max_right ((K - p) * v) (-(p * v))
      linarith
  linarith

/-! ### The slopes on both sides -/

/-- Minus the slope of `f` between `u` and `p`, for `u` on the left of `p`. -/
noncomputable def leftSlope (f : ℝ → ℝ) (p u : ℝ) : ℝ :=
  (f u - f p) / (p - u)

/-- Minus the slope of `f` between `p` and `u`, for `u` on the right of `p`. -/
noncomputable def rightSlope (f : ℝ → ℝ) (p u : ℝ) : ℝ :=
  (f p - f u) / (u - p)

/-- The left end of the cone: minus the derivative of `f` at `p` from the left. -/
noncomputable def coneLo (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup (leftSlope f p '' Ico 0 p)

/-- The right end of the cone: minus the derivative of `f` at `p` from the right. -/
noncomputable def coneHi (f : ℝ → ℝ) (K p : ℝ) : ℝ :=
  sInf (rightSlope f p '' Ioc p K)

theorem leftSlope_le_rightSlope (hf : Shape f K) {x y : ℝ} (hx : x ∈ Ico 0 p) (hy : y ∈ Ioc p K) :
    leftSlope f p x ≤ rightSlope f p y := by
  have h1 := three_points hf.concave.concaveOn (x := x) (y := y) (p := p)
    ⟨hx.1, hx.2.le.trans (hy.1.le.trans hy.2)⟩ ⟨hx.1.trans (hx.2.le.trans hy.1.le), hy.2⟩ hx.2.le
    hy.1.le
  unfold leftSlope rightSlope
  rw [div_le_div_iff₀ (sub_pos.2 hx.2) (sub_pos.2 hy.1)]
  linarith

theorem leftSlope_le_coneLo (hf : Shape f K) (hp : p ∈ Ioo 0 K) (hu : u ∈ Ico 0 p) :
    leftSlope f p u ≤ coneLo f p := by
  refine le_csSup ⟨rightSlope f p K, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact leftSlope_le_rightSlope hf hx ⟨hp.2, le_rfl⟩

theorem coneHi_le_rightSlope (hf : Shape f K) (hp : p ∈ Ioo 0 K) (hu : u ∈ Ioc p K) :
    coneHi f K p ≤ rightSlope f p u := by
  refine csInf_le ⟨leftSlope f p 0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact leftSlope_le_rightSlope hf ⟨le_rfl, hp.1⟩ hx

theorem coneLo_le (hp : p ∈ Ioo 0 K) {c : ℝ} (h : ∀ u ∈ Ico 0 p, leftSlope f p u ≤ c) :
    coneLo f p ≤ c := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, hp.1⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem le_coneHi (hp : p ∈ Ioo 0 K) {c : ℝ} (h : ∀ u ∈ Ioc p K, c ≤ rightSlope f p u) :
    c ≤ coneHi f K p := by
  refine le_csInf ⟨_, K, ⟨hp.2, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem coneLo_le_coneHi (hf : Shape f K) (hp : p ∈ Ioo 0 K) : coneLo f p ≤ coneHi f K p :=
  coneLo_le hp fun _ hx ↦ le_coneHi hp fun _ hy ↦ leftSlope_le_rightSlope hf hx hy

/-- **The gap vanishes exactly between the two slopes.** -/
theorem gap_eq_zero_iff_mem (hf : Shape f K) (hp : p ∈ Ioo 0 K) :
    gap f K p v = 0 ↔ v ∈ Icc (coneLo f p) (coneHi f K p) := by
  have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
  rw [gap_eq_zero_iff hf hp']
  constructor
  · intro h
    refine ⟨coneLo_le hp fun u hu ↦ ?_, le_coneHi hp fun u hu ↦ ?_⟩
    · have h1 := h u ⟨hu.1, hu.2.le.trans hp.2.le⟩
      unfold leftSlope
      rw [div_le_iff₀ (sub_pos.2 hu.2)]
      linarith
    · have h1 := h u ⟨hp.1.le.trans hu.1.le, hu.2⟩
      unfold rightSlope
      rw [le_div_iff₀ (sub_pos.2 hu.1)]
      linarith
  · rintro ⟨h1, h2⟩ u hu
    rcases lt_trichotomy u p with h | h | h
    · have h3 := (leftSlope_le_coneLo hf hp ⟨hu.1, h⟩).trans h1
      unfold leftSlope at h3
      rw [div_le_iff₀ (sub_pos.2 h)] at h3
      linarith
    · refine le_of_eq ?_
      rw [h]
      ring
    · have h3 := h2.trans (coneHi_le_rightSlope hf hp ⟨h, hu.2⟩)
      unfold rightSlope at h3
      rw [le_div_iff₀ (sub_pos.2 h)] at h3
      linarith

/-! ### The cone lies inside `(-1, 1)` -/

theorem neg_one_lt_coneLo (hf : Shape f K) (hp : p ∈ Ioo 0 K) : -1 < coneLo f p := by
  have h0 : (0 : ℝ) ∈ Icc 0 K := ⟨le_rfl, hp.1.le.trans hp.2.le⟩
  have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
  have h1 := hf.concave.2 h0 hp' hp.1.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at h1
  have h2 := hf.nonneg 0 h0
  have h3 := hf.le_left p hp'
  refine lt_of_lt_of_le ?_ (leftSlope_le_coneLo hf hp (u := 1 / 2 * p)
    ⟨by linarith [hp.1], by linarith [hp.1]⟩)
  unfold leftSlope
  rw [lt_div_iff₀ (by linarith [hp.1])]
  linarith

theorem coneHi_lt_one (hf : Shape f K) (hp : p ∈ Ioo 0 K) : coneHi f K p < 1 := by
  have hK : K ∈ Icc 0 K := ⟨hp.1.le.trans hp.2.le, le_rfl⟩
  have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
  have h1 := hf.concave.2 hp' hK hp.2.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  have h2 := hf.nonneg K hK
  have h3 := hf.le_right p hp'
  refine lt_of_le_of_lt (coneHi_le_rightSlope hf hp (u := 1 / 2 * p + 1 / 2 * K)
    ⟨by linarith [hp.2], by linarith [hp.2]⟩) ?_
  unfold rightSlope
  rw [div_lt_iff₀ (by linarith [hp.2])]
  linarith

/-! ### A corner -/

/-- If the two slopes are equal, `f` has a derivative at `p`. -/
theorem hasDerivAt_of_eq (hf : Shape f K) (hp : p ∈ Ioo 0 K) (h : coneLo f p = coneHi f K p) :
    HasDerivAt f (-coneLo f p) p := by
  have hc := hf.concave.concaveOn
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · -- from the left
    have e : ∀ u, slope f p u = -leftSlope f p u := fun u ↦ by
      unfold leftSlope
      rw [slope_def_field, ← neg_sub p u, div_neg]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hp.1] with u hu
      rw [e]
      linarith [leftSlope_le_coneLo hf hp ⟨hu.1.le, hu.2⟩]
    · have h1 : -a < sSup (leftSlope f p '' Ico 0 p) := neg_lt.1 ha
      have hne : (leftSlope f p '' Ico 0 p).Nonempty := ⟨_, 0, ⟨le_rfl, hp.1⟩, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hne h1
      filter_upwards [Ioo_mem_nhdsLT hx.2] with u hu
      have h3 := three_points hc (x := x) (y := p) (p := u) ⟨hx.1, hx.2.le.trans hp.2.le⟩
        ⟨hp.1.le, hp.2.le⟩ hu.1.le hu.2.le
      have h4 : leftSlope f p x ≤ leftSlope f p u := by
        unfold leftSlope
        rw [div_le_div_iff₀ (sub_pos.2 hx.2) (sub_pos.2 hu.2)]
        linarith
      rw [e]
      linarith
  · -- from the right
    have e : ∀ u, slope f p u = -rightSlope f p u := fun u ↦ by
      unfold rightSlope
      rw [slope_def_field, ← neg_sub (f u) (f p), neg_div, neg_neg]
    rw [h]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have h1 : sInf (rightSlope f p '' Ioc p K) < -a := lt_neg.1 ha
      have hne : (rightSlope f p '' Ioc p K).Nonempty := ⟨_, K, ⟨hp.2, le_rfl⟩, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hne h1
      filter_upwards [Ioo_mem_nhdsGT hx.1] with u hu
      have h3 := three_points hc (x := p) (y := x) (p := u) ⟨hp.1.le, hp.2.le⟩
        ⟨hp.1.le.trans hx.1.le, hx.2⟩ hu.1.le hu.2.le
      have h4 : rightSlope f p u ≤ rightSlope f p x := by
        unfold rightSlope
        rw [div_le_div_iff₀ (sub_pos.2 hu.1) (sub_pos.2 hx.1)]
        linarith
      rw [e]
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hp.2] with u hu
      rw [e]
      linarith [coneHi_le_rightSlope hf hp ⟨hu.1, hu.2.le⟩]

/-- **At a corner of the flux the gap vanishes on a whole interval of directions.** -/
theorem exists_cone_of_corner (hf : Shape f K) (hp : p ∈ Ioo 0 K) (h : ¬ DifferentiableAt ℝ f p) :
    ∃ lo hi : ℝ, lo < hi ∧ -1 < lo ∧ hi < 1 ∧ ∀ v, gap f K p v = 0 ↔ v ∈ Icc lo hi :=
  ⟨coneLo f p, coneHi f K p,
    (coneLo_le_coneHi hf hp).lt_of_ne fun h1 ↦ h (hasDerivAt_of_eq hf hp h1).differentiableAt,
    neg_one_lt_coneLo hf hp, coneHi_lt_one hf hp, fun _ ↦ gap_eq_zero_iff_mem hf hp⟩

end KExclusionFlux.KExclusion.Price
