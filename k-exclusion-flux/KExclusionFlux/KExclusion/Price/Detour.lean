/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Gap
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Slope

/-!
# A short detour in a cheapest direction costs little

`gap f K p v` is what a long way in the direction `v` costs for each unit of time beyond the
cheapest one.  It vanishes on the cone `[coneLo f p, coneHi f K p]`.

`exists_detour`: a way goes the distance `d` in the time `T`, in a direction with a small gap.
Replace the first `t` units of time by a way in a direction of the cone, and go straight on from
there to the same end.  If `t` is a small part of `T`, then this costs at most `η * t` more.

*Why.*  The rest of the way has a direction only slightly farther from the cone.  Since `f` is
strictly concave, the gap grows slowly just outside the cone: only densities `u` close to `p` count
in the supremum there (`exists_only_near`), and a density `u` contributes at most the slope
`|u - p|`.

With this, one direction of the cone is enough in the argument of Section 4 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace KExclusionFlux.KExclusion.Price

variable {f : ℝ → ℝ} {K p : ℝ}

/-- For directions in the cone or close to it, only densities close to `p` give more than zero. -/
theorem exists_only_near (hf : Shape f K) (hp : p ∈ Ioo 0 K) {r : ℝ} (hr : 0 < r) :
    ∃ o : ℝ, 0 < o ∧ ∀ v, coneLo f p - o ≤ v → v ≤ coneHi f K p + o →
      ∀ u ∈ Icc 0 K, r ≤ |u - p| → f u - f p + (u - p) * v ≤ 0 := by
  have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
  -- the slopes of the secants through `p` are strictly monotone
  have hs : ∀ x ∈ Icc 0 K, ∀ y ∈ Icc 0 K, x ≠ p → y ≠ p → x < y →
      (f y - f p) / (y - p) < (f x - f p) / (x - p) :=
    fun x hx y hy hxp hyp hxy ↦ hf.concave.secant_strict_mono hp' hx hy hxp hyp hxy
  have hR : ∀ u, rightSlope f p u = -((f u - f p) / (u - p)) := fun u ↦ by
    unfold rightSlope
    rw [← neg_div, neg_sub]
  have hL : ∀ u, leftSlope f p u = -((f u - f p) / (u - p)) := fun u ↦ by
    unfold leftSlope
    rw [← div_neg, neg_sub]
  -- a point on the right of `p`
  obtain ⟨x, hx⟩ : ∃ x, x = min (p + r) K := ⟨_, rfl⟩
  have hx1 : p < x := by
    rw [hx]
    exact lt_min (by linarith) hp.2
  have hx2 : x ≤ K := by
    rw [hx]
    exact min_le_right _ _
  have h1 : coneHi f K p < rightSlope f p x := by
    have h2 : (p + x) / 2 ∈ Ioc p K := ⟨by linarith, by linarith⟩
    refine (coneHi_le_rightSlope hf hp h2).trans_lt ?_
    rw [hR, hR]
    exact neg_lt_neg (hs _ ⟨hp.1.le.trans h2.1.le, h2.2⟩ x ⟨hp.1.le.trans hx1.le, hx2⟩ h2.1.ne'
      hx1.ne' (by linarith))
  -- a point on the left of `p`
  obtain ⟨y, hy⟩ : ∃ y, y = max (p - r) 0 := ⟨_, rfl⟩
  have hy1 : y < p := by
    rw [hy]
    exact max_lt (by linarith) hp.1
  have hy2 : 0 ≤ y := by
    rw [hy]
    exact le_max_right _ _
  have h3 : leftSlope f p y < coneLo f p := by
    have h2 : (p + y) / 2 ∈ Ico 0 p := ⟨by linarith [hp.1], by linarith⟩
    refine lt_of_lt_of_le ?_ (leftSlope_le_coneLo hf hp h2)
    rw [hL, hL]
    exact neg_lt_neg (hs y ⟨hy2, hy1.le.trans hp.2.le⟩ _ ⟨h2.1, h2.2.le.trans hp.2.le⟩ hy1.ne
      h2.2.ne (by linarith))
  refine ⟨min (rightSlope f p x - coneHi f K p) (coneLo f p - leftSlope f p y),
    lt_min (sub_pos.2 h1) (sub_pos.2 h3), fun v hv1 hv2 u hu hru ↦ ?_⟩
  have m1 := min_le_left (rightSlope f p x - coneHi f K p) (coneLo f p - leftSlope f p y)
  have m2 := min_le_right (rightSlope f p x - coneHi f K p) (coneLo f p - leftSlope f p y)
  rcases le_abs.1 hru with h | h
  · have hup : 0 < u - p := hr.trans_le h
    have hxu : x ≤ u := by
      rw [hx]
      exact (min_le_left _ _).trans (by linarith)
    have h4 : rightSlope f p x ≤ rightSlope f p u := by
      rcases hxu.eq_or_lt with e | e
      · rw [e]
      · rw [hR, hR]
        exact neg_le_neg (hs x ⟨hp.1.le.trans hx1.le, hx2⟩ u hu hx1.ne' (by linarith) e).le
    have h5 : v ≤ rightSlope f p u := by linarith
    unfold rightSlope at h5
    have h6 := (le_div_iff₀ hup).1 h5
    linarith
  · have hup : 0 < p - u := by linarith
    have hyu : u ≤ y := by
      rw [hy]
      exact le_trans (by linarith) (le_max_left _ _)
    have h4 : leftSlope f p u ≤ leftSlope f p y := by
      rcases hyu.eq_or_lt with e | e
      · rw [e]
      · rw [hL, hL]
        exact neg_le_neg (hs u hu y ⟨hy2, hy1.le.trans hp.2.le⟩ (by linarith) hy1.ne e).le
    have h5 : leftSlope f p u ≤ v := by linarith
    unfold leftSlope at h5
    have h6 := (div_le_iff₀ hup).1 h5
    linarith

/-- Directions with a small gap are close to the cone. -/
theorem exists_near_cone (hf : Shape f K) (hp : p ∈ Ioo 0 K) {o : ℝ} (ho : 0 < o) :
    ∃ q : ℝ, 0 < q ∧ ∀ v, gap f K p v ≤ q → coneLo f p - o ≤ v ∧ v ≤ coneHi f K p + o := by
  have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
  have hlh := coneLo_le_coneHi hf hp
  have h0 := gap_nonneg hf hp'
  have hlo : gap f K p (coneLo f p) = 0 := (gap_eq_zero_iff_mem hf hp).2 ⟨le_rfl, hlh⟩
  have hhi : gap f K p (coneHi f K p) = 0 := (gap_eq_zero_iff_mem hf hp).2 ⟨hlh, le_rfl⟩
  have h1 : 0 < gap f K p (coneHi f K p + o) := (h0 _).lt_of_ne fun h ↦ by
    have h2 := ((gap_eq_zero_iff_mem hf hp).1 h.symm).2
    linarith
  have h2 : 0 < gap f K p (coneLo f p - o) := (h0 _).lt_of_ne fun h ↦ by
    have h2 := ((gap_eq_zero_iff_mem hf hp).1 h.symm).1
    linarith
  obtain ⟨q, hq, hq1⟩ := exists_between (lt_min h1 h2)
  obtain ⟨hq2, hq3⟩ := lt_min_iff.1 hq1
  refine ⟨q, hq, fun v hv ↦ ⟨?_, ?_⟩⟩
  · by_contra h
    have h3 := (convexOn_gap hf hp').le_max_of_mem_Icc (mem_univ v) (mem_univ (coneLo f p))
      (z := coneLo f p - o) ⟨(not_le.1 h).le, by linarith⟩
    rw [hlo, max_eq_left (h0 v)] at h3
    linarith
  · by_contra h
    have h3 := (convexOn_gap hf hp').le_max_of_mem_Icc (mem_univ (coneHi f K p)) (mem_univ v)
      (z := coneHi f K p + o) ⟨by linarith, (not_le.1 h).le⟩
    rw [hhi, max_eq_right (h0 v)] at h3
    linarith

/-- **The gap grows slowly just outside the cone.** -/
theorem exists_gap_le (hf : Shape f K) (hp : p ∈ Ioo 0 K) {η : ℝ} (hη : 0 < η) :
    ∃ q s₀ : ℝ, 0 < q ∧ 0 < s₀ ∧ ∀ v V s : ℝ, gap f K p v ≤ q →
      V ∈ Icc (coneLo f p) (coneHi f K p) → 0 ≤ s → s ≤ s₀ →
        gap f K p (v + s * (v - V)) ≤ gap f K p v + η * s := by
  have hp' : p ∈ Icc 0 K := ⟨hp.1.le, hp.2.le⟩
  have hlh := coneLo_le_coneHi hf hp
  obtain ⟨D, hD⟩ : ∃ D, D = coneHi f K p - coneLo f p + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    linarith
  obtain ⟨o, ho, h1⟩ := exists_only_near hf hp (div_pos hη hD0)
  have ho' : 0 < min (o / 2) 1 := lt_min (half_pos ho) one_pos
  obtain ⟨q, hq, h2⟩ := exists_near_cone hf hp ho'
  refine ⟨q, o / (2 * D), hq, by positivity, fun v V s hv hV hs hs0 ↦ gap_le hp' fun u hu ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h2 v hv
  have m1 := min_le_left (o / 2) 1
  have m2 := min_le_right (o / 2) 1
  have h5 : |v - V| ≤ D := by
    rw [hD]
    exact abs_le.2 ⟨by linarith [hV.2], by linarith [hV.1]⟩
  have h6 : s * |v - V| ≤ o / 2 := by
    have h7 : s * |v - V| ≤ o / (2 * D) * D := mul_le_mul hs0 h5 (abs_nonneg _) (by positivity)
    have h8 : o / (2 * D) * D = o / 2 := by
      rw [← div_div, div_mul_cancel₀ _ hD0.ne']
    linarith
  have h7 : |s * (v - V)| ≤ o / 2 := by
    rwa [abs_mul, abs_of_nonneg hs]
  obtain ⟨h8, h9⟩ := abs_le.1 h7
  have h0 := gap_nonneg hf hp' v
  have hηs := mul_nonneg hη.le hs
  rcases le_or_gt (η / D) |u - p| with h | h
  · have h10 := h1 (v + s * (v - V)) (by linarith) (by linarith) u hu h
    linarith
  · have h10 := le_gap hf hu p v
    have h11 : (u - p) * (s * (v - V)) ≤ η * s := by
      have h12 : |u - p| * |v - V| ≤ η / D * D := mul_le_mul h.le h5 (abs_nonneg _) (by positivity)
      rw [div_mul_cancel₀ η hD0.ne'] at h12
      calc (u - p) * (s * (v - V)) ≤ |(u - p) * (s * (v - V))| := le_abs_self _
        _ = |u - p| * |v - V| * s := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs]
          ring
        _ ≤ η * s := mul_le_mul_of_nonneg_right h12 hs
    have h13 : f u - f p + (u - p) * (v + s * (v - V)) =
        f u - f p + (u - p) * v + (u - p) * (s * (v - V)) := by ring
    rw [h13]
    linarith

/-- **A short detour in a direction of the cone costs little.** -/
theorem exists_detour (hf : Shape f K) (hp : p ∈ Ioo 0 K) {η : ℝ} (hη : 0 < η) :
    ∃ q A : ℝ, 0 < q ∧ 1 < A ∧ ∀ T t d y : ℝ, 0 < t → A * t ≤ T → gap f K p (d / T) ≤ q →
      y / t ∈ Icc (coneLo f p) (coneHi f K p) →
        (T - t) * gap f K p ((d - y) / (T - t)) ≤ T * gap f K p (d / T) + η * t := by
  obtain ⟨q, s₀, hq, hs₀, h1⟩ := exists_gap_le hf hp hη
  refine ⟨q, 1 + 1 / s₀, hq, by linarith [one_div_pos.2 hs₀], fun T t d y ht hT hd hy ↦ ?_⟩
  have h2 : 1 / s₀ * t ≤ T - t := by linarith
  have h3 : 0 < T - t := (mul_pos (one_div_pos.2 hs₀) ht).trans_le h2
  have hT0 : 0 < T := by linarith
  have h4 : t / (T - t) ≤ s₀ := by
    rw [div_le_iff₀ h3]
    have h5 := mul_le_mul_of_nonneg_left h2 hs₀.le
    rwa [← mul_assoc, mul_one_div_cancel hs₀.ne', one_mul] at h5
  have h5 := h1 (d / T) (y / t) (t / (T - t)) hd hy (div_nonneg ht.le h3.le) h4
  have e1 : t / (T - t) * (T - t) = t := div_mul_cancel₀ t h3.ne'
  have e2 : d / T * T = d := div_mul_cancel₀ d hT0.ne'
  have e3 : y / t * t = y := div_mul_cancel₀ y ht.ne'
  have h6 : d / T + t / (T - t) * (d / T - y / t) = (d - y) / (T - t) := by
    rw [eq_div_iff h3.ne']
    linear_combination (d / T - y / t) * e1 + e2 - e3
  rw [h6] at h5
  have h7 := mul_le_mul_of_nonneg_left h5 h3.le
  have h8 : (T - t) * (gap f K p (d / T) + η * (t / (T - t))) =
      (T - t) * gap f K p (d / T) + η * t := by
    linear_combination η * e1
  rw [h8] at h7
  have h9 := mul_nonneg ht.le (gap_nonneg hf ⟨hp.1.le, hp.2.le⟩ (d / T))
  linarith

end KExclusionFlux.KExclusion.Price
