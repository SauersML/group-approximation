/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Turn
public import KExclusionFlux.KExclusion.Price.Typical

/-!
# The flux of K-exclusion in the mirror

`speed_mirror`: the speeds for the slopes `p` and `K - p` are the same.  In terms of the particles
this is the symmetry between particles and holes.

*Proof.*  With the time turned around a way from `0` to `y` is a way from `y` to `0`, and the prices
of steps to the right and to the left are exchanged (`price_turn`).  So the typical price for the
slope `K - p` in the direction `-v` is the one for the slope `p` in the direction `v`
(`typical_mirror`).  The speed is the least typical price for each unit of time.

So the flux has a corner at `p` if and only if it has one at `K - p`
(`not_differentiableAt_mirror`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

variable {a b : ℝ}

theorem meanPrice_mirror (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    meanPrice b a n (-y) = meanPrice a b n y := by
  have h1 : ∫ ω, price a b univ ω 0 n 0 y ∂blockLaw =
      ∫ ω, price b a univ (turn n ω) 0 n y 0 ∂blockLaw := by
    refine integral_congr_ae ?_
    filter_upwards [ae_between] with ω hω
    exact (price_turn_univ ha hb hω n 0 y).symm
  have h2 : ∫ ω, price b a univ (turn n ω) 0 n y 0 ∂blockLaw =
      ∫ ω, price b a univ ω 0 n y 0 ∂blockLaw := by
    have h3 := integral_map (μ := blockLaw) (measurable_turn n).aemeasurable
      (measurable_price b a univ 0 n y 0).aestronglyMeasurable
    rw [map_turn] at h3
    exact h3.symm
  have h4 := (identDistrib_price b a 0 n y 0).integral_eq
  rw [zero_sub] at h4
  unfold meanPrice
  rw [h1, h2, h4]

/-- **The typical price in the mirror.** -/
theorem typical_mirror (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (y : ℤ) :
    typical b a n (-y) = typical a b n y := by
  unfold typical
  refine congrArg limitRatio (funext fun k ↦ ?_)
  rw [mul_neg]
  exact meanPrice_mirror ha hb (k * n) (k * y)

/-- Some whole numbers give a direction with a small gap. -/
theorem exists_gap_div_le {f : ℝ → ℝ} {K p : ℝ} (hf : Shape f K) (hp : p ∈ Ioo 0 K) {η : ℝ}
    (hη : 0 < η) : ∃ (n : ℕ) (y : ℤ), 1 ≤ n ∧ gap f K p (y / n) ≤ η := by
  have hK : 0 < K := hp.1.trans hp.2
  obtain ⟨v, hv⟩ : ∃ v, v = coneLo f p := ⟨_, rfl⟩
  have h0 : gap f K p v = 0 := by
    rw [hv]
    exact (gap_eq_zero_iff_mem hf hp).2 ⟨le_rfl, coneLo_le_coneHi hf hp⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right v (div_pos hη hK))
  have hq : ((q.num : ℤ) : ℝ) / (q.den : ℕ) = q := (Rat.cast_def q).symm
  refine ⟨q.den, q.num, Nat.pos_of_ne_zero q.den_nz, ?_⟩
  rw [hq]
  refine gap_le ⟨hp.1.le, hp.2.le⟩ fun u hu ↦ ?_
  have h1 := le_gap hf hu p v
  rw [h0] at h1
  have h2 : (u - p) * ((q : ℝ) - v) ≤ K * ((q : ℝ) - v) :=
    mul_le_mul_of_nonneg_right (by linarith [hu.2, hp.1]) (by linarith)
  have h3 : K * ((q : ℝ) - v) ≤ K * (η / K) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  rw [mul_div_cancel₀ η hK.ne'] at h3
  linarith

theorem speed_le_mirror (K : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 (K : ℝ)) :
    speed K p ≤ speed K (K - p) := by
  have hp' : (K : ℝ) - p ∈ Ioo 0 (K : ℝ) := ⟨sub_pos.2 hp.2, sub_lt_self _ hp.1⟩
  have H := heightsArePrices hp.1.le hp.2.le
  have H' := heightsArePrices hp'.1.le hp'.2.le
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨n, y, hn, hy⟩ := exists_gap_div_le (shape_speed K) hp' hη
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := H'.typical_eq hp' hn y
  rw [sub_sub_cancel] at h1
  have h2 := H.typical_eq hp hn (-y)
  rw [typical_mirror hp.1.le hp'.1.le n y, h1] at h2
  have h3 := gap_nonneg (shape_speed K) ⟨hp.1.le, hp.2.le⟩ (((-y : ℤ) : ℝ) / n)
  have h4 := mul_left_cancel₀ hn0.ne' h2
  linarith

/-- **The speed in the mirror.** -/
theorem speed_mirror (K : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 (K : ℝ)) : speed K (K - p) = speed K p := by
  have hp' : (K : ℝ) - p ∈ Ioo 0 (K : ℝ) := ⟨sub_pos.2 hp.2, sub_lt_self _ hp.1⟩
  have h1 := speed_le_mirror K hp'
  rw [sub_sub_cancel] at h1
  exact h1.antisymm (speed_le_mirror K hp)

/-- A corner of the flux has a mirror image. -/
theorem not_differentiableAt_mirror {K : ℕ} {p : ℝ} (hp : p ∈ Ioo 0 (K : ℝ))
    (h : ¬ DifferentiableAt ℝ (speed K) p) : ¬ DifferentiableAt ℝ (speed K) (K - p) := by
  intro h1
  have h2 : DifferentiableAt ℝ (fun u : ℝ ↦ (K : ℝ) - u) p := by fun_prop
  have h3 : DifferentiableAt ℝ (fun u ↦ speed K (K - u)) p :=
    DifferentiableAt.comp (g := speed K) p h1 h2
  refine h (h3.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
  exact (speed_mirror K hu).symm

end KExclusionFlux.KExclusion.Price
