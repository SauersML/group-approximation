/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Defs

/-!
# Geometry of the templates

The relative neighbourhood graph lies in every template graph, every template graph lies in the
Gabriel graph, and the Gabriel graph lies in the Delaunay triangulation. A point far from both ends
of an edge has an empty disc nearby (statement (1.1) of the written proof).
-/

@[expose] public section

set_option autoImplicit false

open Metric Set

namespace ProximityRoutesKPZ

/-- The lune of `x` and `y` holds no point of `V`: the relative neighbourhood graph. -/
def rngAdj (V : Set ℂ) (x y : ℂ) : Prop :=
  x ≠ y ∧ Disjoint (ball x (dist x y) ∩ ball y (dist x y)) V

/-- The disc with diameter `[x, y]` holds no point of `V`: the Gabriel graph. -/
def gabrielAdj (V : Set ℂ) (x y : ℂ) : Prop :=
  x ≠ y ∧ Disjoint (ball ((x + y) / 2) (dist x y / 2)) V

lemma dist_similarity (x y z w : ℂ) :
    dist ((x + y) / 2 + (y - x) / 2 * z) ((x + y) / 2 + (y - x) / 2 * w)
      = dist x y / 2 * dist z w := by
  rw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm z w, norm_div,
    dist_comm x y, dist_eq_norm y x]
  norm_num

lemma ball_subset_region {S : Set ℂ} (hS : IsTemplate S) {x y : ℂ} (hxy : x ≠ y) :
    ball ((x + y) / 2) (dist x y / 2) ⊆ region S x y := by
  intro w hw
  have h2 : (y - x) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hxy.symm) two_ne_zero
  set z := (w - (x + y) / 2) / ((y - x) / 2) with hz
  have hw' : (x + y) / 2 + (y - x) / 2 * z = w := by
    rw [hz, mul_div_cancel₀ _ h2]; ring
  refine ⟨z, hS.disc_subset ?_, hw'⟩
  have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
  have h := dist_similarity x y z 0
  rw [hw', mul_zero, add_zero] at h
  rw [mem_ball] at hw ⊢
  rw [h] at hw
  exact (mul_lt_iff_lt_one_right hd).1 hw

lemma region_subset_lune {S : Set ℂ} (hS : IsTemplate S) {x y : ℂ} (hxy : x ≠ y) :
    region S x y ⊆ ball x (dist x y) ∩ ball y (dist x y) := by
  rintro w ⟨z, hz, rfl⟩
  have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
  obtain ⟨h1, h2⟩ := hS.subset_lune hz
  rw [mem_ball] at h1 h2
  have ex : (x + y) / 2 + (y - x) / 2 * (-1) = x := by ring
  have ey : (x + y) / 2 + (y - x) / 2 * 1 = y := by ring
  have key : ∀ w : ℂ, dist z w < 2 →
      dist ((x + y) / 2 + (y - x) / 2 * z) ((x + y) / 2 + (y - x) / 2 * w) < dist x y := by
    intro w hw
    rw [dist_similarity]
    calc dist x y / 2 * dist z w < dist x y / 2 * 2 := mul_lt_mul_of_pos_left hw hd
      _ = dist x y := by ring
  constructor
  · have := key (-1) h1
    rwa [ex] at this
  · have := key 1 h2
    rwa [ey] at this

lemma templateAdj_of_rngAdj {S : Set ℂ} (hS : IsTemplate S) {V : Set ℂ} {x y : ℂ}
    (h : rngAdj V x y) : templateAdj S V x y :=
  ⟨h.1, h.2.mono_left (region_subset_lune hS h.1)⟩

lemma gabrielAdj_of_templateAdj {S : Set ℂ} (hS : IsTemplate S) {V : Set ℂ} {x y : ℂ}
    (h : templateAdj S V x y) : gabrielAdj V x y :=
  ⟨h.1, h.2.mono_left (ball_subset_region hS h.1)⟩

lemma delaunayAdj_of_gabrielAdj {V : Set ℂ} {x y : ℂ} (h : gabrielAdj V x y) :
    delaunayAdj V x y := by
  have e : ∀ w : ℂ, w = x ∨ w = y → dist ((x + y) / 2) w = dist x y / 2 := by
    intro w hw
    have h' : ‖(x + y) / 2 - w‖ = ‖x - y‖ / 2 := by
      rcases hw with rfl | rfl
      · rw [show (w + y) / 2 - w = -((w - y) / 2) by ring, norm_neg, norm_div]; norm_num
      · rw [show (x + w) / 2 - w = (x - w) / 2 by ring, norm_div]; norm_num
    rwa [dist_eq_norm, dist_eq_norm]
  exact ⟨h.1, _, _, e x (Or.inl rfl), e y (Or.inr rfl), h.2⟩

lemma delaunayAdj_of_rngAdj {V : Set ℂ} {x y : ℂ} (h : rngAdj V x y) : delaunayAdj V x y := by
  refine delaunayAdj_of_gabrielAdj ⟨h.1, h.2.mono_left fun w hw => ?_⟩
  have hm : ∀ a : ℂ, dist ((x + y) / 2) a = dist x y / 2 → dist w a < dist x y := by
    intro a ha
    calc dist w a ≤ dist w ((x + y) / 2) + dist ((x + y) / 2) a := dist_triangle _ _ _
      _ < dist x y / 2 + dist x y / 2 := by rw [ha]; exact add_lt_add_left (mem_ball.1 hw) _
      _ = dist x y := by ring
  refine ⟨hm x ?_, hm y ?_⟩
  · rw [dist_eq_norm, show (x + y) / 2 - x = (y - x) / 2 by ring, norm_div, dist_comm,
      dist_eq_norm]
    norm_num
  · rw [dist_eq_norm, show (x + y) / 2 - y = (x - y) / 2 by ring, norm_div, dist_eq_norm]
    norm_num

/-- Every rule covered contains the relative neighbourhood graph. -/
lemma IsNetworkRule.of_rngAdj {E : Set ℂ → ℂ → ℂ → Prop} (hE : IsNetworkRule E) {V : Set ℂ}
    {x y : ℂ} (h : rngAdj V x y) : E V x y := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · exact templateAdj_of_rngAdj hS h
  · exact delaunayAdj_of_rngAdj h

/-- Statement (1.1) for template graphs: a point of an edge at distance at least `t` from both ends
is the centre of an empty disc of radius `t`. -/
lemma empty_disc_template {S : Set ℂ} (hS : IsTemplate S) {V : Set ℂ} {x y u : ℂ} {t : ℝ}
    (h : templateAdj S V x y) (hu : u ∈ segment ℝ x y) (hx : t ≤ dist u x) (hy : t ≤ dist u y) :
    Disjoint (ball u t) V := by
  have hsum : dist x u + dist u y = dist x y := dist_add_dist_of_mem_segment hu
  rw [dist_comm x u] at hsum
  obtain ⟨a, b, ha, hb, hab, hu'⟩ := hu
  have hum : dist u ((x + y) / 2) ≤ dist x y / 2 - t := by
    have hb' : b = 1 - a := by linarith
    have e : u - (x + y) / 2 = ((a - 1 / 2 : ℝ) : ℂ) * (x - y) := by
      rw [← hu', hb', Complex.real_smul, Complex.real_smul]; push_cast; ring
    have ex : u - x = ((1 - a : ℝ) : ℂ) * (y - x) := by
      rw [← hu', hb', Complex.real_smul, Complex.real_smul]; push_cast; ring
    have ey : u - y = ((a : ℝ) : ℂ) * (x - y) := by
      rw [← hu', hb', Complex.real_smul, Complex.real_smul]; push_cast; ring
    have n : ∀ (c : ℝ) (v : ℂ), ‖(c : ℂ) * v‖ = |c| * ‖v‖ := by
      intro c v; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [dist_eq_norm, e, n]
    rw [dist_eq_norm, ex, n, norm_sub_rev, ← dist_eq_norm, abs_of_nonneg (by linarith)] at hx
    rw [dist_eq_norm, ey, n, ← dist_eq_norm, abs_of_nonneg ha] at hy
    rw [← dist_eq_norm]
    have hd : 0 ≤ dist x y := dist_nonneg
    rcases le_total a (1 / 2) with h12 | h12
    · rw [abs_of_nonpos (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith)]; nlinarith
  refine (gabrielAdj_of_templateAdj hS h).2.mono_left (ball_subset_ball' ?_)
  linarith

/-- The distance from the centre of a disc to a point of a chord. -/
lemma normSq_sub_chord (x y o : ℂ) (a b : ℝ) (hab : a + b = 1) :
    Complex.normSq (a • x + b • y - o) =
      a * Complex.normSq (x - o) + b * Complex.normSq (y - o) - a * b * Complex.normSq (x - y) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Statement (1.1) for the Delaunay triangulation: near a point of an edge at distance at least `t`
from both ends there is an empty disc of radius `t / 2`. -/
lemma empty_disc_delaunay {V : Set ℂ} {x y u : ℂ} {t : ℝ} (h : delaunayAdj V x y)
    (hu : u ∈ segment ℝ x y) (ht : 0 ≤ t) (hx : t ≤ dist u x) (hy : t ≤ dist u y) :
    ∃ c : ℂ, dist c u ≤ t / 2 ∧ Disjoint (ball c (t / 2)) V := by
  obtain ⟨_, o, ρ, hox, hoy, hdisj⟩ := h
  obtain ⟨a, b, ha, hb, hab, hu'⟩ := hu
  have hρ : 0 ≤ ρ := hox ▸ dist_nonneg
  have sq : ∀ v w : ℂ, Complex.normSq (v - w) = dist v w ^ 2 := by
    intro v w
    rw [Complex.normSq_eq_norm_sq, dist_eq_norm]
  have ex : dist u x = b * dist x y := by
    have e : u - x = (b : ℂ) * (y - x) := by
      have ha' : a = 1 - b := by linarith
      rw [← hu', ha', Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, dist_comm,
      dist_eq_norm]
  have ey : dist u y = a * dist x y := by
    have e : u - y = (a : ℂ) * (x - y) := by
      have hb' : b = 1 - a := by linarith
      rw [← hu', hb', Complex.real_smul, Complex.real_smul]; push_cast; ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, ← dist_eq_norm]
  have hpow : dist u o ^ 2 + t ^ 2 ≤ ρ ^ 2 := by
    have key := normSq_sub_chord x y o a b hab
    rw [hu', sq, sq, sq, sq, dist_comm x o, dist_comm y o, hox, hoy] at key
    have hmul : t * t ≤ (b * dist x y) * (a * dist x y) :=
      mul_le_mul (ex ▸ hx) (ey ▸ hy) ht (mul_nonneg hb dist_nonneg)
    have hρρ : a * ρ ^ 2 + b * ρ ^ 2 = ρ ^ 2 := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hdρ : dist u o ≤ ρ := by
    have := dist_nonneg (x := u) (y := o)
    nlinarith [sq_nonneg t]
  have htρ : t ≤ ρ := by nlinarith [sq_nonneg (dist u o)]
  rcases lt_or_ge (dist u o) (t / 2) with hd | hd
  · refine ⟨o, by rw [dist_comm]; exact hd.le, hdisj.mono_left (ball_subset_ball ?_)⟩
    linarith
  rcases ht.eq_or_lt with h0 | hpos
  · refine ⟨u, by rw [dist_self]; linarith, ?_⟩
    rw [ball_eq_empty.2 (by linarith)]
    exact Set.empty_disjoint _
  have hD : 0 < dist u o := lt_of_lt_of_le (half_pos hpos) hd
  set l : ℝ := t / 2 / dist u o with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hD.le
  have hl1 : l ≤ 1 := (div_le_one hD).2 hd
  have hlD : l * dist u o = t / 2 := div_mul_cancel₀ _ hD.ne'
  refine ⟨AffineMap.lineMap u o l, ?_, hdisj.mono_left (ball_subset_ball' ?_)⟩
  · rw [dist_lineMap_left, Real.norm_of_nonneg hl0, hlD]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hlD]
    linarith

end ProximityRoutesKPZ
