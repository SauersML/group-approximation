/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Nets
public import LightRoadNetworks.Report
/-!
# Sets in a thin tube

A set lies in a tube of direction `v` and width `δ` if the difference of any two of its points is within `δ` of a multiple
of the unit vector `v`. Then products of differences are products of numbers up to `δ ^ 2` (`Tube.abs_inner_sub_le`). So for
points that are not too close to each other it makes sense to say that two points are on the same side of a third
(`Tube.sign`).
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks.Places

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set `S` lies in a tube of direction `v` and width `δ`. -/
structure Tube (S : Set E) (v : E) (δ : ℝ) : Prop where
  norm_eq : ‖v‖ = 1
  near : ∀ x ∈ S, ∀ y ∈ S, ‖(x - y) - inner ℝ v (x - y) • v‖ ≤ δ

#report in theorem inner_split {v : E} (hv : ‖v‖ = 1) (x y : E) :
    inner ℝ x y = inner ℝ v x * inner ℝ v y +
      inner ℝ (x - inner ℝ v x • v) (y - inner ℝ v y • v) := by
  have h : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hc : inner ℝ x v = inner ℝ v x := real_inner_comm v x
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h, hc]
  ring

#report in theorem norm_sub_inner_smul_le {v : E} (hv : ‖v‖ = 1) (x : E) : ‖x - inner ℝ v x • v‖ ≤ ‖x‖ := by
  have h := inner_split hv x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  linarith [mul_self_nonneg (inner ℝ v x : ℝ)]

#report in /-- Points near a line lie in a tube. -/
theorem tube_of_line {S : Set E} {p v : E} {c : ℝ} (hv : ‖v‖ = 1)
    (h : ∀ x ∈ S, ∃ t : ℝ, dist x (p + t • v) ≤ c) : Tube S v (2 * c) := by
  refine ⟨hv, fun x hx y hy ↦ ?_⟩
  obtain ⟨t, ht⟩ := h x hx
  obtain ⟨s, hs⟩ := h y hy
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  obtain ⟨g, hg⟩ : ∃ g : E, g = (x - (p + t • v)) - (y - (p + s • v)) := ⟨_, rfl⟩
  have e : x - y = g + (t - s) • v := by
    rw [hg]
    module
  have e' : (x - y) - inner ℝ v (x - y) • v = g - inner ℝ v g • v := by
    rw [e, inner_add_right, real_inner_smul_right, hvv, mul_one, add_smul, add_sub_add_right_eq_sub]
  rw [e']
  refine (norm_sub_inner_smul_le hv g).trans ?_
  rw [hg]
  refine (norm_sub_le _ _).trans ?_
  rw [dist_eq_norm] at ht hs
  linarith

namespace Tube

variable {S : Set E} {v : E} {δ : ℝ}

#report in theorem mono {S' : Set E} (h : Tube S v δ) (hS : S' ⊆ S) : Tube S' v δ :=
  ⟨h.norm_eq, fun x hx y hy ↦ h.near x (hS hx) y (hS hy)⟩

#report in theorem neg (h : Tube S v δ) : Tube S (-v) δ := by
  refine ⟨by rw [norm_neg, h.norm_eq], fun x hx y hy ↦ ?_⟩
  rw [inner_neg_left, neg_smul, smul_neg, neg_neg]
  exact h.near x hx y hy

#report in /-- Products of differences are products of coordinates, up to `δ ^ 2`. -/
theorem abs_inner_sub_le (h : Tube S v δ) {x y z z' : E} (hx : x ∈ S) (hz : z ∈ S) (hy : y ∈ S)
    (hz' : z' ∈ S) :
    |inner ℝ (x - z) (y - z') - inner ℝ v (x - z) * inner ℝ v (y - z')| ≤ δ ^ 2 := by
  rw [inner_split h.norm_eq (x - z) (y - z'), add_sub_cancel_left, sq]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.near x hx z hz) (h.near y hy z' hz')
    (norm_nonneg _) ((norm_nonneg _).trans (h.near x hx z hz)))

#report in theorem abs_coord_le (h : Tube S v δ) (x y : E) : |inner ℝ v (x - y)| ≤ dist x y := by
  have h1 := abs_real_inner_le_norm v (x - y)
  rwa [h.norm_eq, one_mul, ← dist_eq_norm] at h1

#report in theorem dist_le (h : Tube S v δ) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ |inner ℝ v (x - y)| + δ := by
  have h1 : ‖(inner ℝ v (x - y) : ℝ) • v‖ = |inner ℝ v (x - y)| := by
    rw [norm_smul, h.norm_eq, mul_one, Real.norm_eq_abs]
  have h2 := norm_add_le ((x - y) - inner ℝ v (x - y) • v) (inner ℝ v (x - y) • v)
  rw [sub_add_cancel, h1, ← dist_eq_norm] at h2
  linarith [h.near x hx y hy]

#report in theorem dist_sq_le (h : Tube S v δ) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ^ 2 ≤ inner ℝ v (x - y) ^ 2 + δ ^ 2 := by
  have h1 := (abs_le.1 (h.abs_inner_sub_le hx hy hx hy)).2
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm] at h1
  linarith [sq (inner ℝ v (x - y) : ℝ)]

#report in /-- Two points far from `z` are on the same side of `z`, or on opposite sides. -/
theorem sign (h : Tube S v δ) (hδ : 0 < δ) {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxz : 3 * δ ≤ dist x z) (hyz : 3 * δ ≤ dist y z) :
    (0 < inner ℝ v (x - z) * inner ℝ v (y - z) ∧ 0 < inner ℝ (x - z) (y - z)) ∨
      (inner ℝ v (x - z) * inner ℝ v (y - z) < 0 ∧ inner ℝ (x - z) (y - z) < 0) := by
  have h1 : 2 * δ ≤ |inner ℝ v (x - z)| := by linarith [h.dist_le hx hz]
  have h2 : 2 * δ ≤ |inner ℝ v (y - z)| := by linarith [h.dist_le hy hz]
  have h3 : 2 * δ * (2 * δ) ≤ |inner ℝ v (x - z) * inner ℝ v (y - z)| := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (by linarith) (abs_nonneg _)
  have h4 := abs_le.1 (h.abs_inner_sub_le hx hz hy hz)
  have h5 : 0 < δ ^ 2 := by positivity
  have h6 : 2 * δ * (2 * δ) = 4 * δ ^ 2 := by ring
  rcases le_or_gt 0 (inner ℝ v (x - z) * inner ℝ v (y - z) : ℝ) with h7 | h7
  · rw [abs_of_nonneg h7] at h3
    exact Or.inl ⟨by linarith, by linarith [h4.1]⟩
  · rw [abs_of_neg h7] at h3
    exact Or.inr ⟨h7, by linarith [h4.2]⟩

#report in /-- Being on the same side is transitive. -/
theorem same_side_iff (h : Tube S v δ) (hδ : 0 < δ) {x y w z : E} (hx : x ∈ S) (hy : y ∈ S)
    (hw : w ∈ S) (hz : z ∈ S) (hxz : 3 * δ ≤ dist x z) (hyz : 3 * δ ≤ dist y z)
    (hwz : 3 * δ ≤ dist w z) :
    0 < (inner ℝ (x - z) (y - z) : ℝ) ↔
      (0 < (inner ℝ (x - z) (w - z) : ℝ) ↔ 0 < (inner ℝ (y - z) (w - z) : ℝ)) := by
  have hww : 0 < (inner ℝ v (w - z) : ℝ) * inner ℝ v (w - z) := by
    rcases h.sign hδ hw hw hz hwz hwz with h1 | h1
    · exact h1.1
    · exact absurd h1.1 (not_lt.2 (mul_self_nonneg _))
  have key : 0 < (inner ℝ v (x - z) * inner ℝ v (w - z)) * (inner ℝ v (y - z) * inner ℝ v (w - z)) ↔
      0 < (inner ℝ v (x - z) * inner ℝ v (y - z) : ℝ) := by
    have e : (inner ℝ v (x - z) * inner ℝ v (w - z)) * (inner ℝ v (y - z) * inner ℝ v (w - z)) =
        (inner ℝ v (x - z) * inner ℝ v (y - z)) * (inner ℝ v (w - z) * inner ℝ v (w - z) : ℝ) := by ring
    rw [e]
    exact mul_pos_iff_of_pos_right hww
  rcases h.sign hδ hx hw hz hxz hwz with h1 | h1 <;> rcases h.sign hδ hy hw hz hyz hwz with h2 | h2 <;>
    rcases h.sign hδ hx hy hz hxz hyz with h3 | h3
  · exact iff_of_true h3.2 (iff_of_true h1.2 h2.2)
  · exact absurd (key.1 (mul_pos h1.1 h2.1)) (not_lt.2 h3.1.le)
  · exact absurd (key.2 h3.1) (not_lt.2 (mul_neg_of_pos_of_neg h1.1 h2.1).le)
  · exact iff_of_false (not_lt.2 h3.2.le) fun h4 ↦ absurd (h4.1 h1.2) (not_lt.2 h2.2.le)
  · exact absurd (key.2 h3.1) (not_lt.2 (mul_neg_of_neg_of_pos h1.1 h2.1).le)
  · exact iff_of_false (not_lt.2 h3.2.le) fun h4 ↦ absurd (h4.2 h2.2) (not_lt.2 h1.2.le)
  · exact iff_of_true h3.2 (iff_of_false (not_lt.2 h1.2.le) (not_lt.2 h2.2.le))
  · exact absurd (key.1 (mul_pos_of_neg_of_neg h1.1 h2.1)) (not_lt.2 h3.1.le)

#report in theorem dist_le_add_div (h : Tube S v δ) {x y : E} (hx : x ∈ S) (hy : y ∈ S) {c : ℝ} (hc : 0 < c)
    (hxy : c ≤ |inner ℝ v (x - y)|) : dist x y ≤ |inner ℝ v (x - y)| + δ ^ 2 / (2 * c) := by
  have h2c : 0 < 2 * c := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ ^ 2 / (2 * c) := ⟨_, rfl⟩
  have h0 : 0 ≤ t := by
    rw [ht]
    positivity
  have h1 : t * (2 * c) = δ ^ 2 := by
    rw [ht]
    exact div_mul_cancel₀ _ h2c.ne'
  rw [← ht]
  refine (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) h0)).1 ?_
  refine (h.dist_sq_le hx hy).trans ?_
  have h2 := mul_le_mul_of_nonneg_right hxy h0
  rw [add_sq, sq_abs]
  linarith [sq_nonneg t]

#report in /-- The detour over a point between two others is of second order in the width. -/
theorem dist_add_dist_le (h : Tube S v δ) {a p b : E} (ha : a ∈ S) (hp : p ∈ S) (hb : b ∈ S) {c : ℝ}
    (hc : 0 < c) (h1 : c ≤ |inner ℝ v (p - a)|) (h2 : c ≤ |inner ℝ v (b - p)|)
    (h12 : 0 < (inner ℝ v (p - a) * inner ℝ v (b - p) : ℝ)) :
    dist a p + dist p b ≤ dist a b + δ ^ 2 / c := by
  have h3 := h.dist_le_add_div hp ha hc h1
  have h4 := h.dist_le_add_div hb hp hc h2
  have h5 := h.abs_coord_le b a
  have e : b - a = (p - a) + (b - p) := by abel
  rw [e, inner_add_right] at h5
  have h6 : |inner ℝ v (p - a) + inner ℝ v (b - p)| = |inner ℝ v (p - a)| + |inner ℝ v (b - p)| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h12 with h7 | h7
    · rw [abs_of_pos h7.1, abs_of_pos h7.2, abs_of_pos (add_pos h7.1 h7.2)]
    · rw [abs_of_neg h7.1, abs_of_neg h7.2, abs_of_neg (add_neg h7.1 h7.2)]
      ring
  rw [h6] at h5
  have h7 : δ ^ 2 / c = δ ^ 2 / (2 * c) + δ ^ 2 / (2 * c) := by
    rw [← two_mul, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = δ ^ 2 / (2 * c) := ⟨_, rfl⟩
  rw [← ht] at h3 h4 h7
  rw [dist_comm a p, dist_comm p b, dist_comm a b, h7]
  linarith

end Tube

#report in /-- A point with a small detour is near the segment. -/
theorem exists_mem_segment_of_add_le {a b v : E} {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h : dist a v + dist v b ≤ (1 + η) * dist a b) :
    ∃ y ∈ segment ℝ a b, dist v y ^ 2 ≤ 4 * η * dist a b ^ 2 := by
  have hL : 0 ≤ dist a b := dist_nonneg
  have hs : 0 ≤ dist a v := dist_nonneg
  have hr : 0 ≤ dist v b := dist_nonneg
  have tri : dist a b ≤ dist a v + dist v b := dist_triangle _ _ _
  have tri' : dist v b ≤ dist a v + dist a b := by
    rw [dist_comm a v]
    exact dist_triangle _ _ _
  have hI : dist v b ^ 2 = dist a v ^ 2 - 2 * inner ℝ (v - a) (b - a) + dist a b ^ 2 := by
    rw [dist_eq_norm v b, dist_comm a v, dist_eq_norm v a, dist_comm a b, dist_eq_norm b a,
      ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have hηL : 0 ≤ η * dist a b := mul_nonneg hη hL
  have hηL2 : 0 ≤ η * dist a b ^ 2 := by positivity
  have hsq : (η * dist a b) ^ 2 ≤ η * dist a b ^ 2 := by
    have h1 : (η * dist a b) ^ 2 = η * (η * dist a b ^ 2) := by ring
    rw [h1]
    exact mul_le_of_le_one_left hηL2 hη1
  rcases le_or_gt (inner ℝ (v - a) (b - a) : ℝ) 0 with h1 | h1
  · refine ⟨a, left_mem_segment ℝ a b, ?_⟩
    have h2 : dist a b ≤ dist v b := by
      refine (sq_le_sq₀ hL hr).1 ?_
      linarith [sq_nonneg (dist a v)]
    have h3 : dist v a ≤ η * dist a b := by
      rw [dist_comm]
      linarith
    have h4 := pow_le_pow_left₀ dist_nonneg h3 2
    linarith
  rcases le_or_gt (dist a b ^ 2) (inner ℝ (v - a) (b - a) : ℝ) with h2 | h2
  · refine ⟨b, right_mem_segment ℝ a b, ?_⟩
    have h3 : dist a b ≤ dist a v := by
      refine (sq_le_sq₀ hL hs).1 ?_
      linarith [sq_nonneg (dist v b)]
    have h4 : dist v b ≤ η * dist a b := by linarith
    have h5 := pow_le_pow_left₀ dist_nonneg h4 2
    linarith
  have hL2 : 0 < dist a b ^ 2 := h1.trans h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ (v - a) (b - a) / dist a b ^ 2 := ⟨_, rfl⟩
  have hcL : c * dist a b ^ 2 = inner ℝ (v - a) (b - a) := by
    rw [hc]
    exact div_mul_cancel₀ _ hL2.ne'
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact div_nonneg h1.le hL2.le
  have hc1 : c ≤ 1 := by
    rw [hc]
    exact (div_le_one hL2).2 h2.le
  refine ⟨a + c • (b - a), ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨c, ⟨hc0, hc1⟩, rfl⟩
  have e : dist v (a + c • (b - a)) ^ 2 = dist a v ^ 2 - c * inner ℝ (v - a) (b - a) := by
    have e1 : v - (a + c • (b - a)) = (v - a) - c • (b - a) := by abel
    rw [dist_eq_norm, e1, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← dist_eq_norm, ← dist_eq_norm, dist_comm v a, dist_comm b a]
    linear_combination c * hcL
  have hCS : (inner ℝ (v - a) (b - a) : ℝ) ≤ dist a v * dist a b := by
    have h3 := real_inner_le_norm (v - a) (b - a)
    rwa [← dist_eq_norm, ← dist_eq_norm, dist_comm v a, dist_comm b a] at h3
  have h3 : dist a v * dist a b - inner ℝ (v - a) (b - a) ≤ η * dist a b ^ 2 := by
    have h4 : (dist a v + dist v b - dist a b) * (dist v b + dist a b - dist a v) ≤
        η * dist a b * (2 * dist a b) := by
      refine mul_le_mul (by linarith) (by linarith) ?_ hηL
      have h5 : dist a v ≤ dist a b + dist v b := dist_triangle_right a v b
      linarith
    linarith
  have h4 : dist a v * dist a b + inner ℝ (v - a) (b - a) ≤ 4 * dist a b ^ 2 := by
    have h5 : dist a v ≤ 2 * dist a b := by
      have h6 : η * dist a b ≤ 1 * dist a b := mul_le_mul_of_nonneg_right hη1 hL
      linarith
    have h7 := mul_le_mul_of_nonneg_right h5 hL
    linarith
  have h5 : (dist a v * dist a b - inner ℝ (v - a) (b - a)) *
      (dist a v * dist a b + inner ℝ (v - a) (b - a)) ≤ η * dist a b ^ 2 * (4 * dist a b ^ 2) :=
    mul_le_mul h3 h4 (add_nonneg (mul_nonneg hs hL) h1.le) hηL2
  rw [e]
  refine le_of_mul_le_mul_right ?_ hL2
  have h6 : (dist a v ^ 2 - c * inner ℝ (v - a) (b - a)) * dist a b ^ 2 =
      (dist a v * dist a b - inner ℝ (v - a) (b - a)) * (dist a v * dist a b + inner ℝ (v - a) (b - a)) := by
    linear_combination (-(inner ℝ (v - a) (b - a) : ℝ)) * hcL
  rw [h6]
  linarith

#report in /-- A place that is flat enough gives a tube. -/
theorem exists_tube_of_beta_lt {d : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin d))} {q u : EuclideanSpace ℝ (Fin d)}
    {r D c : ℝ} (hu : ‖u‖ = 1) (hr : 0 ≤ r) (hD : 0 < D) (h : beta Γ q r D < c) :
    ∃ v, Tube (Γ ∩ closedBall q r) v (2 * (c * D)) := by
  have hne : {b : ℝ | 0 ≤ b ∧ ∃ p v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      ∀ x ∈ Γ ∩ closedBall q r, ∃ t : ℝ, dist x (p + t • v) ≤ b * D}.Nonempty := by
    refine ⟨r / D, div_nonneg hr hD.le, q, u, hu, fun x hx ↦ ⟨0, ?_⟩⟩
    rw [zero_smul, add_zero, div_mul_cancel₀ _ hD.ne']
    exact mem_closedBall.1 hx.2
  obtain ⟨b, ⟨-, p, v, hv, hb⟩, hbc⟩ := exists_lt_of_csInf_lt hne h
  refine ⟨v, tube_of_line (p := p) hv fun x hx ↦ ?_⟩
  obtain ⟨t, ht⟩ := hb x hx
  exact ⟨t, ht.trans (mul_le_mul_of_nonneg_right hbc.le hD.le)⟩

end LightRoadNetworks.Places
