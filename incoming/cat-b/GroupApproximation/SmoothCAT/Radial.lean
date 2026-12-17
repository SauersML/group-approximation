import GroupApproximation.SmoothCAT.ConicParts
import GroupApproximation.SmoothCAT.Steps

/-!
# The segments to a point in a space of curvature at most `-1` or at most `1`

Let `p` and `q` be points of segments from `x` and `y` to `o`, at the same distance from `o`. Then
`dist p q ≤ dist x y`. For curvature at most `1` this holds if `x` and `y` have distance at most `π / 2` from `o`.
The proof uses the inequality of Stewart twice, for `[x, o]` with the point `q`, and for `[y, o]` with the point `x`.

`IsCurved.exists_radial`: so there are maps `c` as in `IsRadial`.
-/

open Set Metric

namespace SmoothCAT

theorem contract_core_hyp {a b t p q X : ℝ} (t0 : 0 < t) (ta : t ≤ a) (tb : t ≤ b)
    (hX : Real.cosh (a - b) ≤ X)
    (k1 : p * Real.sinh a ≤ Real.sinh t * q + Real.sinh (a - t) * Real.cosh t)
    (k2 : q * Real.sinh b ≤ Real.sinh t * X + Real.sinh (b - t) * Real.cosh a) : p ≤ X := by
  have s0 : 0 < Real.sinh t := Real.sinh_pos_iff.2 t0
  have sa : Real.sinh t ≤ Real.sinh a := Real.sinh_le_sinh.2 ta
  have sb : Real.sinh t ≤ Real.sinh b := Real.sinh_le_sinh.2 tb
  have a0 : 0 < Real.sinh a := s0.trans_le sa
  have b0 : 0 < Real.sinh b := s0.trans_le sb
  have e : Real.sinh (a - t) * Real.cosh t * Real.sinh b + Real.sinh t * (Real.sinh (b - t) * Real.cosh a) =
      Real.sinh a * Real.sinh b - Real.sinh t * Real.sinh t * Real.cosh (a - b) := by
    rw [Real.sinh_sub, Real.sinh_sub, Real.cosh_sub]
    linear_combination Real.sinh a * Real.sinh b * Real.cosh_sq t
  have m1 := mul_le_mul_of_nonneg_right k1 b0.le
  have m2 := mul_le_mul_of_nonneg_left k2 s0.le
  have n1 : 0 ≤ (Real.sinh a * Real.sinh b - Real.sinh t * Real.sinh t) * (X - Real.cosh (a - b)) :=
    mul_nonneg (sub_nonneg.2 (mul_le_mul sa sb s0.le a0.le)) (sub_nonneg.2 hX)
  have n2 : 0 ≤ Real.sinh a * Real.sinh b * (Real.cosh (a - b) - 1) :=
    mul_nonneg (mul_pos a0 b0).le (sub_nonneg.2 (Real.one_le_cosh _))
  have k : p * (Real.sinh a * Real.sinh b) ≤ X * (Real.sinh a * Real.sinh b) := by linarith
  exact le_of_mul_le_mul_right k (mul_pos a0 b0)

theorem contract_core_sph {a b t p q X : ℝ} (t0 : 0 < t) (ta : t ≤ a) (tb : t ≤ b) (a1 : a ≤ Real.pi / 2)
    (b1 : b ≤ Real.pi / 2) (hX : X ≤ Real.cos (a - b))
    (k1 : Real.sin t * q + Real.sin (a - t) * Real.cos t ≤ Real.sin a * p)
    (k2 : Real.sin t * X + Real.sin (b - t) * Real.cos a ≤ Real.sin b * q) : X ≤ p := by
  have π0 := Real.pi_pos
  have s0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have sa : Real.sin t ≤ Real.sin a := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a1 ta
  have sb : Real.sin t ≤ Real.sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) b1 tb
  have a0 : 0 < Real.sin a := s0.trans_le sa
  have b0 : 0 < Real.sin b := s0.trans_le sb
  have e : Real.sin (a - t) * Real.cos t * Real.sin b + Real.sin t * (Real.sin (b - t) * Real.cos a) =
      Real.sin a * Real.sin b - Real.sin t * Real.sin t * Real.cos (a - b) := by
    rw [Real.sin_sub, Real.sin_sub, Real.cos_sub]
    linear_combination Real.sin a * Real.sin b * Real.sin_sq_add_cos_sq t
  have m1 := mul_le_mul_of_nonneg_left k1 b0.le
  have m2 := mul_le_mul_of_nonneg_left k2 s0.le
  have n1 : 0 ≤ (Real.sin a * Real.sin b - Real.sin t * Real.sin t) * (Real.cos (a - b) - X) :=
    mul_nonneg (sub_nonneg.2 (mul_le_mul sa sb s0.le a0.le)) (sub_nonneg.2 hX)
  have n2 : 0 ≤ Real.sin a * Real.sin b * (1 - Real.cos (a - b)) :=
    mul_nonneg (mul_pos a0 b0).le (sub_nonneg.2 (Real.cos_le_one _))
  have k : X * (Real.sin a * Real.sin b) ≤ p * (Real.sin a * Real.sin b) := by linarith
  exact le_of_mul_le_mul_right k (mul_pos a0 b0)

section

variable {Y : Type*} [MetricSpace Y] {o x y p q : Y}

theorem dist_le_of_center (h0 : dist p o = 0) (e : dist p o = dist q o) : dist p q ≤ dist x y := by
  have k1 : p = o := dist_eq_zero.1 h0
  have k2 : q = o := dist_eq_zero.1 (e.symm.trans h0)
  rw [k1, k2, dist_self]
  exact dist_nonneg

theorem IsHyperbolic.dist_le (H : IsHyperbolic Y) (hp : dist x p + dist p o = dist x o)
    (hq : dist y q + dist q o = dist y o) (e : dist p o = dist q o) : dist p q ≤ dist x y := by
  rcases (dist_nonneg : 0 ≤ dist p o).eq_or_lt with h0 | h0
  · exact dist_le_of_center h0.symm e
  have k1 := H.stewart x o p q hp
  have k2 := H.stewart y o q x hq
  have e1 : dist x p = dist x o - dist p o := by linarith
  have e2 : dist y q = dist y o - dist p o := by linarith
  rw [dist_comm o q, ← e, e1] at k1
  rw [dist_comm q x, dist_comm y x, dist_comm o x, ← e, e2] at k2
  have hX : Real.cosh (dist x o - dist y o) ≤ Real.cosh (dist x y) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (dist_nonneg : 0 ≤ dist x y)]
    exact abs_dist_sub_le x y o
  have k := contract_core_hyp h0 (by linarith [dist_nonneg (x := x) (y := p)])
    (by linarith [dist_nonneg (x := y) (y := q)]) hX k1 k2
  rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at k

theorem IsSpherical.dist_le (H : IsSpherical Y) (hx : dist x o ≤ Real.pi / 2) (hy : dist y o ≤ Real.pi / 2)
    (hp : dist x p + dist p o = dist x o) (hq : dist y q + dist q o = dist y o) (e : dist p o = dist q o) :
    dist p q ≤ dist x y := by
  have π0 := Real.pi_pos
  rcases (dist_nonneg : 0 ≤ dist p o).eq_or_lt with h0 | h0
  · exact dist_le_of_center h0.symm e
  have k1 := H.stewart x o p (by linarith) hp q
  have k2 := H.stewart y o q (by linarith) hq x
  have e1 : dist x p = dist x o - dist p o := by linarith
  have e2 : dist y q = dist y o - dist p o := by linarith
  rw [dist_comm o q, ← e, e1] at k1
  rw [dist_comm q x, dist_comm y x, dist_comm o x, ← e, e2] at k2
  have hX : Real.cos (dist x y) ≤ Real.cos (dist x o - dist y o) := by
    rw [← Real.cos_abs (dist x o - dist y o)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (H.le_pi x y) (abs_dist_sub_le x y o)
  have k := contract_core_sph h0 (by linarith [dist_nonneg (x := x) (y := p)])
    (by linarith [dist_nonneg (x := y) (y := q)]) hx hy hX k1 k2
  by_contra h
  exact absurd k (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi dist_nonneg (H.le_pi p q) (not_le.1 h)))

theorem exists_radial {R : ℝ}
    (ex : ∀ x, dist x o ≤ R → ∀ s, 0 ≤ s → s ≤ dist x o → ∃ p, dist x p = s ∧ dist p o = dist x o - s)
    (ct : ∀ x y p q, dist x o ≤ R → dist y o ≤ R → dist x p + dist p o = dist x o →
      dist y q + dist q o = dist y o → dist p o = dist q o → dist p q ≤ dist x y) :
    ∃ c : ℝ → Y → Y, IsRadial o R c := by
  have ex' : ∀ (s : ℝ) (x : Y), ∃ p, dist x o ≤ R → 0 ≤ s → s ≤ dist x o →
      dist x p = s ∧ dist p o = dist x o - s := fun s x => by
    by_cases h : dist x o ≤ R ∧ 0 ≤ s ∧ s ≤ dist x o
    · obtain ⟨p, hp⟩ := ex x h.1 s h.2.1 h.2.2
      exact ⟨p, fun _ _ _ => hp⟩
    · exact ⟨x, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose c hc using ex'
  refine ⟨c, fun x s h1 h2 h3 => (hc s x h1 h2 h3).1, fun x s h1 h2 h3 => (hc s x h1 h2 h3).2,
    fun x s t h1 h2 h3 h4 => ?_, fun x y s t h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · obtain ⟨a1, a2⟩ := hc s x h1 h2 (by linarith)
    obtain ⟨b1, b2⟩ := hc t (c s x) (by rw [a2]; linarith) h3 (by rw [a2]; linarith)
    obtain ⟨d1, d2⟩ := hc (s + t) x h1 (by linarith) h4
    rw [a2] at b2
    have k1 := dist_triangle x (c s x) (c t (c s x))
    have k2 := dist_triangle x (c t (c s x)) o
    have k3 : dist x (c t (c s x)) = s + t := le_antisymm (by linarith) (by linarith)
    have k := ct x x (c t (c s x)) (c (s + t) x) h1 h1 (by rw [k3, b2]; ring) (by rw [d1, d2]; ring)
      (by rw [b2, d2]; ring)
    rw [dist_self] at k
    exact dist_le_zero.1 k
  · obtain ⟨a1, a2⟩ := hc s x h1 h3 h5
    obtain ⟨b1, b2⟩ := hc t y h2 h4 h6
    exact ct x y (c s x) (c t y) h1 h2 (by rw [a1, a2]; ring) (by rw [b1, b2]; ring) (by rw [a2, b2, h7])

end

/-- The maps along the segments to `o`, in the ball of radius `R`, for both curvatures. -/
theorem IsCurved.exists_radial {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (h : IsCurved D Y) (o : Y) {R : ℝ}
    (hR : D = sphLaw → R ≤ Real.pi / 2) : ∃ c : ℝ → Y → Y, IsRadial o R c := by
  rcases h with ⟨-, H⟩ | ⟨hD, H⟩
  · refine SmoothCAT.exists_radial (fun x _ s s0 s1 => ?_) fun x y p q _ _ hp hq e => H.dist_le hp hq e
    obtain ⟨γ, g0, g1, g2⟩ := H.geodesic x o
    have d0 : 0 ≤ dist x o := dist_nonneg
    have e1 := g2 0 ⟨le_rfl, d0⟩ s ⟨s0, s1⟩
    have e2 := g2 s ⟨s0, s1⟩ _ ⟨d0, le_rfl⟩
    rw [g0, zero_sub, abs_neg, abs_of_nonneg s0] at e1
    rw [g1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s1)] at e2
    exact ⟨γ s, e1, e2⟩
  · have R1 := hR hD
    have π0 := Real.pi_pos
    exact SmoothCAT.exists_radial (fun x hx s s0 s1 => H.seg x o (by linarith) s ⟨s0, s1⟩)
      fun x y p q hx hy hp hq e => H.dist_le (hx.trans R1) (hy.trans R1) hp hq e

end SmoothCAT
