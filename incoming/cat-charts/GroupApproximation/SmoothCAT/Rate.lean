import GroupApproximation.SmoothCAT.ConicParts

/-!
# The first variation of the distance

Let `y` be much closer to `w` than `x` is, and let `x` be at distance at most 1 from `w`. On the way from `x` to `y`
the distance from `w` decreases at first, at a rate of at least `1 / 2` (`IsCurved.rate`).

For both curvatures this follows from Stewart's inequality: its derivative at the point `x` is known.
-/

open Set Metric Filter Topology

namespace SmoothCAT

theorem nonneg_near {W : ℝ → ℝ} {w : ℝ} (h : HasDerivAt W w 0) (h0 : W 0 = 0) (hw : 0 < w) :
    ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → 0 ≤ W s := by
  have k := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hw)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 k)
  refine ⟨ε / 2, half_pos ε0, fun s s0 s1 => ?_⟩
  rcases s0.eq_or_lt with e | s0'
  · rw [← e, h0]
  · have k1 : 0 < slope W 0 s := hε (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg s0]
      linarith) s0'.ne'
    rw [slope_def_field, h0, sub_zero, sub_zero] at k1
    by_contra k2
    exact absurd k1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_le.1 k2).le s0))

theorem rate_core_hyp {A B L : ℝ} (B0 : 0 ≤ B) (A0 : 0 < A) (h1 : 4 * B ≤ A) (h2 : A - B ≤ L) :
    ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η →
      Real.sinh (L - s) * Real.cosh A + Real.sinh s * Real.cosh B ≤ Real.cosh (A - s / 2) * Real.sinh L := by
  have L0 : 0 < L := by linarith
  have d1 : HasDerivAt (fun s : ℝ => A - s / 2) (-(1 / 2)) 0 := ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_sub A
  have d2 : HasDerivAt (fun s : ℝ => L - s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub L
  have d : HasDerivAt (fun s : ℝ => Real.cosh (A - s / 2) * Real.sinh L -
      (Real.sinh (L - s) * Real.cosh A + Real.sinh s * Real.cosh B))
      (Real.cosh L * Real.cosh A - Real.cosh B - 1 / 2 * (Real.sinh A * Real.sinh L)) 0 := by
    refine ((d1.cosh.mul_const (Real.sinh L)).sub ((d2.sinh.mul_const (Real.cosh A)).add
      ((Real.hasDerivAt_sinh 0).mul_const (Real.cosh B)))).congr_deriv ?_
    simp only [zero_div, sub_zero, Real.cosh_zero]
    ring
  have pos : 0 < Real.cosh L * Real.cosh A - Real.cosh B - 1 / 2 * (Real.sinh A * Real.sinh L) := by
    have k1 := Real.cosh_sub L A
    have k2 := Real.one_le_cosh (L - A)
    have k3 : Real.sinh B < Real.sinh A := Real.sinh_lt_sinh.2 (by linarith)
    have k4 : Real.sinh B ≤ Real.sinh L := Real.sinh_le_sinh.2 (by linarith)
    have k5 : 0 ≤ Real.sinh B := Real.sinh_nonneg_iff.2 B0
    have k6 : 0 < Real.sinh L := Real.sinh_pos_iff.2 L0
    have k7 := Real.cosh_sq B
    have k8 := Real.one_le_cosh B
    have k9 : Real.sinh B * Real.sinh B < Real.sinh A * Real.sinh L :=
      (mul_le_mul_of_nonneg_left k4 k5).trans_lt (mul_lt_mul_of_pos_right k3 k6)
    nlinarith
  obtain ⟨η, η0, k⟩ := nonneg_near d (by
    show Real.cosh (A - 0 / 2) * Real.sinh L -
      (Real.sinh (L - 0) * Real.cosh A + Real.sinh 0 * Real.cosh B) = 0
    rw [zero_div, sub_zero, sub_zero, Real.sinh_zero]
    ring) pos
  refine ⟨η, η0, fun s s0 s1 => ?_⟩
  have k' : 0 ≤ Real.cosh (A - s / 2) * Real.sinh L -
      (Real.sinh (L - s) * Real.cosh A + Real.sinh s * Real.cosh B) := k s s0 s1
  linarith

theorem rate_core_sph {A B L : ℝ} (B0 : 0 ≤ B) (A0 : 0 < A) (A1 : A ≤ 1) (h1 : 4 * B ≤ A) (h2 : A - B ≤ L)
    (h3 : L ≤ A + B) :
    ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η →
      Real.cos (A - s / 2) * Real.sin L ≤ Real.sin (L - s) * Real.cos A + Real.sin s * Real.cos B := by
  have L0 : 0 < L := by linarith
  have d1 : HasDerivAt (fun s : ℝ => A - s / 2) (-(1 / 2)) 0 := ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_sub A
  have d2 : HasDerivAt (fun s : ℝ => L - s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub L
  have d : HasDerivAt (fun s : ℝ => (Real.sin (L - s) * Real.cos A + Real.sin s * Real.cos B) -
      Real.cos (A - s / 2) * Real.sin L)
      (Real.cos B - Real.cos L * Real.cos A - 1 / 2 * (Real.sin A * Real.sin L)) 0 := by
    refine (((d2.sin.mul_const (Real.cos A)).add ((Real.hasDerivAt_sin 0).mul_const (Real.cos B))).sub
      (d1.cos.mul_const (Real.sin L))).congr_deriv ?_
    simp only [zero_div, sub_zero, Real.cos_zero]
    ring
  have half : ∀ t, 0 ≤ t → t ≤ 5 / 4 → t / 2 ≤ Real.sin t := fun t t0 t1 => by
    have p1 := Real.pi_gt_three
    have p2 := Real.pi_le_four
    have k := Real.mul_le_sin t0 (by linarith)
    have k1 : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]
      linarith
    have k2 := mul_le_mul_of_nonneg_right k1 t0
    linarith
  have pos : 0 < Real.cos B - Real.cos L * Real.cos A - 1 / 2 * (Real.sin A * Real.sin L) := by
    have k1 := Real.cos_sub L A
    have k2 := Real.cos_le_one (L - A)
    have k3 := Real.one_sub_sq_div_two_le_cos (x := B)
    have k4 : A / 2 * (L / 2) ≤ Real.sin A * Real.sin L :=
      mul_le_mul (half A A0.le (by linarith)) (half L L0.le (by linarith)) (by linarith)
        ((by linarith : 0 ≤ A / 2).trans (half A A0.le (by linarith)))
    have k5 : 4 * B * (3 * B) ≤ A * L := mul_le_mul h1 (by linarith) (by linarith) A0.le
    have k6 : 0 < A * L := mul_pos A0 L0
    nlinarith
  obtain ⟨η, η0, k⟩ := nonneg_near d (by
    show (Real.sin (L - 0) * Real.cos A + Real.sin 0 * Real.cos B) - Real.cos (A - 0 / 2) * Real.sin L = 0
    rw [zero_div, sub_zero, sub_zero, Real.sin_zero]
    ring) pos
  refine ⟨η, η0, fun s s0 s1 => ?_⟩
  have k' : 0 ≤ (Real.sin (L - s) * Real.cos A + Real.sin s * Real.cos B) -
      Real.cos (A - s / 2) * Real.sin L := k s s0 s1
  linarith

/-- THE RATE. On the way from `x` to `y` the distance from `w` decreases at first, at the rate `1 / 2`. -/
theorem IsCurved.rate {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (h : IsCurved D Y) {x y w : Y}
    (h1 : 4 * dist y w ≤ dist x w) (h2 : dist x w ≤ 1) (h3 : 0 < dist x w) :
    ∃ η > 0, ∀ s p, 0 ≤ s → s ≤ η → dist x p = s → Between x p y → dist p w ≤ dist x w - s / 2 := by
  have B0 : 0 ≤ dist y w := dist_nonneg
  have t1 : dist x w - dist y w ≤ dist x y := by
    have := dist_triangle x y w
    linarith
  have t2 : dist x y ≤ dist x w + dist y w := by
    have := dist_triangle x w y
    rw [dist_comm w y] at this
    exact this
  have L0 : 0 < dist x y := by linarith
  have π3 := Real.pi_gt_three
  rcases h with ⟨-, H⟩ | ⟨-, H⟩
  · obtain ⟨η, η0, k⟩ := rate_core_hyp B0 h3 h1 t1
    refine ⟨min η (dist x w), lt_min η0 h3, fun s p s0 s1 e b => ?_⟩
    have b' : dist x p + dist p y = dist x y := b
    have k1 := H.stewart x y p w b
    have k2 := k s s0 (s1.trans (min_le_left _ _))
    have e2 : dist p y = dist x y - s := by linarith
    rw [e, e2] at k1
    have k3 := le_of_mul_le_mul_right (k1.trans k2) (Real.sinh_pos_iff.2 L0)
    have k4 := s1.trans (min_le_right _ _)
    rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith)] at k3
  · obtain ⟨η, η0, k⟩ := rate_core_sph B0 h3 h2 h1 t1 t2
    refine ⟨min η (dist x w), lt_min η0 h3, fun s p s0 s1 e b => ?_⟩
    have b' : dist x p + dist p y = dist x y := b
    have k1 := H.stewart x y p (by linarith) b w
    have k2 := k s s0 (s1.trans (min_le_left _ _))
    have e2 : dist p y = dist x y - s := by linarith
    rw [e, e2, mul_comm (Real.sin (dist x y))] at k1
    have sL : 0 < Real.sin (dist x y) := Real.sin_pos_of_pos_of_lt_pi L0 (by linarith)
    have k3 := le_of_mul_le_mul_right (k2.trans k1) sL
    have k4 := s1.trans (min_le_right _ _)
    by_contra k5
    exact absurd k3 (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (H.le_pi p w) (not_le.1 k5)))

end SmoothCAT
