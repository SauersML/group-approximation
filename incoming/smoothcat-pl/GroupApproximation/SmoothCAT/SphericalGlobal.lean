import GroupApproximation.SmoothCAT.SphericalCone

/-!
# CAT(1): from local to global

`sphericalOfLocal` (part M4): a compact space `L` with distances at most `π`, in which points at
distance less than `π` are joined by a segment, and which is locally CAT(1), is CAT(1), unless it
contains an isometric circle of length less than `2π`. (Bridson and Haefliger, II.4.16 and II.5.4.)

The proof. Let `R ≤ π` be the largest number such that segments of length less than `R` are unique.

* `stewart_below`: the inequality of CAT(1) holds for all triangles in which the relevant distances
  are less than `R`. This comes from the inequality of CAT(0) for large triangles in the cone over
  `L` (`SmallTriangles.mid_sq_le`), and from `max_principle`. So for `R = π` we are done.
* `exists_two_midpoints`: if `R < π`, then there are points `x` and `y` at distance `R` with two
  different midpoints. (Otherwise two different midpoints exist at distances slightly larger than
  `R`, and they are close to each other. By convexity of distances in the cone they coincide.)
* `hasCircle_of_two_midpoints`: then the two segments from `x` to `y` form an isometric circle of
  length `2R`. The point is `antipode`: opposite points `u` and `v` of the circle have distance
  `R`. If they were closer, the midpoint of `u` and `v` would be too close to `x` and to `y`
  (`dist_le_of_opposite`).
-/

open Set Filter Real
open scoped Topology

namespace SmoothCAT

variable {L : Type*} [MetricSpace L] [CutOff L]

/-! ### Unit vectors and their midpoints -/

/-- The vector of length `1` in the direction `x`. -/
def OpenCone.unit (x : L) : OpenCone L := ⟨1, one_pos, x⟩

/-- The midpoint of the vectors `x` and `y` of length `1` with angle `2 α` has length `cos α`. -/
theorem cone_mid {x y p : L} {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ π) (c0 : 0 < cos α)
    (hx : dist x p = α) (hy : dist p y = α) (hxy : dist x y = 2 * α) :
    dist (OpenCone.unit x) ⟨cos α, c0, p⟩ = sin α ∧
      dist (⟨cos α, c0, p⟩ : OpenCone L) (OpenCone.unit y) = sin α ∧
      dist (OpenCone.unit x) (OpenCone.unit y) = 2 * sin α := by
  have s0 : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi α0 α1
  refine ⟨OpenCone.eq_of_sq dist_nonneg s0 ?_, OpenCone.eq_of_sq dist_nonneg s0 ?_,
    OpenCone.eq_of_sq dist_nonneg (by linarith) ?_⟩
  · rw [OpenCone.sq_dist]
    dsimp only [OpenCone.unit]
    rw [hx]
    linear_combination -sin_sq_add_cos_sq α
  · rw [OpenCone.sq_dist]
    dsimp only [OpenCone.unit]
    rw [hy]
    linear_combination -sin_sq_add_cos_sq α
  · rw [OpenCone.sq_dist]
    dsimp only [OpenCone.unit]
    rw [hxy, cos_two_mul]
    linear_combination -4 * sin_sq_add_cos_sq α

/-! ### The inequality for large triangles -/

section Below

variable {R : ℝ}

/-- The inequality of CAT(1) for the midpoint `p` of two points `x`, `y` close to it, and for a
point `z` far away. -/
theorem mid_cos_le (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R) (hR : R ≤ π)
    {x y p z : L} {α : ℝ} (α0 : 0 ≤ α) (α1 : α < π / 2) (hx : dist x p = α) (hy : dist p y = α)
    (hxy : dist x y = 2 * α) (hz : dist p z + α < R) :
    cos (dist x z) + cos (dist y z) ≤ 2 * cos α * cos (dist p z) := by
  have c0 : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], α1⟩
  obtain ⟨e1, e2, e3⟩ := cone_mid α0 (by linarith [pi_pos]) c0 hx hy hxy
  have dz : 0 ≤ dist p z := dist_nonneg
  have near : ∀ q, dist p q = α → ∀ m n : OpenCone L,
      Between (⟨cos α, c0, p⟩ : OpenCone L) m (OpenCone.unit z) →
        Between (⟨cos α, c0, p⟩ : OpenCone L) n (OpenCone.unit q) → dist m.dir n.dir < R := by
    intro q hq m n hm hn
    have b1 : dist p m.dir + dist m.dir z = dist p z :=
      OpenCone.between_dir (u := ⟨cos α, c0, p⟩) (v := OpenCone.unit z)
        (show dist p z < π by linarith) hm
    have b2 : dist p n.dir + dist n.dir q = dist p q :=
      OpenCone.between_dir (u := ⟨cos α, c0, p⟩) (v := OpenCone.unit q)
        (show dist p q < π by linarith) hn
    linarith [dist_triangle_left m.dir n.dir p, dist_nonneg (x := m.dir) (y := z),
      dist_nonneg (x := n.dir) (y := q)]
  have hx' : dist p x = α := by rwa [dist_comm]
  have k := h.mid_sq_le (x := OpenCone.unit x) (y := OpenCone.unit y) (p := ⟨cos α, c0, p⟩)
    (w := OpenCone.unit z) ⟨by rw [e1, e3]; ring, by rw [e2, e3]; ring⟩
    (show dist p z < R by linarith) (show dist p x < R by linarith) (show dist p y < R by linarith)
    (near x hx') (near y hy)
  rw [e3, OpenCone.sq_dist, OpenCone.sq_dist, OpenCone.sq_dist] at k
  dsimp only [OpenCone.unit] at k
  rw [dist_comm z p, dist_comm z x, dist_comm z y] at k
  linarith [sin_sq_add_cos_sq α]

/-- The inequality of CAT(1) for three neighbouring points of a segment `c`. -/
theorem exists_step (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R) (hR : R ≤ π)
    {c : ℝ → L} {l : ℝ} (lπ : l < π) {z : L}
    (ci : ∀ s ∈ Icc 0 l, ∀ t ∈ Icc 0 l, dist (c s) (c t) = |s - t|) {s : ℝ} (hs : s ∈ Ioo 0 l)
    (hz : dist (c s) z < R ∨ dist (c s) z = π) :
    ∃ α, 0 < α ∧ α < s ∧ α < l - s ∧
      cos (dist (c (s - α)) z) + cos (dist (c (s + α)) z) ≤ 2 * cos α * cos (dist (c s) z) := by
  have h1 : 0 < s := hs.1
  have h2 : 0 < l - s := sub_pos.2 hs.2
  have hs' : s ∈ Icc 0 l := ⟨h1.le, hs.2.le⟩
  have di : ∀ α, 0 < α → α < s → α < l - s → dist (c (s - α)) (c s) = α ∧
      dist (c s) (c (s + α)) = α ∧ dist (c (s - α)) (c (s + α)) = 2 * α := by
    intro α α0 α1 α2
    have m1 : s - α ∈ Icc 0 l := ⟨by linarith, by linarith⟩
    have m2 : s + α ∈ Icc 0 l := ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [ci _ m1 _ hs', show s - α - s = -α by ring, abs_neg, abs_of_pos α0]
    · rw [ci _ hs' _ m2, show s - (s + α) = -α by ring, abs_neg, abs_of_pos α0]
    · rw [ci _ m1 _ m2, show s - α - (s + α) = -(2 * α) by ring, abs_neg,
        abs_of_pos (mul_pos two_pos α0)]
  rcases hz with h3 | h3
  · obtain ⟨α, α0, h4⟩ := exists_between (lt_min (lt_min h1 h2) (sub_pos.2 h3))
    obtain ⟨h5, α3⟩ := lt_min_iff.1 h4
    obtain ⟨α1, α2⟩ := lt_min_iff.1 h5
    obtain ⟨d1, d2, d3⟩ := di α α0 α1 α2
    exact ⟨α, α0, α1, α2, mid_cos_le h hR α0.le (by linarith) d1 d2 d3 (by linarith)⟩
  · obtain ⟨α, α0, h4⟩ := exists_between (lt_min h1 h2)
    obtain ⟨α1, α2⟩ := lt_min_iff.1 h4
    obtain ⟨d1, d2, -⟩ := di α α0 α1 α2
    have far : ∀ q, dist (c s) q = α → cos (dist q z) ≤ -cos α := by
      intro q hq
      rw [← cos_pi_sub]
      refine cos_le_cos_of_nonneg_of_le_pi (by linarith) (CutOff.le_pi _ _) ?_
      linarith [dist_triangle (c s) q z]
    have f1 := far (c (s - α)) (by rw [dist_comm, d1])
    have f2 := far (c (s + α)) d2
    refine ⟨α, α0, α1, α2, ?_⟩
    rw [h3, cos_pi]
    linarith

/-- The inequality for three neighbouring points gives the inequality for the whole segment. -/
theorem stewart_of_step {Y : Type*} [MetricSpace Y] {c : ℝ → Y} {l : ℝ} (l0 : 0 < l) (lπ : l < π)
    {z : Y} (cc : ContinuousOn c (Icc 0 l))
    (key : ∀ s ∈ Ioo 0 l, ∃ α, 0 < α ∧ α < s ∧ α < l - s ∧
      cos (dist (c (s - α)) z) + cos (dist (c (s + α)) z) ≤ 2 * cos α * cos (dist (c s) z))
    {s : ℝ} (hs : s ∈ Icc 0 l) :
    sin (l - s) * cos (dist (c 0) z) + sin s * cos (dist (c l) z) ≤
      sin l * cos (dist (c s) z) := by
  have sl : 0 < sin l := sin_pos_of_pos_of_lt_pi l0 lπ
  have mp := max_principle (a := 0) (b := l) (w := fun s => cos (s - l / 2))
    (g := fun s => sin (l - s) * cos (dist (c 0) z) + sin s * cos (dist (c l) z) -
      sin l * cos (dist (c s) z))
    ((Continuous.continuousOn (by fun_prop)).sub
      (continuousOn_const.mul
        (continuous_cos.comp_continuousOn (continuousOn_dist cc continuousOn_const))))
    (Continuous.continuousOn (by fun_prop))
    (fun s hs => cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by simp) (by simp)
    (fun s hs => by
      obtain ⟨α, α0, α1, α2, k⟩ := key s hs
      have cα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have c2 : 0 < 2 * cos α := mul_pos two_pos cα
      refine ⟨s - α, ⟨by linarith, by linarith⟩, s + α, ⟨by linarith, by linarith⟩, by linarith,
        1 / (2 * cos α), 1 / (2 * cos α), one_div_pos.2 c2, (one_div_pos.2 c2).le, ?_, ?_⟩
      · have t1 : cos (s - α - l / 2) + cos (s + α - l / 2) = 2 * cos α * cos (s - l / 2) := by
          rw [show s - α - l / 2 = s - l / 2 - α by ring,
            show s + α - l / 2 = s - l / 2 + α by ring,
            cos_sub (s - l / 2) α, cos_add (s - l / 2) α]
          ring
        rw [← mul_add, t1, one_div, inv_mul_cancel_left₀ c2.ne']
      · have t1 : sin (l - (s - α)) + sin (l - (s + α)) = 2 * cos α * sin (l - s) := by
          rw [show l - (s - α) = l - s + α by ring, show l - (s + α) = l - s - α by ring,
            sin_add (l - s) α, sin_sub (l - s) α]
          ring
        have t2 : sin (s - α) + sin (s + α) = 2 * cos α * sin s := by
          rw [sin_add, sin_sub]
          ring
        have t3 := mul_le_mul_of_nonneg_left k sl.le
        rw [← mul_add, one_div, ← div_eq_inv_mul, le_div_iff₀ c2]
        linear_combination t3 - cos (dist (c 0) z) * t1 - cos (dist (c l) z) * t2) s hs
  linarith

/-- **The inequality of CAT(1) below `R`.** -/
theorem stewart_below (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R) (hR : R ≤ π)
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (hU : UniqueBelow L R) {x y p z : L} (hl : dist x y < R)
    (hz : ∀ q, Between x q y → dist q z < R ∨ dist q z = π) (hp : Between x p y) :
    sin (dist p y) * cos (dist x z) + sin (dist x p) * cos (dist y z) ≤
      sin (dist x y) * cos (dist p z) := by
  have hp' : dist x p + dist p y = dist x y := hp
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with l0 | l0
  · have a1 : dist x p = 0 := by
      linarith [dist_nonneg (x := x) (y := p), dist_nonneg (x := p) (y := y)]
    have a2 : dist p y = 0 := by linarith
    rw [a1, a2, ← l0, sin_zero]
    simp
  have lπ : dist x y < π := hl.trans_le hR
  obtain ⟨c, c0, c1, cd, ci⟩ := exists_segment (x := x) (y := y)
    (fun w hw => seg x w (hw.trans_lt lπ)) (hU x y hl)
  have bt : ∀ s ∈ Icc 0 (dist x y), Between x (c s) y := fun s hs => by
    unfold Between
    rw [(cd s hs).1, (cd s hs).2]
    ring
  have cc : ContinuousOn c (Icc 0 (dist x y)) := continuousOn_of_dist (A := 1) fun s hs t ht => by
    rw [ci s hs t ht, mul_one]
  have hs : dist x p ∈ Icc 0 (dist x y) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
  have e : c (dist x p) = p := hU x y hl _ _ (bt _ hs) hp (cd _ hs).1
  have k := stewart_of_step (z := z) l0 lπ cc
    (fun s hs => exists_step h hR lπ ci hs (hz _ (bt s ⟨hs.1.le, hs.2.le⟩))) hs
  rw [c0, c1, e] at k
  rwa [show dist p y = dist x y - dist x p by linarith]

end Below

/-- If all segments of length less than `π` are unique, then the space is CAT(1). -/
theorem isSpherical_of_unique [CompactSpace L]
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (loc : IsLocallySpherical L) (hU : UniqueBelow L π) : IsSpherical L where
  le_pi := CutOff.le_pi
  seg := seg
  stewart _ _ _ hl hp z := stewart_below (smallTriangles_cone seg loc pi_pos le_rfl hU) le_rfl seg
    hU hl (fun q _ => (CutOff.le_pi q z).lt_or_eq) hp

/-! ### Short segments are unique -/

omit [CutOff L] in
theorem exists_uniqueBelow [CompactSpace L] (loc : IsLocallySpherical L) :
    ∃ ε > 0, ε ≤ π ∧ UniqueBelow L ε := by
  choose r r0 hS using loc
  obtain ⟨ε, ε0, hε⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set L))
    (c := fun y => Metric.ball y (r y)) isCompact_univ (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (r0 x)⟩)
  refine ⟨min ε π, lt_min ε0 pi_pos, min_le_right _ _, fun x y hxy p q hp hq e => ?_⟩
  obtain ⟨z, hz⟩ := hε x trivial
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hxy
  have hp' : dist x p + dist p y = dist x y := hp
  have hq' : dist x q + dist q y = dist x y := hq
  have mx := hz (Metric.mem_ball_self ε0)
  have my := hz (Metric.mem_ball'.2 h1)
  have mp := hz (Metric.mem_ball'.2 (by linarith [dist_nonneg (x := p) (y := y)] : dist x p < ε))
  have mq := hz (Metric.mem_ball'.2 (by linarith [dist_nonneg (x := q) (y := y)] : dist x q < ε))
  have k := (hS z).eq_of_between (x := ⟨x, mx⟩) (y := ⟨y, my⟩) (p := ⟨p, mp⟩) (p' := ⟨q, mq⟩)
    h2 hp hq e
  exact congrArg Subtype.val k

/-! ### Two different midpoints -/

section Midpoints

variable {R : ℝ}

omit [CutOff L] in
/-- If the midpoint of `x` and `y` is unique, then so are the points in the first half. -/
theorem eq_of_mid_unique (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (hU : UniqueBelow L R) {x y p q : L}
    (h2 : dist x y < 2 * R) (hπ : dist x y < π)
    (H : ∀ m m', Divides (1 / 2) x m y → Divides (1 / 2) x m' y → m = m') (hp : Between x p y)
    (hq : Between x q y) (e : dist x p = dist x q) (hs : dist x p ≤ dist x y / 2) : p = q := by
  have ext : ∀ p, Between x p y → dist x p ≤ dist x y / 2 →
      ∃ m, Divides (1 / 2) x m y ∧ dist x p + dist p m = dist x m := by
    intro p hp hs
    have hp' : dist x p + dist p y = dist x y := hp
    have p0 : 0 ≤ dist x p := dist_nonneg
    have p1 : 0 ≤ dist x y := dist_nonneg
    obtain ⟨m, m1, m2⟩ := seg p y (by linarith) (dist x y / 2 - dist x p)
      ⟨by linarith, by linarith⟩
    have t1 := dist_triangle x p m
    have t2 := dist_triangle x m y
    have e1 : dist x m = dist x y / 2 := by linarith
    exact ⟨m, ⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨m, m1, m2⟩ := ext p hp hs
  obtain ⟨m', m1', m2'⟩ := ext q hq (by rw [← e]; exact hs)
  rw [← H m m' m1 m1'] at m2'
  exact hU x m (by linarith [m1.1]) p q m2 m2' e

omit [CutOff L] in
/-- If the points of a segment are not unique, then the midpoint is not unique. -/
theorem exists_mid_ne (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (hU : UniqueBelow L R) {x y p q : L}
    (h2 : dist x y < 2 * R) (hπ : dist x y < π) (hp : Between x p y) (hq : Between x q y)
    (e : dist x p = dist x q) (hne : p ≠ q) :
    ∃ m m', Divides (1 / 2) x m y ∧ Divides (1 / 2) x m' y ∧ m ≠ m' := by
  by_contra hcon
  push Not at hcon
  have hp' : dist x p + dist p y = dist x y := hp
  have hq' : dist x q + dist q y = dist x y := hq
  rcases le_total (dist x p) (dist x y / 2) with hs | hs
  · exact hne (eq_of_mid_unique seg hU h2 hπ hcon hp hq e hs)
  · refine hne (eq_of_mid_unique (x := y) (y := x) seg hU (by rwa [dist_comm]) (by rwa [dist_comm])
      (fun m m' k k' => hcon m m' k.half_symm k'.half_symm) ?_ ?_ ?_ ?_)
    · unfold Between
      rw [dist_comm y p, dist_comm p x, dist_comm y x]
      linarith
    · unfold Between
      rw [dist_comm y q, dist_comm q x, dist_comm y x]
      linarith
    · rw [dist_comm y p, dist_comm y q]
      linarith
    · rw [dist_comm y p, dist_comm y x]
      linarith

/-- The segments in the cone from a unit vector to two vectors `M`, `M'` with the same angle `α`. -/
theorem fan (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R) {w : L}
    {M M' : OpenCone L} {α : ℝ} (απ : α < π) (close : 2 * α + dist M.dir M'.dir < 2 * R)
    (w1 : dist w M.dir = α) (w2 : dist w M'.dir = α) :
    ∃ a a' : ℝ → OpenCone L, (∀ t ∈ Icc (0 : ℝ) 1, Divides t (OpenCone.unit w) (a t) M) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Divides t (OpenCone.unit w) (a' t) M') ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (a' t) ≤ t * dist M M' := by
  have αR : α < R := by linarith [dist_nonneg (x := M.dir) (y := M'.dir)]
  obtain ⟨a, a0, a1, ad, ai⟩ := h.exists_curve (u := OpenCone.unit w) (v := M)
    (show dist w M.dir < R by rwa [w1])
  obtain ⟨a', a0', a1', ad', ai'⟩ := h.exists_curve (u := OpenCone.unit w) (v := M')
    (show dist w M'.dir < R by rwa [w2])
  have pair : ∀ s ∈ Icc (0 : ℝ) 1, dist (a s).dir (a' s).dir < R := by
    intro s hs
    have b1 : dist w (a s).dir + dist (a s).dir M.dir = dist w M.dir :=
      OpenCone.between_dir (u := OpenCone.unit w) (v := M) (show dist w M.dir < π by rwa [w1])
        (ad s hs).between
    have b2 : dist w (a' s).dir + dist (a' s).dir M'.dir = dist w M'.dir :=
      OpenCone.between_dir (u := OpenCone.unit w) (v := M') (show dist w M'.dir < π by rwa [w2])
        (ad' s hs).between
    have t1 := dist_triangle_left (a s).dir (a' s).dir w
    have t2 := dist_triangle4 (a s).dir M.dir M'.dir (a' s).dir
    rw [dist_comm M'.dir (a' s).dir] at t2
    linarith
  refine ⟨a, a', ad, ad', fun t ht => ?_⟩
  have k := h.convex ai ai' pair ht
  rwa [a0, a0', a1, a1', dist_self, mul_zero, zero_add] at k

/-- Let `M` be the midpoint of `p` and `q`, and `M'` the midpoint of `p'` and `q'`. If `p` and `p'`,
and also `q` and `q'`, are closer to each other than `M` and `M'` by a factor less than `1`, then
`M = M'`. All points are near a point `O`. -/
theorem MidOn.eq_of_close {Y : Type*} [MetricSpace Y] {O : Y} {ρ : ℝ}
    (mid : MidOn (Metric.ball O ρ))
    (seg : ∀ u ∈ Metric.ball O ρ, ∀ v ∈ Metric.ball O ρ, ∃ n, Divides (1 / 2) u n v)
    {M M' p q p' q' : Y} {δ κ : ℝ} (κ0 : 0 < κ) (hδ : δ ≤ ρ / 8) (h1 : dist O M < ρ / 8)
    (h2 : dist O M' < ρ / 8) (hp : dist p M = δ) (hq : dist q M = δ) (hpq : 2 * δ ≤ dist p q)
    (hp' : dist p' M' = δ) (hq' : dist q' M' = δ) (hpq' : 2 * δ ≤ dist p' q')
    (f1 : dist p p' ≤ (1 - κ) * dist M M') (f2 : dist q q' ≤ (1 - κ) * dist M M') : M = M' := by
  have ρ0 : 0 < ρ := by linarith [dist_nonneg (x := O) (y := M)]
  have near : ∀ N P : Y, dist O N < ρ / 8 → dist P N = δ → dist O P < ρ / 4 := by
    intro N P hN hP
    linarith [dist_triangle_right O P N]
  have ball : ∀ P : Y, dist O P < ρ / 4 → P ∈ Metric.ball O ρ := fun P hP =>
    Metric.mem_ball'.2 (by linarith)
  have opp : ∀ a b N : Y, dist a N = δ → dist b N = δ → 2 * δ ≤ dist a b →
      Divides (1 / 2) a N b := by
    intro a b N ha hb hab
    have e : dist a b = 2 * δ := by linarith [dist_triangle_right a b N]
    exact ⟨by rw [ha, e]; ring, by rw [dist_comm, hb, e]; ring⟩
  have n1 := near _ _ h1 hp
  have n2 := near _ _ h2 hp'
  have n3 := near _ _ h1 hq
  have n4 := near _ _ h2 hq'
  obtain ⟨n, hn⟩ := seg p (ball _ n1) q' (ball _ n4)
  have n5 : dist O n < ρ := by
    linarith [dist_triangle O p n, dist_triangle_left p q' O, hn.1]
  have k := mid.quad (ball _ n1) (ball _ n3) (ball _ n2) (ball _ n4) (ball _ (by linarith))
    (ball _ (by linarith)) (Metric.mem_ball'.2 n5) (opp _ _ _ hp hq hpq) (opp _ _ _ hp' hq' hpq') hn
  have k1 : κ * dist M M' ≤ 0 := by linarith
  have k2 : dist M M' ≤ 0 := by
    by_contra hneg
    linarith [mul_pos κ0 (not_le.1 hneg)]
  exact dist_eq_zero.1 (le_antisymm k2 dist_nonneg)

/-- Two midpoints of `x` and `y` that are close to each other coincide. -/
theorem mid_eq_of_close (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R)
    {x y m m' : L} {α : ℝ} (hα : dist x y = 2 * α) (α1 : α < π / 2) (c0 : 0 < cos α)
    (hm : Divides (1 / 2) x m y) (hm' : Divides (1 / 2) x m' y)
    (close : dist x y + dist m m' < 2 * R) {O : OpenCone L} {ρ : ℝ} (ρ0 : 0 < ρ)
    (pair : ∀ u ∈ Metric.ball O ρ, ∀ v ∈ Metric.ball O ρ, dist u.dir v.dir < R)
    (mid : MidOn (Metric.ball O ρ)) (h1 : dist O ⟨cos α, c0, m⟩ < ρ / 8)
    (h2 : dist O ⟨cos α, c0, m'⟩ < ρ / 8) : m = m' := by
  have α0 : 0 ≤ α := by linarith [dist_nonneg (x := x) (y := y)]
  have απ : α < π := by linarith
  have half : ∀ {a b : L}, dist a b = 1 / 2 * dist x y → dist a b = α := fun e => by
    rw [e, hα]
    ring
  have half' : ∀ {a b : L}, dist a b = (1 - 1 / 2) * dist x y → dist a b = α := fun e => by
    rw [e, hα]
    ring
  obtain ⟨e1, e2, e3⟩ := cone_mid α0 απ.le c0 (half hm.1) (half' hm.2) hα
  obtain ⟨e4, e5, -⟩ := cone_mid α0 απ.le c0 (half hm'.1) (half' hm'.2) hα
  obtain ⟨M, hM⟩ : ∃ M : OpenCone L, M = ⟨cos α, c0, m⟩ := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : OpenCone L, M' = ⟨cos α, c0, m'⟩ := ⟨_, rfl⟩
  have dM : M.dir = m := by rw [hM]
  have dM' : M'.dir = m' := by rw [hM']
  rw [← hM] at e1 e2 h1
  rw [← hM'] at e4 e5 h2
  rw [dist_comm] at e2 e5
  have close' : 2 * α + dist M.dir M'.dir < 2 * R := by rwa [dM, dM', ← hα]
  obtain ⟨a, a', ad, ad', af⟩ := fan h (w := x) απ close' (by rw [dM]; exact half hm.1)
    (by rw [dM']; exact half hm'.1)
  obtain ⟨b, b', bd, bd', bf⟩ := fan h (w := y) απ close'
    (by rw [dM, dist_comm]; exact half' hm.2) (by rw [dM', dist_comm]; exact half' hm'.2)
  obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ρ / 8 :=
    ⟨min 1 (ρ / 8), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have ht : 1 - κ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- points near the two midpoints, on the segments from `x` and from `y`
  have near : ∀ N p q : OpenCone L, dist (OpenCone.unit x) N = sin α →
      dist (OpenCone.unit y) N = sin α → Divides (1 - κ) (OpenCone.unit x) p N →
      Divides (1 - κ) (OpenCone.unit y) q N →
      dist p N = κ * sin α ∧ dist q N = κ * sin α ∧ 2 * (κ * sin α) ≤ dist p q := by
    intro N p q n1 n2 hp hq
    have t := dist_triangle4 (OpenCone.unit x) p q (OpenCone.unit y)
    rw [e3, hp.1, n1, dist_comm q (OpenCone.unit y), hq.1, n2] at t
    exact ⟨by rw [hp.2, n1]; ring, by rw [hq.2, n2]; ring, by linarith⟩
  obtain ⟨g1, g2, g3⟩ := near M _ _ e1 e2 (ad _ ht) (bd _ ht)
  obtain ⟨g4, g5, g6⟩ := near M' _ _ e4 e5 (ad' _ ht) (bd' _ ht)
  have e : M = M' := mid.eq_of_close
    (fun u hu v hv => h.seg u v (pair u hu v hv) (1 / 2) ⟨by norm_num, by norm_num⟩) κ0
    ((mul_le_of_le_one_right κ0.le (sin_le_one α)).trans κ2) h1 h2 g1 g2 g3 g4 g5 g6 (af _ ht)
    (bf _ ht)
  rw [← dM, ← dM', e]

omit [CutOff L] in
/-- If `R` is the largest number such that segments of length less than `R` are unique, then there
are pairs of points with two different midpoints, at distances slightly larger than `R`. -/
theorem exists_pair (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (R0 : 0 < R) (hR : R < π)
    (hU : UniqueBelow L R) (hnot : ∀ R', R < R' → R' ≤ π → ¬ UniqueBelow L R') {δ : ℝ}
    (δ0 : 0 < δ) :
    ∃ x y m m' : L, R ≤ dist x y ∧ dist x y < R + δ ∧ dist x y < π ∧
      Divides (1 / 2) x m y ∧ Divides (1 / 2) x m' y ∧ m ≠ m' := by
  obtain ⟨κ, κ0, h1⟩ := exists_between (lt_min (lt_min (sub_pos.2 hR) R0) δ0)
  obtain ⟨h2, κ3⟩ := lt_min_iff.1 h1
  obtain ⟨κ1, κ2⟩ := lt_min_iff.1 h2
  have k := hnot (R + κ) (by linarith) (by linarith)
  unfold UniqueBelow at k
  push Not at k
  obtain ⟨x, y, hxy, p, q, hp, hq, e, hne⟩ := k
  have ge : R ≤ dist x y := by
    by_contra hlt
    exact hne (hU x y (not_le.1 hlt) p q hp hq e)
  have lπ : dist x y < π := by linarith
  obtain ⟨m, m', hm, hm', hne'⟩ := exists_mid_ne seg hU (by linarith) lπ hp hq e hne
  exact ⟨x, y, m, m', ge, by linarith, lπ, hm, hm', hne'⟩

/-- If `R < π` is the largest number such that segments of length less than `R` are unique, then
there are two points at distance `R` with two different midpoints. -/
theorem exists_two_midpoints [CompactSpace L]
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (loc : IsLocallySpherical L) (R0 : 0 < R) (hR : R < π) (hU : UniqueBelow L R)
    (hnot : ∀ R', R < R' → R' ≤ π → ¬ UniqueBelow L R') :
    ∃ x y m m' : L, dist x y = R ∧ Divides (1 / 2) x m y ∧ Divides (1 / 2) x m' y ∧ m ≠ m' := by
  by_contra hcon
  push Not at hcon
  have ex : ∀ n : ℕ, ∃ x y m m' : L, R ≤ dist x y ∧ dist x y < R + 1 / ((n : ℝ) + 1) ∧
      dist x y < π ∧ Divides (1 / 2) x m y ∧ Divides (1 / 2) x m' y ∧ m ≠ m' := fun n =>
    exists_pair seg R0 hR hU hnot Nat.one_div_pos_of_nat
  choose x y m m' ge lt lπ hm hm' hne using ex
  obtain ⟨X, lX⟩ := exists_lim x
  obtain ⟨Y, lY⟩ := exists_lim y
  obtain ⟨μ, lμ⟩ := exists_lim m
  obtain ⟨μ', lμ'⟩ := exists_lim m'
  have lR : Tendsto (fun n => dist (x n) (y n)) (hyperfilter ℕ) (𝓝 R) := by
    have k := (tendsto_const_nhds : Tendsto (fun _ : ℕ => R) (hyperfilter ℕ) (𝓝 R)).add lim_one_div
    rw [add_zero] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k ge fun n => (lt n).le
  have hXY : dist X Y = R := tendsto_nhds_unique (lX.dist lY) lR
  have div : ∀ (p : ℕ → L) (P : L), Tendsto p (hyperfilter ℕ) (𝓝 P) →
      (∀ n, Divides (1 / 2) (x n) (p n) (y n)) → Divides (1 / 2) X P Y := by
    intro p P lp hp
    constructor
    · rw [hXY]
      exact tendsto_nhds_unique (lX.dist lp)
        (Tendsto.congr (fun n => (hp n).1.symm) (lR.const_mul _))
    · rw [hXY]
      exact tendsto_nhds_unique (lp.dist lY)
        (Tendsto.congr (fun n => (hp n).2.symm) (lR.const_mul _))
  have eμ : μ = μ' := hcon X Y μ μ' hXY (div m μ lμ hm) (div m' μ' lμ' hm')
  rw [← eμ] at lμ'
  -- the midpoints in the cone
  have α1 : ∀ n, dist (x n) (y n) / 2 < π / 2 := fun n => by linarith [lπ n]
  have c0 : ∀ n, 0 < cos (dist (x n) (y n) / 2) := fun n =>
    cos_pos_of_mem_Ioo ⟨by linarith [ge n], α1 n⟩
  have cR : 0 < cos (R / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := smallTriangles_cone seg loc R0 hR.le hU
  obtain ⟨ρ, ρ0, pair, mid⟩ := h.small ⟨cos (R / 2), cR, μ⟩
  have lc := (continuous_cos.tendsto (R / 2)).comp (lR.div_const 2)
  have l1 : Tendsto (fun n => (⟨cos (dist (x n) (y n) / 2), c0 n, m n⟩ : OpenCone L))
      (hyperfilter ℕ) (𝓝 ⟨cos (R / 2), cR, μ⟩) := OpenCone.tendsto_iff.2 ⟨lc, lμ⟩
  have l2 : Tendsto (fun n => (⟨cos (dist (x n) (y n) / 2), c0 n, m' n⟩ : OpenCone L))
      (hyperfilter ℕ) (𝓝 ⟨cos (R / 2), cR, μ⟩) := OpenCone.tendsto_iff.2 ⟨lc, lμ'⟩
  have l3 : Tendsto (fun n => dist (x n) (y n) + dist (m n) (m' n)) (hyperfilter ℕ) (𝓝 R) := by
    have k := lR.add (lμ.dist lμ')
    rwa [dist_self, add_zero] at k
  have ρ8 : 0 < ρ / 8 := by linarith
  have ev1 := l1.eventually_mem (Metric.ball_mem_nhds _ ρ8)
  have ev2 := l2.eventually_mem (Metric.ball_mem_nhds _ ρ8)
  have ev3 := l3.eventually_lt_const (by linarith : R < 2 * R)
  obtain ⟨n, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
  exact hne n (mid_eq_of_close h (by ring) (α1 n) (c0 n) (hm n) (hm' n) h3 ρ0 pair mid
    (Metric.mem_ball'.1 h1) (Metric.mem_ball'.1 h2))

end Midpoints

/-! ### The circle -/

section Circle

variable {R : ℝ}

omit [CutOff L] in
/-- The segment through a given midpoint. -/
theorem exists_through (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (R0 : 0 < R) (hR : R < π)
    (hU : UniqueBelow L R) {x y m : L} (hxy : dist x y = R) (hm : Divides (1 / 2) x m y) :
    ∃ γ : ℝ → L, γ 0 = x ∧ γ (R / 2) = m ∧ γ R = y ∧
      ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ s) (γ t) = |s - t| := by
  have d1 : dist x m = R / 2 := by
    rw [hm.1, hxy]
    ring
  have d2 : dist m y = R / 2 := by
    rw [hm.2, hxy]
    ring
  obtain ⟨c, c0, c1, cd, ci⟩ := exists_segment (x := x) (y := m)
    (fun w hw => seg x w (by linarith)) (hU x m (by linarith))
  obtain ⟨b, b0, b1, bd, bi⟩ := exists_segment (x := m) (y := y)
    (fun w hw => seg m w (by linarith)) (hU m y (by linarith))
  rw [d1] at c1 cd ci
  rw [d2] at b1 bd bi
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → L, ∀ s, γ s = if s ≤ R / 2 then c s else b (s - R / 2) :=
    ⟨_, fun _ => rfl⟩
  have main : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, s ≤ t → dist (γ s) (γ t) = t - s := by
    intro s hs t ht hst
    rw [hγ s, hγ t]
    by_cases h2 : t ≤ R / 2
    · rw [if_pos h2, if_pos (hst.trans h2), ci s ⟨hs.1, hst.trans h2⟩ t ⟨ht.1, h2⟩, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hst)]
    have h2' := not_le.1 h2
    have mt : t - R / 2 ∈ Icc 0 (R / 2) := ⟨by linarith, by linarith [ht.2]⟩
    by_cases h1 : s ≤ R / 2
    · rw [if_pos h1, if_neg h2]
      have ms : s ∈ Icc 0 (R / 2) := ⟨hs.1, h1⟩
      have t1 := dist_triangle (c s) m (b (t - R / 2))
      have t2 := dist_triangle4 x (c s) (b (t - R / 2)) y
      rw [(cd s ms).2, (bd _ mt).1] at t1
      rw [hxy, (cd s ms).1, (bd _ mt).2] at t2
      linarith
    · have h1' := not_le.1 h1
      rw [if_neg h1, if_neg h2, bi _ ⟨by linarith, by linarith [hs.2]⟩ _ mt, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
  refine ⟨γ, ?_, ?_, ?_, fun s hs t ht => ?_⟩
  · rw [hγ, if_pos (by linarith), c0]
  · rw [hγ, if_pos le_rfl, c1]
  · rw [hγ, if_neg (not_le.2 (by linarith)), show R - R / 2 = R / 2 by ring, b1]
  · rcases le_total s t with hst | hst
    · rw [main s hs t ht hst, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    · rw [dist_comm, main t ht s hs hst, abs_of_nonneg (sub_nonneg.2 hst)]

/-- The trigonometry in the proof of `dist_le_of_opposite`. -/
theorem half_le {D s w : ℝ} (hR : R < π) (D0 : 0 < D) (DR : D < R) (hs : s ∈ Icc 0 (R / 2))
    (hw : R / 2 ≤ w) (hw' : w ≤ π)
    (k : sin (D / 2) * (cos s + cos (R - s)) ≤ sin D * cos w) : D / 2 ≤ R / 2 - s := by
  have sD : 0 < sin (D / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have cD : 0 < cos (D / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cR : 0 < cos (R / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : sin D = 2 * sin (D / 2) * cos (D / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring
  have e2 : cos s + cos (R - s) = 2 * cos (R / 2) * cos (R / 2 - s) := by
    have e3 : cos s = cos (R / 2 - (R / 2 - s)) := by
      congr 1
      ring
    have e4 : cos (R - s) = cos (R / 2 + (R / 2 - s)) := by
      congr 1
      ring
    rw [e3, e4, cos_sub (R / 2) (R / 2 - s), cos_add (R / 2) (R / 2 - s)]
    ring
  have k1 : cos (R / 2) * cos (R / 2 - s) ≤ cos (D / 2) * cos w := by
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos sD)
    rw [e1, e2] at k
    linarith
  have k2 : cos w ≤ cos (R / 2) := cos_le_cos_of_nonneg_of_le_pi (by linarith) hw' hw
  have k3 : cos (R / 2 - s) ≤ cos (D / 2) := by
    refine le_of_mul_le_mul_left ?_ cR
    linarith [mul_le_mul_of_nonneg_left k2 cD.le]
  by_contra hlt
  exact absurd (cos_lt_cos_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith) (not_le.1 hlt))
    (not_lt.2 k3)

/-- Let `x` and `y` have distance `R`, and let `u` and `v` lie opposite to each other on two
segments from `x` to `y`. If `u` and `v` are closer to each other than `R`, then they are at most as
far from each other as on ONE segment. The reason: their midpoint is not close to both `x` and
`y`. -/
theorem dist_le_of_opposite (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R)
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (hR : R < π) (hU : UniqueBelow L R)
    {u v x y : L} {s : ℝ} (hs : s ∈ Icc 0 (R / 2)) (ux : dist u x = s) (vx : dist v x = R - s)
    (uy : dist u y = R - s) (vy : dist v y = s) (xy : dist x y = R) (huv : dist u v < R) :
    dist u v ≤ R - 2 * s := by
  obtain ⟨D, hD⟩ : ∃ D, D = dist u v := ⟨_, rfl⟩
  rw [← hD] at huv ⊢
  have D0 : 0 ≤ D := by
    rw [hD]
    exact dist_nonneg
  rcases eq_or_lt_of_le D0 with D1 | D1
  · linarith [hs.2]
  obtain ⟨n, n1, n2⟩ := seg u v (by rw [← hD]; exact huv.trans hR) (D / 2)
    (by rw [← hD]; exact ⟨by linarith, by linarith⟩)
  rw [← hD] at n2
  have n2' : dist n v = D / 2 := by linarith
  have far : ∀ w, R / 2 ≤ dist n w → cos (dist u w) + cos (dist v w) = cos s + cos (R - s) →
      dist u w + dist v w = R → D ≤ R - 2 * s := by
    intro w hw e hw'
    have k := stewart_below h hR.le seg hU (x := u) (y := v) (p := n) (z := w) (by rwa [← hD])
      (fun q hq => Or.inl (by
        have hq' : dist u q + dist q v = dist u v := hq
        linarith [dist_triangle_left q w u, dist_triangle q v w])) (by
        unfold Between
        rw [n1, n2', ← hD]
        ring)
    rw [n1, n2', ← hD, ← mul_add, e] at k
    linarith [half_le hR D1 huv hs hw (CutOff.le_pi _ _) k]
  rcases le_total (R / 2) (dist n x) with hw | hw
  · exact far x hw (by rw [ux, vx]) (by rw [ux, vx]; ring)
  · refine far y ?_ (by rw [uy, vy]; ring) (by rw [uy, vy]; ring)
    linarith [dist_triangle_left x y n]

/-- Opposite points of the circle have distance `R`: the first half. -/
theorem antipode_aux (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R)
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (R0 : 0 < R) (hR : R < π)
    (hU : UniqueBelow L R) {γ γ' : ℝ → L} (h0 : γ 0 = γ' 0) (h1 : γ R = γ' R)
    (hi : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ s) (γ t) = |s - t|)
    (hi' : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ' s) (γ' t) = |s - t|)
    (hne : γ (R / 2) ≠ γ' (R / 2)) {s : ℝ} (hs : s ∈ Icc 0 (R / 2)) :
    dist (γ s) (γ' (R - s)) = R := by
  have I0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, R0.le⟩
  have IR : R ∈ Icc 0 R := ⟨R0.le, le_rfl⟩
  have Is : s ∈ Icc 0 R := ⟨hs.1, by linarith [hs.2]⟩
  have Is' : R - s ∈ Icc 0 R := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have Ih : R / 2 ∈ Icc 0 R := ⟨by linarith, by linarith⟩
  have xu : dist (γ s) (γ 0) = s := by
    rw [hi _ Is _ I0, sub_zero, abs_of_nonneg hs.1]
  have xv : dist (γ' (R - s)) (γ 0) = R - s := by
    rw [h0, hi' _ Is' _ I0, sub_zero, abs_of_nonneg Is'.1]
  have yu : dist (γ s) (γ R) = R - s := by
    rw [hi _ Is _ IR, abs_sub_comm, abs_of_nonneg Is'.1]
  have yv : dist (γ' (R - s)) (γ R) = s := by
    rw [h1, hi' _ Is' _ IR, show R - s - R = -s by ring, abs_neg, abs_of_nonneg hs.1]
  have xy : dist (γ 0) (γ R) = R := by
    rw [hi _ I0 _ IR, zero_sub, abs_neg, abs_of_pos R0]
  by_contra hneR
  have lt : dist (γ s) (γ' (R - s)) < R := by
    refine lt_of_le_of_ne ?_ hneR
    linarith [dist_triangle_right (γ s) (γ' (R - s)) (γ 0)]
  have s0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun e => hneR ?_
    rw [← e, sub_zero, ← h1, xy]
  have D2 : dist (γ s) (γ' (R - s)) = R - 2 * s := by
    refine le_antisymm (dist_le_of_opposite h seg hR hU hs xu xv yu yv xy lt) ?_
    linarith [dist_triangle_left (γ' (R - s)) (γ 0) (γ s)]
  -- so the first segment runs through `γ s` and `γ' s`, and these coincide
  have e : γ s = γ' s := by
    refine hU (γ 0) (γ' (R - s)) (by rw [dist_comm, xv]; linarith) _ _ ?_ ?_ ?_
    · unfold Between
      rw [dist_comm (γ 0) (γ s), xu, D2, dist_comm (γ 0) (γ' (R - s)), xv]
      ring
    · unfold Between
      rw [dist_comm (γ 0) (γ' (R - s)), xv, h0, hi' _ I0 _ Is, hi' _ Is _ Is', zero_sub, abs_neg,
        abs_of_nonneg hs.1, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      ring
    · rw [dist_comm (γ 0) (γ s), xu, h0, hi' _ I0 _ Is, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have hR2 : |R / 2 - R| = R / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    ring
  have hs2 : |s - R / 2| = R / 2 - s := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  refine hne (hU (γ s) (γ R) (by rw [yu]; linarith) _ _ ?_ ?_ ?_)
  · unfold Between
    rw [yu, hi _ Is _ Ih, hi _ Ih _ IR, hR2, hs2]
    ring
  · unfold Between
    rw [yu, e, h1, hi' _ Is _ Ih, hi' _ Ih _ IR, hR2, hs2]
    ring
  · rw [hi _ Is _ Ih, e, hi' _ Is _ Ih]

/-- Opposite points of the circle have distance `R`. -/
theorem antipode (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R)
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) (R0 : 0 < R) (hR : R < π)
    (hU : UniqueBelow L R) {γ γ' : ℝ → L} (h0 : γ 0 = γ' 0) (h1 : γ R = γ' R)
    (hi : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ s) (γ t) = |s - t|)
    (hi' : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ' s) (γ' t) = |s - t|)
    (hne : γ (R / 2) ≠ γ' (R / 2)) {s : ℝ} (hs : s ∈ Icc 0 R) :
    dist (γ s) (γ' (R - s)) = R := by
  rcases le_total s (R / 2) with h2 | h2
  · exact antipode_aux h seg R0 hR hU h0 h1 hi hi' hne ⟨hs.1, h2⟩
  · have k := antipode_aux h seg R0 hR hU h0.symm h1.symm hi' hi hne.symm (s := R - s)
      ⟨by linarith [hs.2], by linarith⟩
    rwa [sub_sub_cancel, dist_comm] at k

section Loop

/-! Two segments of length `R` between the same points in any metric space, as a closed curve. -/

variable {Y : Type*} [MetricSpace Y] {γ γ' : ℝ → Y}

/-- Distances between points of the two segments, if opposite points have distance `R`. -/
theorem arc_dist (h0 : γ 0 = γ' 0) (h1 : γ R = γ' R)
    (hi : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ s) (γ t) = |s - t|)
    (hi' : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ' s) (γ' t) = |s - t|)
    (anti : ∀ s ∈ Icc 0 R, dist (γ s) (γ' (R - s)) = R) {a b : ℝ} (ha : a ∈ Icc 0 R)
    (hb : b ∈ Icc 0 R) : (a + b ≤ R → dist (γ b) (γ' a) = a + b) ∧
      (R ≤ a + b → dist (γ b) (γ' a) = 2 * R - a - b) := by
  have I0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, ha.1.trans ha.2⟩
  have IR : R ∈ Icc 0 R := ⟨ha.1.trans ha.2, le_rfl⟩
  have hb' : R - b ∈ Icc 0 R := ⟨sub_nonneg.2 hb.2, sub_le_self R hb.1⟩
  have t0 := dist_triangle (γ b) (γ' a) (γ' (R - b))
  rw [anti b hb, hi' _ ha _ hb'] at t0
  constructor
  · intro hab
    have t1 := dist_triangle (γ b) (γ 0) (γ' a)
    rw [hi _ hb _ I0, h0, hi' _ I0 _ ha, sub_zero, zero_sub, abs_neg, abs_of_nonneg hb.1,
      abs_of_nonneg ha.1] at t1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at t0
    linarith
  · intro hab
    have t1 := dist_triangle (γ b) (γ R) (γ' a)
    rw [hi _ hb _ IR, h1, hi' _ IR _ ha, abs_sub_comm b R, abs_of_nonneg hb'.1,
      abs_of_nonneg (sub_nonneg.2 ha.2)] at t1
    rw [abs_of_nonneg (by linarith)] at t0
    linarith

omit [MetricSpace Y] in
/-- The closed curve. -/
theorem exists_loop (R0 : 0 < R) (h0 : γ 0 = γ' 0) (h1 : γ R = γ' R) :
    ∃ c : ℝ → Y, Function.Periodic c (2 * R) ∧ (∀ t ∈ Icc 0 R, c t = γ t) ∧
      ∀ t ∈ Icc R (2 * R), c t = γ' (2 * R - t) := by
  have p : 0 < 2 * R := mul_pos two_pos R0
  obtain ⟨c, hc⟩ : ∃ c : ℝ → Y, ∀ t, c t = if toIcoMod p 0 t ≤ R then γ (toIcoMod p 0 t) else
      γ' (2 * R - toIcoMod p 0 t) := ⟨_, fun _ => rfl⟩
  have per : Function.Periodic c (2 * R) := fun t => by
    rw [hc, hc, toIcoMod_add_right]
  have val : ∀ t ∈ Icc 0 R, c t = γ t := fun t ht => by
    have e : toIcoMod p 0 t = t := (toIcoMod_eq_self p).2 ⟨ht.1, by linarith [ht.2]⟩
    rw [hc, e, if_pos ht.2]
  refine ⟨c, per, val, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with e | e
  · rw [← e, val R ⟨R0.le, le_rfl⟩, h1, show 2 * R - R = R by ring]
  rcases eq_or_lt_of_le ht.2 with e' | e'
  · have k := per 0
    rw [zero_add, val 0 ⟨le_rfl, R0.le⟩, h0] at k
    rw [e', k, sub_self]
  · have k : toIcoMod p 0 t = t := (toIcoMod_eq_self p).2 ⟨by linarith, by linarith⟩
    rw [hc, k, if_neg (not_le.2 e)]

/-- Distances on the closed curve, for a first point in `[0, 2 R)`. -/
theorem loop_dist {c : ℝ → Y} (hi : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ s) (γ t) = |s - t|)
    (hi' : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ' s) (γ' t) = |s - t|)
    (arc : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, (a + b ≤ R → dist (γ b) (γ' a) = a + b) ∧
      (R ≤ a + b → dist (γ b) (γ' a) = 2 * R - a - b))
    (per : Function.Periodic c (2 * R)) (val : ∀ t ∈ Icc 0 R, c t = γ t)
    (val' : ∀ t ∈ Icc R (2 * R), c t = γ' (2 * R - t)) {s t : ℝ} (hs : s ∈ Ico 0 (2 * R))
    (hst : s ≤ t) (hts : t ≤ s + R) : dist (c s) (c t) = t - s := by
  obtain ⟨s0, s2⟩ := hs
  rcases le_total s R with h3 | h3
  · rw [val s ⟨s0, h3⟩]
    rcases le_total t R with h4 | h4
    · rw [val t ⟨s0.trans hst, h4⟩, hi _ ⟨s0, h3⟩ _ ⟨s0.trans hst, h4⟩, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hst)]
    · rw [val' t ⟨h4, by linarith⟩,
        (arc (2 * R - t) ⟨by linarith, by linarith⟩ s ⟨s0, h3⟩).2 (by linarith)]
      ring
  · rw [val' s ⟨h3, s2.le⟩]
    have m1 : 2 * R - s ∈ Icc 0 R := ⟨by linarith, by linarith⟩
    rcases le_total t (2 * R) with h4 | h4
    · have m2 : 2 * R - t ∈ Icc 0 R := ⟨by linarith, by linarith⟩
      rw [val' t ⟨h3.trans hst, h4⟩, hi' _ m1 _ m2, abs_of_nonneg (by linarith)]
      ring
    · have k := per (t - 2 * R)
      rw [sub_add_cancel] at k
      have m2 : t - 2 * R ∈ Icc 0 R := ⟨by linarith, by linarith⟩
      rw [k, val _ m2, dist_comm, (arc _ m1 _ m2).1 (by linarith)]
      ring

/-- The closed curve is an isometric circle, if opposite points have distance `R`. -/
theorem hasCircle_of_antipode (R0 : 0 < R) (h0 : γ 0 = γ' 0) (h1 : γ R = γ' R)
    (hi : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ s) (γ t) = |s - t|)
    (hi' : ∀ s ∈ Icc 0 R, ∀ t ∈ Icc 0 R, dist (γ' s) (γ' t) = |s - t|)
    (anti : ∀ s ∈ Icc 0 R, dist (γ s) (γ' (R - s)) = R) : HasCircle Y (2 * R) := by
  obtain ⟨c, per, val, val'⟩ := exists_loop R0 h0 h1
  have p : 0 < 2 * R := mul_pos two_pos R0
  have full : ∀ s t, s ≤ t → t - s ≤ R → dist (c s) (c t) = t - s := by
    intro s t hst hts
    obtain ⟨K, K1, K2⟩ : ∃ K, toIcoMod p 0 s = s - K ∧ ∀ u, c (u - K) = c u :=
      ⟨toIcoDiv p 0 s • (2 * R), (self_sub_toIcoDiv_zsmul p 0 s).symm,
        fun u => per.sub_zsmul_eq _⟩
    have k := loop_dist hi hi' (fun a ha b hb => arc_dist h0 h1 hi hi' anti ha hb) per val val'
      (s := s - K) (t := t - K) (by rw [← K1]; exact toIcoMod_mem_Ico' p s) (by linarith)
      (by linarith)
    rw [K2, K2] at k
    rw [k]
    ring
  refine ⟨c, per, fun s t hst => ?_⟩
  rw [show 2 * R / 2 = R by ring] at hst
  rcases le_total s t with h3 | h3
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)] at hst ⊢
    exact full s t h3 hst
  · rw [abs_of_nonneg (sub_nonneg.2 h3)] at hst ⊢
    rw [dist_comm]
    exact full t s h3 hst

end Loop

/-- Two different segments between two points at distance `R` form an isometric circle, if shorter
segments are unique. -/
theorem hasCircle_of_two_midpoints [CompactSpace L]
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (loc : IsLocallySpherical L) (R0 : 0 < R) (hR : R < π) (hU : UniqueBelow L R) {x y m m' : L}
    (hxy : dist x y = R) (hm : Divides (1 / 2) x m y) (hm' : Divides (1 / 2) x m' y)
    (hne : m ≠ m') : HasCircle L (2 * R) := by
  have h := smallTriangles_cone seg loc R0 hR.le hU
  obtain ⟨γ, a0, a1, a2, hi⟩ := exists_through seg R0 hR hU hxy hm
  obtain ⟨γ', b0, b1, b2, hi'⟩ := exists_through seg R0 hR hU hxy hm'
  have h0 : γ 0 = γ' 0 := a0.trans b0.symm
  have h1 : γ R = γ' R := a2.trans b2.symm
  exact hasCircle_of_antipode R0 h0 h1 hi hi' fun s hs =>
    antipode h seg R0 hR hU h0 h1 hi hi' (by rwa [a1, b1]) hs

end Circle

/-! ### The theorem -/

/-- **PART M4. From local to global**: a compact locally CAT(1) space without isometric circles of
length less than `2π` is CAT(1). -/
theorem sphericalOfLocal : SphericalOfLocal := by
  intro X _ _ hπ seg loc circ
  haveI : CutOff X := ⟨hπ⟩
  refine isSpherical_of_unique seg loc ?_
  obtain ⟨ε, ε0, ε1, hε⟩ := exists_uniqueBelow loc
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {R | R ≤ π ∧ UniqueBelow X R} := ⟨_, rfl⟩
  have mem : ε ∈ S := by
    rw [hS]
    exact ⟨ε1, hε⟩
  have bdd : BddAbove S := ⟨π, fun R hR => by
    rw [hS] at hR
    exact hR.1⟩
  obtain ⟨R, hR⟩ : ∃ R, R = sSup S := ⟨_, rfl⟩
  have R0 : 0 < R := by
    rw [hR]
    exact lt_of_lt_of_le ε0 (le_csSup bdd mem)
  have R1 : R ≤ π := by
    rw [hR]
    refine csSup_le ⟨ε, mem⟩ fun r hr => ?_
    rw [hS] at hr
    exact hr.1
  have hU : UniqueBelow X R := by
    intro x y hxy p q hp hq e
    rw [hR] at hxy
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup ⟨ε, mem⟩ hxy
    rw [hS] at hr
    exact hr.2 x y hlt p q hp hq e
  rcases eq_or_lt_of_le R1 with e | hlt
  · rwa [e] at hU
  obtain ⟨x, y, m, m', hxy, hm, hm', hne⟩ := exists_two_midpoints seg loc R0 hlt hU
    fun R' h1 h2 h3 => by
      have : R' ∈ S := by
        rw [hS]
        exact ⟨h2, h3⟩
      have := le_csSup bdd this
      rw [← hR] at this
      linarith
  exact absurd (hasCircle_of_two_midpoints seg loc R0 hlt hU hxy hm hm' hne)
    (circ (2 * R) (by linarith) (by linarith))

end SmoothCAT
