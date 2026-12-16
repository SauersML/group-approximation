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
  `R`. If they were closer, the midpoint of `u` and `v` would be too close to `x` and to `y`.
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
  nlinarith [sin_sq_add_cos_sq α]

/-- **The inequality of CAT(1) below `R`.** -/
theorem stewart_below (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R) (hR : R ≤ π)
    (seg : ∀ x y : L, dist x y < π → ∀ s ∈ Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (hU : UniqueBelow L R) {x y p z : L} (hl : dist x y < R)
    (hz : ∀ q, Between x q y → dist q z < R ∨ dist q z = π) (hp : Between x p y) :
    sin (dist p y) * cos (dist x z) + sin (dist x p) * cos (dist y z) ≤
      sin (dist x y) * cos (dist p z) := by
  have hp' : dist x p + dist p y = dist x y := hp
  obtain ⟨c, c0, c1, cd, ci⟩ := exists_segment (x := x) (y := y)
    (fun w hw => seg x w (hw.trans_lt (hl.trans_le hR))) (hU x y hl)
  obtain ⟨l, hl'⟩ : ∃ l, l = dist x y := ⟨_, rfl⟩
  rw [← hl'] at hl hp' c1 cd ci ⊢
  rcases eq_or_lt_of_le (by rw [hl']; exact dist_nonneg : 0 ≤ l) with l0 | l0
  · have a1 : dist x p = 0 := by
      linarith [dist_nonneg (x := x) (y := p), dist_nonneg (x := p) (y := y)]
    have a2 : dist p y = 0 := by linarith
    rw [a1, a2, ← l0, sin_zero]
    simp
  have lπ : l < π := hl.trans_le hR
  have sl : 0 < sin l := sin_pos_of_pos_of_lt_pi l0 lπ
  have bt : ∀ s ∈ Icc 0 l, Between x (c s) y := fun s hs => by
    unfold Between
    rw [(cd s hs).1, (cd s hs).2, ← hl']
    ring
  -- the inequality near each point of the segment
  have key : ∀ s ∈ Ioo 0 l, ∃ α, 0 < α ∧ α < s ∧ α < l - s ∧
      cos (dist (c (s - α)) z) + cos (dist (c (s + α)) z) ≤ 2 * cos α * cos (dist (c s) z) := by
    intro s hs
    have h1 := hs.1
    have h2 : 0 < l - s := sub_pos.2 hs.2
    have hs' : s ∈ Icc 0 l := ⟨h1.le, hs.2.le⟩
    rcases hz _ (bt s hs') with h3 | h3
    · obtain ⟨α, α0, α1, α2, α3⟩ : ∃ α, 0 < α ∧ α < s ∧ α < l - s ∧ α < R - dist (c s) z := by
        have h4 : 0 < R - dist (c s) z := sub_pos.2 h3
        refine ⟨min (min (s / 2) ((l - s) / 2)) ((R - dist (c s) z) / 2),
          lt_min (lt_min (by linarith) (by linarith)) (by linarith), ?_, ?_, ?_⟩
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
        · exact (min_le_right _ _).trans_lt (by linarith)
      have m1 : s - α ∈ Icc 0 l := ⟨by linarith, by linarith⟩
      have m2 : s + α ∈ Icc 0 l := ⟨by linarith, by linarith⟩
      refine ⟨α, α0, α1, α2, mid_cos_le h hR α0.le (by linarith) ?_ ?_ ?_ (by linarith)⟩
      · rw [ci _ m1 _ hs', show s - α - s = -α by ring, abs_neg, abs_of_pos α0]
      · rw [ci _ hs' _ m2, show s - (s + α) = -α by ring, abs_neg, abs_of_pos α0]
      · rw [ci _ m1 _ m2, show s - α - (s + α) = -(2 * α) by ring, abs_neg,
          abs_of_pos (by linarith)]
    · obtain ⟨α, α0, α1, α2⟩ : ∃ α, 0 < α ∧ α < s ∧ α < l - s := by
        refine ⟨min (s / 2) ((l - s) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
        · exact (min_le_left _ _).trans_lt (by linarith)
        · exact (min_le_right _ _).trans_lt (by linarith)
      have m1 : s - α ∈ Icc 0 l := ⟨by linarith, by linarith⟩
      have m2 : s + α ∈ Icc 0 l := ⟨by linarith, by linarith⟩
      have far : ∀ q, dist (c s) q = α → cos (dist q z) ≤ -cos α := by
        intro q hq
        rw [← cos_pi_sub]
        refine cos_le_cos_of_nonneg_of_le_pi (by linarith) (CutOff.le_pi _ _) ?_
        linarith [dist_triangle (c s) q z]
      have f1 := far (c (s - α)) (by
        rw [ci _ hs' _ m1, show s - (s - α) = α by ring, abs_of_pos α0])
      have f2 := far (c (s + α)) (by
        rw [ci _ hs' _ m2, show s - (s + α) = -α by ring, abs_neg, abs_of_pos α0])
      refine ⟨α, α0, α1, α2, ?_⟩
      rw [h3, cos_pi]
      linarith
  have cc : ContinuousOn c (Icc 0 l) := continuousOn_of_dist (A := 1) fun s hs t ht => by
    rw [ci s hs t ht, mul_one]
  have mp : ∀ s ∈ Icc 0 l, sin (l - s) * cos (dist x z) + sin s * cos (dist y z) -
      sin l * cos (dist (c s) z) ≤ 0 := max_principle (w := fun s => cos (s - l / 2))
    (g := fun s => sin (l - s) * cos (dist x z) + sin s * cos (dist y z) -
      sin l * cos (dist (c s) z))
    ((Continuous.continuousOn (by fun_prop)).sub
      (continuousOn_const.mul
        (continuous_cos.comp_continuousOn (continuousOn_dist cc continuousOn_const))))
    (Continuous.continuousOn (by fun_prop))
    (fun s hs => cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (by rw [c0, sub_zero, sin_zero]; linarith)
    (by rw [c1, sub_self, sin_zero]; linarith)
    (fun s hs => by
      obtain ⟨α, α0, α1, α2, k⟩ := key s hs
      have cα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
      refine ⟨s - α, ⟨by linarith, by linarith⟩, s + α, ⟨by linarith, by linarith⟩, by linarith,
        1 / (2 * cos α), 1 / (2 * cos α), by positivity, by positivity, ?_, ?_⟩
      · have t1 : cos (s - α - l / 2) + cos (s + α - l / 2) = 2 * cos α * cos (s - l / 2) := by
          rw [show s - α - l / 2 = s - l / 2 - α by ring,
            show s + α - l / 2 = s - l / 2 + α by ring,
            cos_sub (s - l / 2) α, cos_add (s - l / 2) α]
          ring
        rw [← mul_add, t1, one_div, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero cα.ne')]
      · have t1 : sin (l - (s - α)) + sin (l - (s + α)) = 2 * cos α * sin (l - s) := by
          rw [show l - (s - α) = l - s + α by ring, show l - (s + α) = l - s - α by ring,
            sin_add (l - s) α, sin_sub (l - s) α]
          ring
        have t2 : sin (s - α) + sin (s + α) = 2 * cos α * sin s := by
          rw [sin_add, sin_sub]
          ring
        have t3 := mul_le_mul_of_nonneg_left k sl.le
        rw [← mul_add, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        calc (sin (l - s) * cos (dist x z) + sin s * cos (dist y z) - sin l * cos (dist (c s) z)) *
              (2 * cos α)
            = (2 * cos α * sin (l - s)) * cos (dist x z) + (2 * cos α * sin s) * cos (dist y z) -
                sin l * (2 * cos α * cos (dist (c s) z)) := by ring
          _ ≤ (2 * cos α * sin (l - s)) * cos (dist x z) + (2 * cos α * sin s) * cos (dist y z) -
                sin l * (cos (dist (c (s - α)) z) + cos (dist (c (s + α)) z)) := by linarith
          _ = _ := by
            rw [← t1, ← t2]
            ring)
  have hs : dist x p ∈ Icc 0 l := ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
  have e : c (dist x p) = p :=
    hU x y (by rwa [← hl']) _ _ (bt _ hs) hp (cd _ hs).1
  have k := mp _ hs
  rw [e] at k
  rw [show dist p y = l - dist x p by linarith]
  linarith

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

/-- Two midpoints of `x` and `y` that are close to each other coincide. -/
theorem mid_eq_of_close (h : SmallTriangles fun u v : OpenCone L => dist u.dir v.dir < R)
    {x y m m' : L} {α : ℝ} (hα : dist x y = 2 * α) (α1 : α < π / 2) (c0 : 0 < cos α)
    (hm : Divides (1 / 2) x m y) (hm' : Divides (1 / 2) x m' y)
    (close : dist x y + dist m m' < 2 * R) {O : OpenCone L} {ρ : ℝ} (ρ0 : 0 < ρ)
    (pair : ∀ u ∈ Metric.ball O ρ, ∀ v ∈ Metric.ball O ρ, dist u.dir v.dir < R)
    (mid : MidOn (Metric.ball O ρ)) (h1 : dist O ⟨cos α, c0, m⟩ < ρ / 8)
    (h2 : dist O ⟨cos α, c0, m'⟩ < ρ / 8) : m = m' := by
  have α0 : 0 ≤ α := by linarith [dist_nonneg (x := x) (y := y)]
  have απ : α ≤ π := by linarith [pi_pos]
  have d0 : 0 ≤ dist m m' := dist_nonneg
  have αR : α < R := by linarith
  have x1 : dist x m = α := by linarith [hm.1]
  have x2 : dist m y = α := by linarith [hm.2]
  have x3 : dist x m' = α := by linarith [hm'.1]
  have x4 : dist m' y = α := by linarith [hm'.2]
  obtain ⟨e1, e2, e3⟩ := cone_mid α0 απ c0 x1 x2 hα
  obtain ⟨e4, e5, -⟩ := cone_mid α0 απ c0 x3 x4 hα
  obtain ⟨M, hM⟩ : ∃ M : OpenCone L, M = ⟨cos α, c0, m⟩ := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : OpenCone L, M' = ⟨cos α, c0, m'⟩ := ⟨_, rfl⟩
  have dM : M.dir = m := by rw [hM]
  have dM' : M'.dir = m' := by rw [hM']
  rw [← hM] at e1 e2 h1
  rw [← hM'] at e4 e5 h2
  rw [dist_comm] at e2 e5
  have s1 : sin α ≤ 1 := sin_le_one α
  -- distances between the segments from a common point to the two midpoints
  have fan : ∀ w : L, dist w m = α → dist w m' = α → ∀ a a' : ℝ → OpenCone L,
      a 0 = OpenCone.unit w → a' 0 = OpenCone.unit w → a 1 = M → a' 1 = M' →
      (∀ t ∈ Icc (0 : ℝ) 1, Divides t (OpenCone.unit w) (a t) M) →
      (∀ t ∈ Icc (0 : ℝ) 1, Divides t (OpenCone.unit w) (a' t) M') →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (a s) (a t) = |s - t| * dist (OpenCone.unit w) M) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (a' s) (a' t) = |s - t| * dist (OpenCone.unit w) M') →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (a' t) ≤ t * dist M M' := by
    intro w w1 w2 a a' a0 a0' a1 a1' ad ad' ai ai' t ht
    have k := h.convex ai ai' (fun s hs => by
      have b1 : dist w (a s).dir + dist (a s).dir M.dir = dist w M.dir :=
        OpenCone.between_dir (u := OpenCone.unit w) (v := M)
          (show dist w M.dir < π by rw [dM]; linarith [pi_pos]) (ad s hs).between
      have b2 : dist w (a' s).dir + dist (a' s).dir M'.dir = dist w M'.dir :=
        OpenCone.between_dir (u := OpenCone.unit w) (v := M')
          (show dist w M'.dir < π by rw [dM']; linarith [pi_pos])
          (ad' s hs).between
      rw [dM, w1] at b1
      rw [dM', w2] at b2
      show dist (a s).dir (a' s).dir < R
      have t1 := dist_triangle_left (a s).dir (a' s).dir w
      have t2 := dist_triangle4 (a s).dir m m' (a' s).dir
      rw [dist_comm m' (a' s).dir] at t2
      linarith) ht
    rw [a0, a0', a1, a1', dist_self, mul_zero, zero_add] at k
    exact k
  have y1 : dist y m = α := by rwa [dist_comm]
  have y2 : dist y m' = α := by rwa [dist_comm]
  obtain ⟨a, a0, a1, ad, ai⟩ := h.exists_curve (u := OpenCone.unit x) (v := M)
    (show dist x M.dir < R by rwa [dM, x1])
  obtain ⟨a', a0', a1', ad', ai'⟩ := h.exists_curve (u := OpenCone.unit x) (v := M')
    (show dist x M'.dir < R by rwa [dM', x3])
  obtain ⟨b, b0, b1, bd, bi⟩ := h.exists_curve (u := OpenCone.unit y) (v := M)
    (show dist y M.dir < R by rwa [dM, y1])
  obtain ⟨b', b0', b1', bd', bi'⟩ := h.exists_curve (u := OpenCone.unit y) (v := M')
    (show dist y M'.dir < R by rwa [dM', y2])
  obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ ρ / 8 :=
    ⟨min 1 (ρ / 8), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have ht : 1 - κ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have f1 := fan x x1 x3 a a' a0 a0' a1 a1' ad ad' ai ai' _ ht
  have f2 := fan y y1 y2 b b' b0 b0' b1 b1' bd bd' bi bi' _ ht
  have κs : κ * sin α ≤ κ := mul_le_of_le_one_right κ0.le s1
  -- four points near the midpoints
  have g1 : dist (a (1 - κ)) M = κ * sin α := by
    rw [(ad _ ht).2, e1]
    ring
  have g2 : dist (a' (1 - κ)) M' = κ * sin α := by
    rw [(ad' _ ht).2, e4]
    ring
  have g3 : dist (b (1 - κ)) M = κ * sin α := by
    rw [(bd _ ht).2, e2]
    ring
  have g4 : dist (b' (1 - κ)) M' = κ * sin α := by
    rw [(bd' _ ht).2, e5]
    ring
  have near : ∀ N P : OpenCone L, dist O N < ρ / 8 → dist P N = κ * sin α → dist O P < ρ / 4 := by
    intro N P hN hP
    have t := dist_triangle_right O P N
    linarith
  have n1 := near _ _ h1 g1
  have n2 := near _ _ h2 g2
  have n3 := near _ _ h1 g3
  have n4 := near _ _ h2 g4
  have ball : ∀ P : OpenCone L, dist O P < ρ / 4 → P ∈ Metric.ball O ρ := fun P hP =>
    Metric.mem_ball'.2 (by linarith)
  have opp : ∀ (p q N : OpenCone L), dist p N = κ * sin α → dist q N = κ * sin α →
      2 * (κ * sin α) ≤ dist p q → Divides (1 / 2) p N q := by
    intro p q N hp hq hpq
    have t := dist_triangle_right p q N
    have e : dist p q = 2 * (κ * sin α) := by linarith
    refine ⟨by rw [hp, e]; ring, by rw [dist_comm, hq, e]; ring⟩
  have o1 : 2 * (κ * sin α) ≤ dist (a (1 - κ)) (b (1 - κ)) := by
    have t := dist_triangle4 (OpenCone.unit x) (a (1 - κ)) (b (1 - κ)) (OpenCone.unit y)
    rw [e3, (ad _ ht).1, e1, dist_comm _ (OpenCone.unit y), (bd _ ht).1, e2] at t
    linarith
  have o2 : 2 * (κ * sin α) ≤ dist (a' (1 - κ)) (b' (1 - κ)) := by
    have t := dist_triangle4 (OpenCone.unit x) (a' (1 - κ)) (b' (1 - κ)) (OpenCone.unit y)
    rw [e3, (ad' _ ht).1, e4, dist_comm _ (OpenCone.unit y), (bd' _ ht).1, e5] at t
    linarith
  obtain ⟨n, hn⟩ := h.seg _ _ (pair _ (ball _ n1) _ (ball _ n4)) (1 / 2) ⟨by norm_num, by norm_num⟩
  have n5 : dist O n < ρ := by
    have t1 := dist_triangle O (a (1 - κ)) n
    have t2 := dist_triangle_left (a (1 - κ)) (b' (1 - κ)) O
    have t3 := hn.1
    linarith
  have k := mid.quad (ball _ n1) (ball _ n3) (ball _ n2) (ball _ n4) (ball _ (by linarith))
    (ball _ (by linarith)) (Metric.mem_ball'.2 n5) (opp _ _ _ g1 g3 o1) (opp _ _ _ g2 g4 o2) hn
  have k0 : κ * dist M M' ≤ 0 := by linarith
  have k1 : dist M M' ≤ 0 := by
    by_contra hneg
    linarith [mul_pos κ0 (not_le.1 hneg)]
  have k2 : M = M' := dist_eq_zero.1 (le_antisymm k1 dist_nonneg)
  rw [← dM, ← dM', k2]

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
  obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ, 0 < κ ∧ κ ≤ π - R ∧ κ ≤ R :=
    ⟨min (π - R) R, lt_min (sub_pos.2 hR) R0, min_le_left _ _, min_le_right _ _⟩
  have small : ∀ n : ℕ, 0 < κ * (1 / ((n : ℝ) + 1)) ∧ κ * (1 / ((n : ℝ) + 1)) ≤ κ := fun n => by
    have p : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine ⟨mul_pos κ0 p, mul_le_of_le_one_right κ0.le ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- pairs of points with two different midpoints, at distances that tend to `R`
  have ex : ∀ n : ℕ, ∃ x y m m' : L, R ≤ dist x y ∧ dist x y < R + κ * (1 / ((n : ℝ) + 1)) ∧
      Divides (1 / 2) x m y ∧ Divides (1 / 2) x m' y ∧ m ≠ m' := by
    intro n
    have k := hnot (R + κ * (1 / ((n : ℝ) + 1))) (by linarith [(small n).1])
      (by linarith [(small n).2])
    unfold UniqueBelow at k
    push Not at k
    obtain ⟨x, y, hxy, p, q, hp, hq, e, hne⟩ := k
    have ge : R ≤ dist x y := by
      by_contra hlt
      exact hne (hU x y (not_le.1 hlt) p q hp hq e)
    obtain ⟨m, m', h1, h2, h3⟩ := exists_mid_ne seg hU (by linarith [(small n).2])
      (by linarith [(small n).2]) hp hq e hne
    exact ⟨x, y, m, m', ge, hxy, h1, h2, h3⟩
  choose x y m m' ge lt hm hm' hne using ex
  obtain ⟨X, lX⟩ := exists_lim x
  obtain ⟨Y, lY⟩ := exists_lim y
  obtain ⟨μ, lμ⟩ := exists_lim m
  obtain ⟨μ', lμ'⟩ := exists_lim m'
  have lR : Tendsto (fun n => dist (x n) (y n)) (hyperfilter ℕ) (𝓝 R) := by
    have k : Tendsto (fun n : ℕ => R + κ * (1 / ((n : ℝ) + 1))) (hyperfilter ℕ) (𝓝 R) := by
      have := (tendsto_const_nhds (x := R)).add (lim_one_div.const_mul κ)
      rwa [mul_zero, add_zero] at this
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
  have lα : Tendsto (fun n => dist (x n) (y n) / 2) (hyperfilter ℕ) (𝓝 (R / 2)) := lR.div_const 2
  have α1 : ∀ n, dist (x n) (y n) / 2 < π / 2 := fun n => by linarith [lt n, (small n).2]
  have c0 : ∀ n, 0 < cos (dist (x n) (y n) / 2) := fun n =>
    cos_pos_of_mem_Ioo ⟨by linarith [ge n, pi_pos], α1 n⟩
  have cR : 0 < cos (R / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have h := smallTriangles_cone seg loc R0 hR.le hU
  obtain ⟨ρ, ρ0, pair, mid⟩ := h.small ⟨cos (R / 2), cR, μ⟩
  have lc := (continuous_cos.tendsto (R / 2)).comp lα
  have l1 : Tendsto (fun n => (⟨cos (dist (x n) (y n) / 2), c0 n, m n⟩ : OpenCone L))
      (hyperfilter ℕ) (𝓝 ⟨cos (R / 2), cR, μ⟩) := OpenCone.tendsto_iff.2 ⟨lc, lμ⟩
  have l2 : Tendsto (fun n => (⟨cos (dist (x n) (y n) / 2), c0 n, m' n⟩ : OpenCone L))
      (hyperfilter ℕ) (𝓝 ⟨cos (R / 2), cR, μ⟩) := OpenCone.tendsto_iff.2 ⟨lc, lμ'⟩
  have l3 : Tendsto (fun n => dist (x n) (y n) + dist (m n) (m' n)) (hyperfilter ℕ) (𝓝 R) := by
    have k := lR.add (lμ.dist lμ')
    rwa [dist_self, add_zero] at k
  have ev1 := l1.eventually_mem (Metric.ball_mem_nhds _ (by positivity : 0 < ρ / 8))
  have ev2 := l2.eventually_mem (Metric.ball_mem_nhds _ (by positivity : 0 < ρ / 8))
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
  obtain ⟨D, hD⟩ : ∃ D, D = dist (γ s) (γ' (R - s)) := ⟨_, rfl⟩
  rw [← hD]
  by_contra hneD
  have D0 : 0 ≤ D := by
    rw [hD]
    exact dist_nonneg
  have DR : D < R := by
    refine lt_of_le_of_ne ?_ hneD
    rw [hD]
    linarith [dist_triangle_right (γ s) (γ' (R - s)) (γ 0)]
  have s0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun e => hneD ?_
    rw [hD, ← e, sub_zero, ← h1, xy]
  -- the midpoint of the two opposite points
  obtain ⟨n, n1, n2⟩ := seg (γ s) (γ' (R - s)) (by linarith) (D / 2)
    (by rw [← hD]; exact ⟨by linarith, by linarith⟩)
  rw [← hD] at n2
  have n2' : dist n (γ' (R - s)) = D / 2 := by linarith
  have st : ∀ w, dist (γ s) w + dist (γ' (R - s)) w = R →
      sin (D / 2) * (cos (dist (γ s) w) + cos (dist (γ' (R - s)) w)) ≤
        sin D * cos (dist n w) := by
    intro w hw
    have k := stewart_below h hR.le seg hU (x := γ s) (y := γ' (R - s)) (p := n) (z := w)
      (by rwa [← hD]) (fun q hq => Or.inl (by
        have hq' : dist (γ s) q + dist q (γ' (R - s)) = dist (γ s) (γ' (R - s)) := hq
        rw [← hD] at hq'
        have t1 := dist_triangle_left q w (γ s)
        have t2 := dist_triangle q (γ' (R - s)) w
        linarith)) (by
        unfold Between
        rw [n1, n2', ← hD]
        ring)
    rw [n1, n2', ← hD] at k
    linarith
  have lower : R - 2 * s ≤ D := by
    have t := dist_triangle_left (γ' (R - s)) (γ 0) (γ s)
    rw [xv, ← hD, xu] at t
    linarith
  have upper : D / 2 ≤ R / 2 - s := by
    rcases eq_or_lt_of_le D0 with D1 | D1
    · rw [← D1]
      linarith [hs.2]
    have sD : 0 < sin (D / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have cD : 0 < cos (D / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have cR : 0 < cos (R / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have far : ∀ w, R / 2 ≤ dist n w →
        cos (dist (γ s) w) + cos (dist (γ' (R - s)) w) = cos s + cos (R - s) →
          dist (γ s) w + dist (γ' (R - s)) w = R → D / 2 ≤ R / 2 - s := by
      intro w hw e hw'
      have k := st w hw'
      have e' : sin D = 2 * sin (D / 2) * cos (D / 2) := by
        rw [← sin_two_mul]
        congr 1
        ring
      rw [e, e'] at k
      have k1 : cos s + cos (R - s) ≤ 2 * cos (D / 2) * cos (dist n w) :=
        le_of_mul_le_mul_left (by linarith) sD
      have k2 : cos (dist n w) ≤ cos (R / 2) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (CutOff.le_pi _ _) hw
      have k3 : cos s + cos (R - s) = 2 * cos (R / 2) * cos (R / 2 - s) := by
        have e1 : cos s = cos (R / 2 - (R / 2 - s)) := by
          congr 1
          ring
        have e2 : cos (R - s) = cos (R / 2 + (R / 2 - s)) := by
          congr 1
          ring
        rw [e1, e2, cos_sub (R / 2), cos_add (R / 2)]
        ring
      have k4 : cos (R / 2 - s) ≤ cos (D / 2) := by
        have k5 := mul_le_mul_of_nonneg_left k2 cD.le
        refine le_of_mul_le_mul_left (a := cos (R / 2)) ?_ cR
        linarith
      by_contra hlt
      exact absurd (cos_lt_cos_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [pi_pos])
        (not_le.1 hlt)) (not_lt.2 k4)
    rcases le_total (R / 2) (dist n (γ 0)) with hw | hw
    · exact far (γ 0) hw (by rw [xu, xv]) (by rw [xu, xv]; ring)
    · refine far (γ R) ?_ (by rw [yu, yv]; ring) (by rw [yu, yv]; ring)
      linarith [dist_triangle_left (γ 0) (γ R) n]
  have D2 : D = R - 2 * s := by linarith
  -- so the first segment runs through `γ s` and `γ' s`, and these coincide
  have e : γ s = γ' s := by
    refine hU (γ 0) (γ' (R - s)) (by rw [dist_comm, xv]; linarith) _ _ ?_ ?_ ?_
    · unfold Between
      rw [dist_comm (γ 0) (γ s), xu, ← hD, dist_comm (γ 0) (γ' (R - s)), xv, D2]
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
  have I0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, R0.le⟩
  have IR : R ∈ Icc 0 R := ⟨R0.le, le_rfl⟩
  have h0 : γ 0 = γ' 0 := a0.trans b0.symm
  have h1 : γ R = γ' R := a2.trans b2.symm
  have anti : ∀ s ∈ Icc 0 R, dist (γ s) (γ' (R - s)) = R := fun s hs =>
    antipode h seg R0 hR hU h0 h1 hi hi' (by rwa [a1, b1]) hs
  -- distances between points of the two segments
  have arc : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, (a + b ≤ R → dist (γ b) (γ' a) = a + b) ∧
      (R ≤ a + b → dist (γ b) (γ' a) = 2 * R - a - b) := by
    intro a ha b hb
    have hb' : R - b ∈ Icc 0 R := ⟨by linarith [hb.2], by linarith [hb.1]⟩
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
  have p : 0 < 2 * R := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ → L, ∀ t, c t = if toIcoMod p 0 t ≤ R then γ (toIcoMod p 0 t) else
      γ' (2 * R - toIcoMod p 0 t) := ⟨_, fun _ => rfl⟩
  have per : Function.Periodic c (2 * R) := fun t => by
    rw [hc, hc, toIcoMod_add_right]
  have val1 : ∀ t ∈ Icc 0 R, c t = γ t := fun t ht => by
    have e : toIcoMod p 0 t = t := (toIcoMod_eq_self p).2 ⟨ht.1, by linarith [ht.2]⟩
    rw [hc, e, if_pos ht.2]
  have val2 : ∀ t, R ≤ t → t ≤ 2 * R → c t = γ' (2 * R - t) := fun t ht ht' => by
    rcases eq_or_lt_of_le ht with e | e
    · rw [← e, val1 R IR, h1, show 2 * R - R = R by ring]
    rcases eq_or_lt_of_le ht' with e' | e'
    · have k := per 0
      rw [zero_add] at k
      rw [e', k, val1 0 I0, h0, sub_self]
    · have k : toIcoMod p 0 t = t := (toIcoMod_eq_self p).2 ⟨by linarith, by linarith⟩
      rw [hc, k, if_neg (not_le.2 e)]
  have val3 : ∀ t, 2 * R ≤ t → t ≤ 3 * R → c t = γ (t - 2 * R) := fun t ht ht' => by
    have k := per (t - 2 * R)
    rw [sub_add_cancel] at k
    rw [k, val1 _ ⟨by linarith, by linarith⟩]
  have core : ∀ s ∈ Ico 0 (2 * R), ∀ t, s ≤ t → t ≤ s + R → dist (c s) (c t) = t - s := by
    intro s hs t hst hts
    rcases le_total s R with h3 | h3
    · rw [val1 s ⟨hs.1, h3⟩]
      rcases le_total t R with h4 | h4
      · rw [val1 t ⟨hs.1.trans hst, h4⟩, hi _ ⟨hs.1, h3⟩ _ ⟨hs.1.trans hst, h4⟩, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hst)]
      · rw [val2 t h4 (by linarith),
          (arc (2 * R - t) ⟨by linarith, by linarith⟩ s ⟨hs.1, h3⟩).2 (by linarith)]
        ring
    · rw [val2 s h3 hs.2.le]
      have m1 : 2 * R - s ∈ Icc 0 R := ⟨by linarith [hs.2], by linarith⟩
      rcases le_total t (2 * R) with h4 | h4
      · rw [val2 t (h3.trans hst) h4, hi' _ m1 _ ⟨by linarith, by linarith⟩,
          abs_of_nonneg (by linarith)]
        ring
      · rw [val3 t h4 (by linarith [hs.2]), dist_comm,
          (arc _ m1 (t - 2 * R) ⟨by linarith, by linarith [hs.2]⟩).1 (by linarith)]
        ring
  have full : ∀ s t, s ≤ t → t - s ≤ R → dist (c s) (c t) = t - s := by
    intro s t hst hts
    obtain ⟨K, K1, K2⟩ : ∃ K, toIcoMod p 0 s = s - K ∧ ∀ u, c (u - K) = c u :=
      ⟨toIcoDiv p 0 s • (2 * R), (self_sub_toIcoDiv_zsmul p 0 s).symm,
        fun u => per.sub_zsmul_eq _⟩
    have k := core (s - K) (by rw [← K1]; exact toIcoMod_mem_Ico' p s) (t - K) (by linarith)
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
