import GroupApproximation.SmoothCAT.Divide
import GroupApproximation.SmoothCAT.TwoLaws

/-!
# The first variation of the distance from a point

Let `o₁` be a point of the segment from `z` to `o`, near `z`. If a motion decreases the distance
from `o₁` at the rate `r`, and starts near enough to `z`, then it decreases the distance from `o` at
the rate `r / 4` (`HasLaw.transfer`). The reason is that for `y` near `z` the segments from `y` to
`o` and to `o₁` have almost the same direction (`HasLaw.fan`).

* `HasLaw.compare`: the distance from `o` is at least as large as in the model cone at `z`.
* `HasLaw.slope`: the distance from `o` decreases on the way from `y` to a point `Q` that is
  closer to `o`, from the start.
-/

open Set Metric Filter Topology

namespace SmoothCAT

theorem exists_margin {e d p : ℝ} (h : e = 1 → d < p) : ∃ ζ > 0, e = 1 → d + ζ ≤ p := by
  by_cases he : e = 1
  · exact ⟨p - d, sub_pos.2 (h he), fun _ => by linarith⟩
  · exact ⟨1, one_pos, fun h' => absurd h' he⟩

section

variable {e : ℝ} {S K : ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type*} [MetricSpace Y]

/-! ### Segments that start at one point -/

/-- Two segments of length `l` from `y`: at the distance `σ` from `y` they are closer to each other
by the factor `σ / l`, up to a constant. -/
theorem HasLaw.shrink (M : HasLaw e S K D Y) {y P P' p p' : Y} {l σ : ℝ} (l0 : 0 < l)
    (l1 : l ≤ 1) (σ0 : 0 ≤ σ) (σl : σ ≤ l) (hP : dist y P = l) (hP' : dist y P' = l)
    (h1 : dist y p = σ) (h2 : dist p P = l - σ) (h3 : dist y p' = σ) (h4 : dist p' P' = l - σ) :
    l * dist p p' ≤ 16 * σ * dist P P' := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  have k1 := M.stewart y P p p' (fun _ => by linarith) (by
    unfold Between
    rw [h1, h2, hP]
    ring)
  have k2 := M.stewart y P' p' P (fun _ => by linarith) (by
    unfold Between
    rw [h3, h4, hP']
    ring)
  rw [hP, h1, h2, h3] at k1
  rw [hP', h3, h4, hP, dist_comm p' P, dist_comm P' P] at k2
  have sl := T.S_nonneg l0.le fun _ => by linarith
  have sσ := T.S_nonneg σ0 fun _ => by linarith
  have m1 := mul_le_mul_of_nonneg_right k1 sl
  have m2 := mul_le_mul_of_nonneg_left k2 sσ
  have n1 : S l ^ 2 * (e * (1 - K (dist p p'))) = S l ^ 2 * (2 * S (dist p p' / 2) ^ 2) := by
    rw [T.half]
  have n2 : S σ ^ 2 * (e * (1 - K (dist P P'))) = S σ ^ 2 * (2 * S (dist P P' / 2) ^ 2) := by
    rw [T.half]
  have n3 : e * (S l * (S (l - σ) * K σ) + S σ * (S (l - σ) * K l)) =
      e * (S l ^ 2 - S σ ^ 2) := by
    rw [T.S_sub]
    linear_combination e * S l ^ 2 * T.K_sq σ - e * S σ ^ 2 * T.K_sq l
  have k3 : (S l * S (dist p p' / 2)) ^ 2 ≤ (S σ * S (dist P P' / 2)) ^ 2 := by linarith
  have d0 : 0 ≤ dist p p' := dist_nonneg
  have d0' : 0 ≤ dist P P' := dist_nonneg
  have d1 := dist_triangle_left p p' y
  have d1' := dist_triangle_left P P' y
  have x1 := T.le_S l0.le fun _ => by linarith
  have x2 := T.le_S (t := dist p p' / 2) (by linarith) fun _ => by linarith
  have x3 := T.S_le σ0 (by linarith)
  have x4 := T.S_le (t := dist P P' / 2) (by linarith) (by linarith)
  have x5 := T.S_nonneg (t := dist P P' / 2) (by linarith) fun _ => by linarith
  have k4 := (abs_le_of_sq_le_sq' k3 (mul_nonneg sσ x5)).2
  have y1 : l / 2 * (dist p p' / 2 / 2) ≤ S l * S (dist p p' / 2) :=
    mul_le_mul x1 x2 (by linarith) sl
  have y2 : S σ * S (dist P P' / 2) ≤ 2 * σ * (2 * (dist P P' / 2)) :=
    mul_le_mul x3 x4 x5 (by linarith)
  linarith

/-- A point whose distances from `z` and `o` are almost those of the point `Q` of the segment is
near `Q`. -/
theorem HasLaw.exists_near (M : HasLaw e S K D Y) {z Q o : Y} (h : Between z Q o)
    (d0 : 0 < dist z o) (d1 : e = 1 → dist z o < Real.pi) {w : ℝ} (w0 : 0 < w) :
    ∃ ε > 0, ∀ P, dist z P ≤ dist z Q + ε → dist P o ≤ dist Q o + ε → dist Q P < w := by
  have T := M.trig
  by_cases hw : e = 1 → w ≤ Real.pi
  swap
  · obtain ⟨h1, h2⟩ := Classical.not_imp.1 hw
    exact ⟨1, one_pos, fun P _ _ => (M.dist_le h1 Q P).trans_lt (not_le.1 h2)⟩
  have hd : dist z Q + dist Q o = dist z o := h
  have A0 : 0 ≤ dist z Q := dist_nonneg
  have B0 : 0 ≤ dist Q o := dist_nonneg
  have sA := T.S_nonneg A0 fun he => by linarith [d1 he]
  have sB := T.S_nonneg B0 fun he => by linarith [d1 he]
  have sd := T.S_pos d0 d1
  have g0 : e * (S (dist z o) * K w) <
      e * (S (dist Q o) * K (dist z Q + 0) + S (dist z Q) * K (dist Q o + 0)) := by
    rw [add_zero, add_zero]
    have k1 := T.anti_lt le_rfl w0 hw
    rw [T.K_zero, mul_one] at k1
    have k2 := T.S_add (dist z Q) (dist Q o)
    rw [hd] at k2
    have k3 := mul_lt_mul_of_pos_left k1 sd
    have k4 : e * (S (dist Q o) * K (dist z Q) + S (dist z Q) * K (dist Q o)) =
        S (dist z o) * e := by
      rw [k2]
      ring
    rw [k4]
    linarith
  have cont : Continuous fun ε : ℝ =>
      e * (S (dist Q o) * K (dist z Q + ε) + S (dist z Q) * K (dist Q o + ε)) :=
    continuous_const.mul
      ((continuous_const.mul (T.continuous_K.comp (continuous_const.add continuous_id))).add
        (continuous_const.mul (T.continuous_K.comp (continuous_const.add continuous_id))))
  obtain ⟨η, η0, hη⟩ :=
    Metric.eventually_nhds_iff.1 ((cont.tendsto 0).eventually (lt_mem_nhds g0))
  obtain ⟨ζ, ζ0, hζ⟩ := exists_margin d1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (η / 2) ζ := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    exact lt_min (half_pos η0) ζ0
  have ε1 : ε ≤ η / 2 := by
    rw [hε]
    exact min_le_left _ _
  have ε2 : ε ≤ ζ := by
    rw [hε]
    exact min_le_right _ _
  have g1 : e * (S (dist z o) * K w) <
      e * (S (dist Q o) * K (dist z Q + ε) + S (dist z Q) * K (dist Q o + ε)) := by
    refine hη ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos ε0]
    linarith
  refine ⟨ε, ε0, fun P hP1 hP2 => ?_⟩
  by_contra hn
  have k := M.stewart z o Q P d1 h
  rw [dist_comm o P] at k
  have a1 := T.anti dist_nonneg hP1 fun he => by linarith [hζ he]
  have a2 := T.anti dist_nonneg hP2 fun he => by linarith [hζ he]
  have a3 := T.anti w0.le (not_lt.1 hn) fun he => M.dist_le he Q P
  have m1 := mul_le_mul_of_nonneg_left a1 sB
  have m2 := mul_le_mul_of_nonneg_left a2 sA
  have m3 := mul_le_mul_of_nonneg_left a3 sd.le
  linarith

/-- For `y` near `z` the segments from `y` to `o` and to `o₁` have almost the same direction. -/
theorem HasLaw.fan (M : HasLaw e S K D Y) {z o o₁ : Y} (h : Between z o₁ o)
    (t0 : 0 < dist z o₁) (t1 : dist z o₁ ≤ 1 / 2) (d1 : e = 1 → dist z o < Real.pi) {δ : ℝ}
    (δ0 : 0 < δ) : ∃ ε > 0, ∀ y, dist y z < ε → ∀ σ, 0 ≤ σ → σ ≤ dist z o₁ / 2 → ∀ p p',
      dist y p = σ → dist p o = dist y o - σ → dist y p' = σ → dist p' o₁ = dist y o₁ - σ →
        dist p p' ≤ δ * σ := by
  have p3 := Real.pi_gt_three
  have hd : dist z o₁ + dist o₁ o = dist z o := h
  obtain ⟨t, ht⟩ : ∃ t, t = dist z o₁ := ⟨_, rfl⟩
  rw [← ht] at hd t0 t1 ⊢
  have n1 : 0 ≤ dist o₁ o := dist_nonneg
  have d2 : e = 1 → dist z o₁ < Real.pi := fun _ => by
    rw [← ht]
    linarith
  obtain ⟨Q, Q1, Q2⟩ := M.seg z o₁ d2 (t / 2) (by linarith) (by
    rw [← ht]
    linarith)
  rw [← ht] at Q2
  have Q3 : dist Q o = dist z o - t / 2 :=
    le_antisymm (by linarith [dist_triangle Q o₁ o]) (by linarith [dist_triangle z Q o])
  have w0 : 0 < δ * (t / 2) / 32 := div_pos (mul_pos δ0 (by linarith)) (by norm_num)
  obtain ⟨ε₁, ε1, h1⟩ := M.exists_near (z := z) (Q := Q) (o := o) (by
    unfold Between
    rw [Q1, Q3]
    ring) (by linarith) d1 w0
  obtain ⟨ε₂, ε2, h2⟩ := M.exists_near (z := z) (Q := Q) (o := o₁) (by
    unfold Between
    rw [Q1, Q2, ← ht]
    ring) (by
    rw [← ht]
    exact t0) d2 w0
  obtain ⟨ζ, ζ0, hζ⟩ := exists_margin d1
  refine ⟨min (min ε₁ ε₂) (min (t / 2) ζ),
    lt_min (lt_min ε1 ε2) (lt_min (by linarith) ζ0), ?_⟩
  intro y hy σ σ0 σ1 p p' p1 p2 p1' p2'
  obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
  obtain ⟨hy3, hy4⟩ := lt_min_iff.1 hy1
  obtain ⟨hy5, hy6⟩ := lt_min_iff.1 hy2
  -- the segments go on up to the distance `t / 2`
  have key : ∀ u q : Y, (e = 1 → dist y u < Real.pi) → t / 2 ≤ dist y u → dist y q = σ →
      dist q u = dist y u - σ →
        ∃ P, dist q P = t / 2 - σ ∧ dist P u = dist y u - t / 2 ∧ dist y P = t / 2 := by
    intro u q u1 u2 q1 q2
    obtain ⟨P, P1, P2⟩ := M.seg q u (fun he => by linarith [u1 he]) (t / 2 - σ) (by linarith)
      (by linarith)
    have P3 : dist P u = dist y u - t / 2 := by
      rw [P2, q2]
      ring
    exact ⟨P, P1, P3, le_antisymm (by linarith [dist_triangle y q P])
      (by linarith [dist_triangle y P u])⟩
  have y1 := dist_triangle y z o
  have y2 := dist_triangle z y o
  have y3 := dist_triangle y z o₁
  have y4 := dist_triangle z y o₁
  rw [dist_comm z y] at y2 y4
  rw [← ht] at y3 y4
  obtain ⟨P, P1, P2, P3⟩ := key o p (fun he => by linarith [hζ he]) (by linarith) p1 p2
  obtain ⟨P', P1', P2', P3'⟩ := key o₁ p' (fun _ => by linarith) (by linarith) p1' p2'
  have f1 := h1 P (by linarith [dist_triangle z y P, dist_comm z y]) (by linarith)
  have f2 := h2 P' (by linarith [dist_triangle z y P', dist_comm z y]) (by linarith)
  have f3 := M.shrink (by linarith : 0 < t / 2) (by linarith) σ0 σ1 P3 P3' p1 P1 p1' P1'
  have f4 := (dist_triangle_left P P' Q).trans (add_le_add f1.le f2.le)
  have f5 := mul_le_mul_of_nonneg_left f4 (by linarith : 0 ≤ 16 * σ)
  have f6 : t / 2 * dist p p' ≤ t / 2 * (δ * σ) := by linarith
  exact le_of_mul_le_mul_left f6 (by linarith)

/-! ### Motions that decrease the distance from a point -/

/-- If `y'` is closer to `o` than `y`, then it is closer to the points of the segment from `y` to
`o`. -/
theorem HasLaw.transfer_point (M : HasLaw e S K D Y) {y y' o p : Y} {l σ r s : ℝ}
    (hl : dist y o = l) (l1 : l ≤ 1) (σ0 : 0 < σ) (σl : σ ≤ l) (r0 : 0 < r) (r1 : r ≤ 1)
    (s0 : 0 ≤ s) (hσ : σ * r = 96 * s) (h1 : dist y' y ≤ s) (h2 : dist y' o ≤ l - r * s)
    (p1 : dist y p = σ) (p2 : dist p o = l - σ) : dist y' p ≤ σ - r * s / 2 := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  have b0 : σ * r ≤ σ := mul_le_of_le_one_right σ0.le r1
  have b1 : r * s ≤ s := mul_le_of_le_one_left s0 r1
  have b2 : 0 ≤ r * s := mul_nonneg r0.le s0
  have k := M.stewart y o p y' (fun _ => by linarith) (by
    unfold Between
    rw [p1, p2, hl]
    ring)
  rw [hl, p1, p2, dist_comm y y', dist_comm o y', dist_comm p y'] at k
  have a1 := T.anti dist_nonneg h1 fun _ => by linarith
  have a2 := T.anti dist_nonneg h2 fun _ => by linarith
  have a3 := T.anti b2 b1 fun _ => by linarith
  have sA := T.S_nonneg (t := l - σ) (by linarith) fun _ => by linarith
  have sB := T.S_pos σ0 fun _ => by linarith
  have sC := T.S_pos (t := l) (by linarith) fun _ => by linarith
  have kl := T.K_nonneg (t := l) (by linarith) fun _ => by linarith
  have m1 := mul_le_mul_of_nonneg_left a1 sA
  have m2 := mul_le_mul_of_nonneg_left a2 sB.le
  have m3 := mul_nonneg (mul_nonneg kl sB.le) (sub_nonneg.2 a3)
  rw [T.S_sub] at k m1
  rw [T.K_sub] at m2
  have q : e * e * (S σ * (S l * S (r * s))) = S σ * (S l * S (r * s)) := by
    rw [T.sq, one_mul]
  have L : S l * (e * (K σ * K s) + S σ * S (r * s)) ≤ S l * (e * K (dist y' p)) := by linarith
  have L' := le_of_mul_le_mul_left L sC
  -- now the numbers
  have c1 := T.S_gap b2 (by linarith)
  have c2 := T.half s
  have c3 := T.half (r * s / 2)
  have c4 := T.S_half_sq s0 (by linarith)
  have c5 := T.K_le σ0.le (by linarith)
  have c6 := T.K_nonneg σ0.le fun _ => by linarith
  have c7 : e * K (r * s / 2) - e * K s ≤ 2 * s ^ 2 := by
    linarith [sq_nonneg (S (r * s / 2 / 2))]
  have m4 := mul_le_mul_of_nonneg_left c7 c6
  have m5 := mul_le_mul_of_nonneg_right c5 (mul_nonneg zero_le_two (sq_nonneg s))
  have m6 := mul_le_mul_of_nonneg_left c1 sB.le
  have m7 := mul_le_mul_of_nonneg_right (T.le_S σ0.le fun _ => by linarith)
    (by linarith : 0 ≤ r * s / 8)
  have q2 : σ / 2 * (r * s / 8) = 6 * s ^ 2 := by linear_combination s / 16 * hσ
  have q3 : e * e * (S σ * S (r * s / 2)) = S σ * S (r * s / 2) := by rw [T.sq, one_mul]
  have F : e * K (σ - r * s / 2) ≤ e * K (dist y' p) := by
    rw [T.K_sub]
    linarith
  exact T.le_of dist_nonneg (by linarith) (fun he => M.dist_le he y' p) F

/-- A motion that decreases the distance from `o₁` decreases the distance from `o`. -/
theorem HasLaw.transfer (M : HasLaw e S K D Y) {z o o₁ : Y} (h : Between z o₁ o)
    (t0 : 0 < dist z o₁) (t1 : dist z o₁ ≤ 1 / 2) (d1 : e = 1 → dist z o < Real.pi) {r : ℝ}
    (r0 : 0 < r) (r1 : r ≤ 1) : ∃ ε > 0, ∀ x, dist x z < ε → ∀ g : ℝ → Y → Y,
      (∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s ≤ η → dist (g s y) y ≤ s) →
        Serves g x r (fun y => dist y o₁) → Serves g x (r / 4) fun y => dist y o := by
  have p3 := Real.pi_gt_three
  have hd : dist z o₁ + dist o₁ o = dist z o := h
  have n1 : 0 ≤ dist o₁ o := dist_nonneg
  obtain ⟨ε₁, ε1, hf⟩ := M.fan h t0 t1 d1 (div_pos (pow_pos r0 2) (by norm_num : (0 : ℝ) < 384))
  obtain ⟨ζ, ζ0, hζ⟩ := exists_margin d1
  refine ⟨min ε₁ (min (dist z o₁ / 2) ζ), lt_min ε1 (lt_min (half_pos t0) ζ0), ?_⟩
  intro x hx g hg hs
  obtain ⟨η₁, η1, h1⟩ := hg
  obtain ⟨η₂, η2, h2⟩ := hs
  have near : ∀ᶠ y in 𝓝 x, y ∈ ball z (min ε₁ (min (dist z o₁ / 2) ζ)) :=
    isOpen_ball.mem_nhds (mem_ball.2 hx)
  refine ⟨min (min η₁ η₂) (dist z o₁ * r / 192),
    lt_min (lt_min η1 η2) (div_pos (mul_pos t0 r0) (by norm_num)), ?_⟩
  filter_upwards [h1, h2, near] with y y1 y2 y3 s s0 s1
  obtain ⟨z1, z2⟩ := lt_min_iff.1 (mem_ball.1 y3)
  obtain ⟨z3, z4⟩ := lt_min_iff.1 z2
  obtain ⟨s2, s3⟩ := le_min_iff.1 s1
  obtain ⟨s4, s5⟩ := le_min_iff.1 s2
  have k1 := y1 s s0 s4
  have k2 : dist (g s y) o₁ ≤ dist y o₁ - r * s := y2 s s0 s5
  show dist (g s y) o ≤ dist y o - r / 4 * s
  rcases s0.eq_or_lt with h0 | h0
  · rw [← h0] at k1 ⊢
    linarith [dist_triangle (g 0 y) y o]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 96 * s / r := ⟨_, rfl⟩
  have hσ' : σ * r = 96 * s := by
    rw [hσ]
    exact div_mul_cancel₀ _ r0.ne'
  have σ0 : 0 < σ := by
    rw [hσ]
    exact div_pos (by linarith) r0
  have σ1 : σ ≤ dist z o₁ / 2 := by
    rw [hσ]
    exact (div_le_iff₀ r0).2 (by linarith)
  have t2 := dist_triangle y z o
  have t3 := dist_triangle z y o
  have t4 := dist_triangle y z o₁
  have t5 := dist_triangle z y o₁
  rw [dist_comm z y] at t3 t5
  obtain ⟨p, p1, p2⟩ := M.seg y o (fun he => by linarith [hζ he]) σ σ0.le (by linarith)
  obtain ⟨p', p1', p2'⟩ := M.seg y o₁ (fun _ => by linarith) σ σ0.le (by linarith)
  have f := hf y z1 σ σ0.le σ1 p p' p1 p2 p1' p2'
  have k3 := M.transfer_point (y := y) (y' := g s y) (o := o₁) rfl (by linarith) σ0
    (by linarith) r0 r1 s0 hσ' k1 k2 p1' p2'
  have q : r ^ 2 / 384 * σ = r * s / 4 := by linear_combination r / 384 * hσ'
  have t6 := dist_triangle (g s y) p' p
  have t7 := dist_triangle (g s y) p o
  rw [dist_comm p' p] at t6
  linarith

/-! ### Comparison with the cone, and the way to a closer point -/

/-- The distance of `x` from `o`, if the direction of `x` at `z` has the angle `θ` with the
direction of `o`. -/
theorem HasLaw.compare (M : HasLaw e S K D Y) {z o o₁ x : Y} (h : Between z o₁ o)
    (t0 : 0 < dist z o₁) (t1 : dist z o₁ ≤ 1) (d1 : e = 1 → dist z o < Real.pi) {θ : ℝ}
    (hθ : K (dist o₁ x) = K (dist z x) * K (dist z o₁) +
      e * (S (dist z x) * S (dist z o₁) * Real.cos θ)) :
    e * K (dist x o) ≤ e * (K (dist z x) * K (dist z o)) +
      S (dist z x) * S (dist z o) * Real.cos θ := by
  have T := M.trig
  have k := M.stewart z o o₁ x d1 h
  have hd : dist o₁ o = dist z o - dist z o₁ := by
    have h' : dist z o₁ + dist o₁ o = dist z o := h
    linarith
  rw [hθ, hd, T.S_sub, dist_comm o x] at k
  have q : e * e * (S (dist z o) * (S (dist z x) * (S (dist z o₁) * Real.cos θ))) =
      S (dist z o) * (S (dist z x) * (S (dist z o₁) * Real.cos θ)) := by
    rw [T.sq, one_mul]
  have s := T.S_pos t0 fun _ => by linarith [Real.pi_gt_three]
  have L : S (dist z o₁) * (e * K (dist x o)) ≤ S (dist z o₁) *
      (e * (K (dist z x) * K (dist z o)) + S (dist z x) * S (dist z o) * Real.cos θ) := by
    linarith
  exact le_of_mul_le_mul_left L s

/-- On the way from `y` to a point `Q` that is closer to `o`, the distance from `o` decreases from
the start. -/
theorem HasLaw.slope (M : HasLaw e S K D Y) {y Q p o : Y} {l s κ : ℝ} (hl : dist y Q = l)
    (l0 : 0 < l) (l1 : l ≤ 1) (ho : e = 1 → dist y o ≤ Real.pi / 2) (κ0 : 0 ≤ κ)
    (κ1 : 256 * κ ≤ 1) (hQ : dist Q o ≤ dist y o - 16 * κ * l) (s0 : 0 ≤ s) (sl : s ≤ l / 2)
    (p1 : dist y p = s) (p2 : dist p Q = l - s) : dist p o ≤ dist y o - κ * s := by
  have T := M.trig
  have p3 := Real.pi_gt_three
  have n0 : 0 ≤ dist Q o := dist_nonneg
  have α0 : 0 ≤ dist y o := dist_nonneg
  have k := M.stewart y Q p o (fun _ => by linarith) (by
    unfold Between
    rw [p1, p2, hl]
    ring)
  rw [hl, p1, p2] at k
  obtain ⟨α, hα⟩ : ∃ α, α = dist y o := ⟨_, rfl⟩
  rw [← hα] at ho hQ α0 k ⊢
  have c0 : 0 ≤ κ * l := mul_nonneg κ0 l0.le
  have c1 : κ * s ≤ κ * l := mul_le_mul_of_nonneg_left (by linarith) κ0
  have c2 : 0 ≤ κ * s := mul_nonneg κ0 s0
  have c3 := mul_le_mul_of_nonneg_right κ1 l0.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 16 * κ * l := ⟨_, rfl⟩
  rw [← hδ] at hQ
  have δ0 : 0 ≤ δ := by linarith
  have δ1 : δ ≤ l / 16 := by linarith
  have a1 := T.anti n0 hQ fun he => by linarith [ho he]
  have kα := T.K_nonneg α0 ho
  have sα := T.S_nonneg α0 fun he => by linarith [ho he]
  have ss := T.S_nonneg s0 fun _ => by linarith
  have sl' := T.S_pos l0 fun _ => by linarith
  have sd := T.S_nonneg (t := l - s) (by linarith) fun _ => by linarith
  have F : 0 ≤ e * (S (l - s) + S s * K δ - S l * K (κ * s)) := by
    have x1 := T.excess (l - s) s
    rw [sub_add_cancel] at x1
    have y1 := T.le_S (t := (l - s) / 2) (by linarith) fun _ => by linarith
    have y2 := T.S_le (t := δ / 2) (by linarith) (by linarith)
    have y3 := T.S_nonneg (t := δ / 2) (by linarith) fun _ => by linarith
    have y4 : S (δ / 2) ^ 2 ≤ S ((l - s) / 2) ^ 2 := pow_le_pow_left₀ y3 (by linarith) 2
    have z1 := mul_nonneg sd (sq_nonneg (S (s / 2)))
    have z2 := mul_le_mul_of_nonneg_left y4 ss
    have z3 := mul_nonneg sl'.le (sq_nonneg (S (κ * s / 2)))
    have z4 : e * (S (l - s) + S s * K δ - S l * K (κ * s)) = e * (S (l - s) + S s - S l) -
        S s * (e * (1 - K δ)) + S l * (e * (1 - K (κ * s))) := by ring
    rw [z4, x1, T.half δ, T.half (κ * s)]
    linarith
  have G : 0 ≤ S s * S δ - S l * S (κ * s) := by
    have y1 := T.le_S s0 fun _ => by linarith
    have y2 := T.le_S δ0 fun _ => by linarith
    have y3 := T.S_le l0.le l1
    have y4 := T.S_le c2 (by linarith)
    have y5 := T.S_nonneg c2 fun _ => by linarith
    have z1 : s / 2 * (δ / 2) ≤ S s * S δ := mul_le_mul y1 y2 (by linarith) ss
    have z2 : S l * S (κ * s) ≤ 2 * l * (2 * (κ * s)) := mul_le_mul y3 y4 y5 (by linarith)
    have z3 : s / 2 * (δ / 2) = 2 * l * (2 * (κ * s)) := by
      rw [hδ]
      ring
    linarith
  have m1 := mul_nonneg kα F
  have m2 := mul_nonneg sα G
  have m3 := mul_le_mul_of_nonneg_left a1 ss
  rw [T.K_sub] at m3
  have q1 : e * e * (S s * (S α * S δ)) = S s * (S α * S δ) := by rw [T.sq, one_mul]
  have q2 : e * e * (S l * (S α * S (κ * s))) = S l * (S α * S (κ * s)) := by
    rw [T.sq, one_mul]
  have L : S l * (e * K (α - κ * s)) ≤ S l * (e * K (dist p o)) := by
    rw [T.K_sub]
    linarith
  exact T.le_of dist_nonneg (by linarith) (fun he => M.dist_le he p o)
    (le_of_mul_le_mul_left L sl')

end

end SmoothCAT
