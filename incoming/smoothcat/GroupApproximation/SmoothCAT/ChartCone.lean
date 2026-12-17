import GroupApproximation.SmoothCAT.Charts
import GroupApproximation.SmoothCAT.TwoLaws

/-!
# The chart of a cone

Let `Y` be a cone near `y₀` over the link `L`, and let `x` be another point of it. `chartOfCone`: on
a small ball around `x` the distance from `y₀` and the direction in `L` are a chart.

The ball is convex. By the law of cosines the distance of two points of it is comparable with the
difference of their distances from `y₀` plus the distance of their directions. On a segment the
directions form a segment of `L`, because the angles at `y₀` add up. The law of sines shows that
their speed is constant up to a factor.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-- PART B4.1. -/
theorem chartOfCone (HC : ConeOfPoint) : ChartOfCone := by
  intro n D Y L _ _ _ _ hD hL hn hs y₀ R dir hc x hx hR
  obtain ⟨e, S, K, M, -⟩ := hD.exists_model
  have T := M.trig
  have p3 := Real.pi_gt_three
  have R1 := hc.radius_le M (dir x)
  obtain ⟨r, hr⟩ : ∃ r, r = dist y₀ x := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    exact dist_pos.2 (Ne.symm hx)
  rw [← hr] at hR
  -- the constants
  obtain ⟨C₀, c0, hC₀⟩ := HC n D Y L hD hL hn hs y₀ R dir hc (r / 2) ((r + R) / 2)
    (by linarith) (by linarith)
  obtain ⟨σ, τ, σ0, hσ⟩ := T.bounds (a := r / 2) (b := (r + R) / 2) (by linarith) (by linarith)
    fun he => by linarith [R1 he]
  have τ0 : 0 < τ := by
    have k := hσ r (by linarith) (by linarith)
    exact σ0.trans_le (k.1.trans k.2)
  have q1 : 0 ≤ 4 / σ := div_nonneg (by norm_num) σ0.le
  have q2 : 0 ≤ 8 * τ / σ := div_nonneg (by linarith) σ0.le
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ + (4 / σ + 4) + 2 * τ + 8 * τ / σ := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have C2 : C₀ ≤ C := by linarith
  have C3 : 4 / σ + 4 ≤ C := by linarith
  have C4 : 2 * τ ≤ C := by linarith
  have C5 : 8 * τ / σ ≤ C := by linarith
  obtain ⟨ρ, ρ0, ρ1, ρ2, ρ3⟩ : ∃ ρ > 0, ρ ≤ r / 2 ∧ ρ ≤ (R - r) / 2 ∧ ρ * (8 * C) ≤ 1 := by
    have h8 : 0 < 8 * C := by linarith
    refine ⟨min (min (r / 2) ((R - r) / 2)) (1 / (8 * C)),
      lt_min (lt_min (by linarith) (by linarith)) (one_div_pos.2 h8),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀ h8).1 (min_le_right _ _)⟩
  have ρ4 : ρ ≤ 1 / 8 := by linarith [mul_le_mul_of_nonneg_left C1 ρ0.le]
  -- the points of the ball
  have rng : ∀ y ∈ ball x ρ, r / 2 ≤ dist y₀ y ∧ dist y₀ y ≤ (r + R) / 2 ∧ dist y₀ y < R := by
    intro y hy
    have k := mem_ball.1 hy
    have t1 := dist_triangle y₀ y x
    have t2 := dist_triangle y₀ x y
    rw [← hr] at t1 t2
    rw [dist_comm x y] at t2
    exact ⟨by linarith, by linarith, by linarith⟩
  have de : ∀ y ∈ ball x ρ, ∀ q ∈ ball x ρ,
      dist y q = D (dist y₀ y) (dist y₀ q) (dist (dir y) (dir q)) := fun y hy q hq =>
    hc.dist_eq y q (rng y hy).2.2 (rng q hq).2.2
  have bd : ∀ y ∈ ball x ρ, σ ≤ S (dist y₀ y) ∧ S (dist y₀ y) ≤ τ := fun y hy =>
    hσ _ (rng y hy).1 (rng y hy).2.1
  have sm : ∀ y ∈ ball x ρ, ∀ q ∈ ball x ρ, dist y q < 2 * ρ := fun y hy q hq => by
    linarith [dist_triangle_right y q x, mem_ball.1 hy, mem_ball.1 hq]
  have ang : ∀ y ∈ ball x ρ, ∀ q ∈ ball x ρ, dist (dir y) (dir q) ≤ C * dist y q := by
    intro y hy q hq
    have k := M.angle_le dist_nonneg dist_nonneg σ0 (bd y hy).1 (bd q hq).1 dist_nonneg
      (hL.le_pi (dir y) (dir q))
    rw [← de y hy q hq] at k
    exact k.trans (mul_le_mul_of_nonneg_right C3 dist_nonneg)
  have ang' : ∀ y ∈ ball x ρ, ∀ q ∈ ball x ρ, dist (dir y) (dir q) ≤ 1 / 4 := fun y hy q hq => by
    linarith [ang y hy q hq, mul_le_mul_of_nonneg_left (sm y hy q hq).le C0.le]
  have conv : ∀ y ∈ ball x ρ, ∀ q ∈ ball x ρ, ∀ p, Between y p q → p ∈ ball x ρ :=
    fun y hy q hq p hp => mem_ball.2 (M.dist_lt (fun _ => by linarith) hy hq hp)
  have tri : ∀ y ∈ ball x ρ, ∀ q ∈ ball x ρ, ∀ p ∈ ball x ρ, Between y p q →
      dist (dir y) (dir p) + dist (dir p) (dir q) = dist (dir y) (dir q) := by
    intro y hy q hq p hp h
    refine M.angle_add (a := dist y₀ y) (b := dist y₀ p) (c := dist y₀ q) dist_nonneg dist_nonneg
      dist_nonneg (σ0.trans_le (bd y hy).1) (σ0.trans_le (bd q hq).1) dist_nonneg
      (dist_triangle _ _ _) (by linarith [ang' y hy p hp, ang' p hp q hq]) ?_
    rw [← de y hy p hp, ← de p hp q hq, ← de y hy q hq]
    exact h
  refine ⟨ball x ρ, C, mem_ball_self ρ0, fun y hy => ?_,
    { one_le := C1
      compact := inferInstance
      spherical := hL
      conic := hn
      round := hs
      isOpen := isOpen_ball
      convex := conv
      image := ?_
      v_le := fun y _ q _ => ?_
      pr_le := ang
      le := fun y hy q hq => ?_
      lt_pi := fun y hy q hq => by linarith [ang' y hy q hq]
      between := fun y hy q hq p hp => tri y hy q hq p (conv y hy q hq p hp) hp
      even := fun y hy q hq p hp => ?_
      cone := fun y hy t t0 t1 h => ?_ }⟩
  · rw [mem_ball, dist_comm]
    exact (rng y hy).2.2
  · -- the image is open
    rw [Metric.isOpen_iff]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ρ - dist y x := ⟨_, rfl⟩
    have δ0 : 0 < δ := by linarith [mem_ball.1 hy]
    have h2 : 0 < 2 * C := by linarith
    obtain ⟨w, hw⟩ : ∃ w, w = δ / (2 * C) := ⟨_, rfl⟩
    have w0 : 0 < w := by
      rw [hw]
      exact div_pos δ0 h2
    have w1 : w * (2 * C) = δ := by
      rw [hw]
      exact div_mul_cancel₀ δ h2.ne'
    have w2 := mul_le_mul_of_nonneg_left C1 w0.le
    refine ⟨w, w0, ?_⟩
    rintro ⟨t, ξ⟩ hq
    have hq' := mem_ball.1 hq
    rw [Prod.dist_eq] at hq'
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hq'
    have h5 : |t - dist y₀ y| < w := h3
    have h6 : dist ξ (dir y) < w := h4
    obtain ⟨h7, h8⟩ := abs_lt.1 h5
    have t1 := dist_triangle y₀ y x
    have t2 := dist_triangle y₀ x y
    rw [← hr] at t1 t2
    rw [dist_comm x y] at t2
    have t0 : 0 < t := by linarith
    have tR : t < R := by linarith
    obtain ⟨u, u1, u2⟩ := hc.point ξ t t0 tR
    have k1 : dist u y = D t (dist y₀ y) (dist ξ (dir y)) := by
      rw [hc.dist_eq u y (by rw [u1]; exact tR) (rng y hy).2.2, u1, u2]
    have s1 := hσ t (by linarith) (by linarith)
    have k2 := M.le_angle (a := t) (b := dist y₀ y) (θ := dist ξ (dir y)) t0.le dist_nonneg
      (σ0.le.trans s1.1) (fun he => ⟨by linarith [R1 he], M.dist_le he _ _⟩) dist_nonneg
      (hL.le_pi _ _)
    rw [← k1] at k2
    have k3 : S t * dist ξ (dir y) ≤ τ * w := mul_le_mul s1.2 h6.le dist_nonneg τ0.le
    have k4 := mul_le_mul_of_nonneg_left C4 w0.le
    refine ⟨u, ?_, Prod.ext u1 u2⟩
    rw [mem_ball]
    linarith [dist_triangle u y x]
  · show ‖dist y₀ y - dist y₀ q‖ ≤ C * dist y q
    rw [Real.norm_eq_abs, dist_comm y₀ y, dist_comm y₀ q]
    have k := mul_le_mul_of_nonneg_right C1 (dist_nonneg : 0 ≤ dist y q)
    linarith [abs_dist_sub_le y q y₀]
  · show dist y q ≤ C * (‖dist y₀ y - dist y₀ q‖ + dist (dir y) (dir q))
    have k := M.le_angle (a := dist y₀ y) (b := dist y₀ q) (θ := dist (dir y) (dir q)) dist_nonneg
      dist_nonneg (σ0.le.trans (bd y hy).1) (fun he => ⟨M.dist_le he _ _, M.dist_le he _ _⟩)
      dist_nonneg (hL.le_pi _ _)
    rw [← de y hy q hq] at k
    rw [Real.norm_eq_abs]
    have m1 := mul_le_mul_of_nonneg_right (bd y hy).2
      (dist_nonneg : 0 ≤ dist (dir y) (dir q))
    have m2 := mul_le_mul_of_nonneg_right C1 (abs_nonneg (dist y₀ y - dist y₀ q))
    have m3 := mul_le_mul_of_nonneg_right C4 (dist_nonneg : 0 ≤ dist (dir y) (dir q))
    linarith
  · have hp' := conv y hy q hq p hp
    have k := M.even_le (a := dist y₀ y) (b := dist y₀ p) (c := dist y₀ q)
      (α := dist (dir y) (dir p)) (β := dist (dir p) (dir q)) (γ := dist (dir y) (dir q))
      dist_nonneg dist_nonneg dist_nonneg σ0 (bd q hq).1 (σ0.le.trans (bd p hp').1) (bd p hp').2
      dist_nonneg dist_nonneg (tri y hy q hq p hp' hp) (by linarith [ang' y hy q hq])
      (by rw [← de y hy p hp', ← de p hp' q hq, ← de y hy q hq]; exact hp)
      (by rw [← de y hy q hq]; linarith [sm y hy q hq])
    rw [← de y hy p hp', ← de y hy q hq] at k
    exact k.trans (mul_le_mul_of_nonneg_right C5 (mul_nonneg dist_nonneg dist_nonneg))
  · exact (hC₀ y (rng y hy).1 (rng y hy).2.1 t t0 t1 h).mono (div_pos t0 C0)
      (div_le_div_of_nonneg_left t0.le (one_pos.trans_le c0) C2)

end SmoothCAT
