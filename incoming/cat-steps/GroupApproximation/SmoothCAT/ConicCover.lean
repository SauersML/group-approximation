import GroupApproximation.SmoothCAT.ConicPieces

/-!
# The universal cover of a conic space is conic and proper

* `properOfGeodesic`: a complete, locally compact, geodesic space is proper. This is the theorem of
  Hopf and Rinow, in the form of Cohn-Vossen. Let `R` be the supremum of the radii of the compact
  balls around `x`. The ball of radius `R` is close to balls with smaller radii, so it is totally
  bounded, and compact. Then a neighbourhood of it is compact too, and contains a larger ball.
* `conicOfCover`: a metric universal cover of a conic space is conic. A cone chart at `cov z` gives
  one at `z` with a smaller radius (`IsMetricUniversalCover.exists_isConeAt`): near `z` the map
  `cov` preserves distances, and its image contains a ball around `cov z`.
-/

open Set

namespace SmoothCAT

/-! ### Complete, locally compact, geodesic spaces are proper -/

/-- In a geodesic space each point of the ball of radius `R + δ` has distance at most `δ` from the
ball of radius `R`. -/
theorem IsGeodesicSpace.exists_dist_le {X : Type*} [MetricSpace X] (h : IsGeodesicSpace X)
    {x y : X} {R δ : ℝ} (R0 : 0 ≤ R) (δ0 : 0 ≤ δ) (hy : dist x y ≤ R + δ) :
    ∃ p ∈ Metric.closedBall x R, dist y p ≤ δ := by
  rcases le_total (dist x y) R with hR | hR
  · exact ⟨y, Metric.mem_closedBall'.2 hR, by rwa [dist_self]⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := h x y
    have k0 := hγ 0 ⟨le_rfl, R0.trans hR⟩ R ⟨R0, hR⟩
    have k1 := hγ (dist x y) ⟨R0.trans hR, le_rfl⟩ R ⟨R0, hR⟩
    rw [h0, zero_sub, abs_neg, abs_of_nonneg R0] at k0
    rw [h1, abs_of_nonneg (sub_nonneg.2 hR)] at k1
    exact ⟨γ R, Metric.mem_closedBall'.2 k0.le, by linarith⟩

/-- **The theorem of Hopf and Rinow**, for metric spaces. -/
theorem IsGeodesicSpace.properSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] (h : IsGeodesicSpace X) : ProperSpace X := by
  refine ⟨fun x r => ?_⟩
  by_contra hr
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {R | 0 ≤ R ∧ IsCompact (Metric.closedBall x R)} := ⟨_, rfl⟩
  have h0 : (0 : ℝ) ∈ S := by
    have k : IsCompact (Metric.closedBall x 0) := by
      rw [Metric.closedBall_zero]
      exact isCompact_singleton
    rw [hS]
    exact ⟨le_rfl, k⟩
  have bdd : BddAbove S := ⟨r, fun R hR => by
    rw [hS] at hR
    by_contra hlt
    exact hr (hR.2.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall (not_le.1 hlt).le))⟩
  obtain ⟨R, hR⟩ : ∃ R, R = sSup S := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by
    rw [hR]
    exact le_csSup bdd h0
  -- the ball whose radius is the supremum is totally bounded
  have tb : TotallyBounded (Metric.closedBall x R) := by
    refine Metric.totallyBounded_iff.2 fun ε ε0 => ?_
    have lt : R - ε / 2 < sSup S := by
      rw [← hR]
      linarith
    obtain ⟨ρ, hρ, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ lt
    rw [hS] at hρ
    obtain ⟨t, ft, ht⟩ := Metric.totallyBounded_iff.1 hρ.2.totallyBounded (ε / 2) (half_pos ε0)
    refine ⟨t, ft, fun y hy => ?_⟩
    have hy' : dist x y ≤ ρ + ε / 2 := by linarith [Metric.mem_closedBall'.1 hy]
    obtain ⟨p, hp, k⟩ := h.exists_dist_le hρ.1 (half_pos ε0).le hy'
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
    have hyq : dist y q < ε := by linarith [dist_triangle y p q, Metric.mem_ball.1 hpq]
    exact mem_iUnion₂.2 ⟨q, hq, Metric.mem_ball.2 hyq⟩
  -- so it is compact, and a slightly larger ball is compact too
  obtain ⟨δ, δ0, hδ⟩ :=
    (tb.isCompact_of_isClosed Metric.isClosed_closedBall).exists_isCompact_cthickening
  have sub : Metric.closedBall x (R + δ) ⊆ Metric.cthickening δ (Metric.closedBall x R) := by
    intro y hy
    obtain ⟨p, hp, k⟩ := h.exists_dist_le R0 δ0.le (Metric.mem_closedBall'.1 hy)
    exact Metric.mem_cthickening_of_dist_le y p δ _ hp k
  have mem : R + δ ∈ S := by
    rw [hS]
    exact ⟨add_nonneg R0 δ0.le, hδ.of_isClosed_subset Metric.isClosed_closedBall sub⟩
  have k := le_csSup bdd mem
  rw [← hR] at k
  linarith

theorem properOfGeodesic : ProperOfGeodesic := by
  intro X _ _ _ h
  exact h.properSpace

/-! ### The universal cover of a conic space -/

/-- A cone chart at `cov z` gives a cone chart at `z`, with a smaller radius. -/
theorem IsMetricUniversalCover.exists_isConeAt {X M L : Type*} [MetricSpace X] [MetricSpace M]
    [MetricSpace L] {cov : X → M} (h : IsMetricUniversalCover cov) {D : ℝ → ℝ → ℝ → ℝ} {z : X}
    {R : ℝ} {dir : M → L} (hc : IsConeAt D (cov z) R dir) :
    ∃ R', IsConeAt D z R' (dir ∘ cov) := by
  obtain ⟨r, r0, hr⟩ := h.localIsometry z
  obtain ⟨r', r0', hr'⟩ := Metric.isOpen_iff.1
    (h.isCoveringMap.isOpenMap (Metric.ball z r) Metric.isOpen_ball) (cov z)
    (mem_image_of_mem cov (Metric.mem_ball_self r0))
  have iso : ∀ u v, dist z u < r → dist z v < r → dist (cov u) (cov v) = dist u v :=
    fun u v hu hv => hr u (Metric.mem_ball'.2 hu) v (Metric.mem_ball'.2 hv)
  have isoz : ∀ u, dist z u < r → dist (cov z) (cov u) = dist z u := fun u hu =>
    iso z u (by rwa [dist_self]) hu
  refine ⟨min R (min r r'), lt_min hc.pos (lt_min r0 r0'), fun u v hu hv => ?_,
    fun ξ t t0 t1 => ?_⟩
  · obtain ⟨u1, u2⟩ := lt_min_iff.1 hu
    obtain ⟨v1, v2⟩ := lt_min_iff.1 hv
    have u3 : dist z u < r := (lt_min_iff.1 u2).1
    have v3 : dist z v < r := (lt_min_iff.1 v2).1
    have k := hc.dist_eq (cov u) (cov v) (by rwa [isoz u u3]) (by rwa [isoz v v3])
    rw [isoz u u3, isoz v v3, iso u v u3 v3] at k
    exact k
  · obtain ⟨k1, k2⟩ := lt_min_iff.1 t1
    obtain ⟨y, hy, hξ⟩ := hc.point ξ t t0 k1
    obtain ⟨u, hu, rfl⟩ := hr' (Metric.mem_ball'.2 (hy.trans_lt (lt_min_iff.1 k2).2))
    exact ⟨u, (isoz u (Metric.mem_ball'.1 hu)).symm.trans hy, hξ⟩

theorem conicOfCover : ConicOfCover := by
  intro m D X M _ _ cov hcov hM z
  obtain ⟨L, dL, R, dir, k1, k2, k3, k4, k5⟩ := hM (cov z)
  obtain ⟨R', k⟩ := hcov.exists_isConeAt k5
  exact ⟨L, dL, R', dir ∘ cov, k1, k2, k3, k4, k⟩

end SmoothCAT
