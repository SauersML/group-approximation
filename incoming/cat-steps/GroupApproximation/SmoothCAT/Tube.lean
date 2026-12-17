import GroupApproximation.SmoothCAT.Charts

/-!
# Tubes in a chart

Let `u ≠ 0` be a vector of the space `V` of a chart, and `z` a point of the chart. Near `z` a point has three
coordinates: its coordinate `τ` in the direction of `u`, the rest `w` of its coordinate in `V`, and its coordinate
`pr` in the sphere. The points where they are at most `a` form a TUBE, and `Ψ w τ ω` is the point with the given
coordinates (`IsTube`, `IsChart.exists_tube`).

If a function decreases at the rate `r` near each point of the tube, along the translation by `u`, then it decreases
at this rate on the whole lines of the tube in the direction of `u` (`IsTube.fall`).
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-- A rate that holds near each point of an interval holds on the interval. -/
theorem decrease_of_local {f : ℝ → ℝ} {a b r : ℝ} (cont : ContinuousOn f (Icc a b))
    (loc : ∀ t ∈ Ico a b, ∃ η > 0, ∀ s, 0 ≤ s → s ≤ η → t + s ≤ b → f (t + s) ≤ f t - r * s) :
    ∀ t ∈ Icc a b, f t ≤ f a - r * (t - a) := by
  have cont2 : ContinuousOn (fun t => f t + r * (t - a)) (Icc a b) :=
    cont.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have cl : IsClosed (Icc a b ∩ (fun t => f t + r * (t - a)) ⁻¹' Iic (f a)) :=
    cont2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have key : Icc a b ⊆ {t | f t + r * (t - a) ≤ f a} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · rw [inter_comm]
      exact cl
    · show f a + r * (a - a) ≤ f a
      rw [sub_self, mul_zero, add_zero]
    · rintro t ⟨t1, t0, t2⟩ y hy
      have t1' : f t + r * (t - a) ≤ f a := t1
      have hy' : t < y := hy
      obtain ⟨η, η0, k⟩ := loc t ⟨t0, t2⟩
      obtain ⟨u, u0, u1, u2, u3⟩ : ∃ u > 0, u ≤ η ∧ u ≤ y - t ∧ u ≤ b - t :=
        ⟨min η (min (y - t) (b - t)),
          lt_min η0 (lt_min (by linarith only [hy']) (by linarith only [t2])), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      have a1 := k u u0.le u1 (by linarith only [u3])
      refine ⟨t + u, ?_, by linarith only [u0], by linarith only [u2]⟩
      show f (t + u) + r * (t + u - a) ≤ f a
      linarith only [a1, t1']
  intro t ht
  have k : f t + r * (t - a) ≤ f a := key ht
  linarith only [k]

variable {D : ℝ → ℝ → ℝ → ℝ} {m k : ℕ} {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace Ω] {U : Set Y} {v : Y → V} {pr : Y → Ω} {C : ℝ}

/-! ### Translations -/

theorem IsShift.near {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set Y}
    {v : Y → V} {pr : Y → Ω} {u : V} {g : ℝ → Y → Y} {x : Y} (h : IsShift U v pr u g x) :
    ∀ᶠ y in 𝓝 x, IsShift U v pr u g y := by
  obtain ⟨η, η0, k⟩ := h
  exact (eventually_eventually_nhds.2 k).mono fun _ hy => ⟨η, η0, hy⟩

/-- The translation by 0 does not decrease a function. -/
theorem IsShift.ne_zero (h : IsChart D m k U v pr C) {u : V} {g : ℝ → Y → Y} {z : Y} (hz : z ∈ U)
    (hg : IsShift U v pr u g z) {r : ℝ} (r0 : 0 < r) {φ : Y → ℝ} (s : Serves g z r φ) : u ≠ 0 := by
  intro u0
  obtain ⟨η1, p1, k1⟩ := hg
  obtain ⟨η2, p2, k2⟩ := s
  have q0 : 0 < min η1 η2 := lt_min p1 p2
  obtain ⟨a1, a2, a3, -⟩ := k1.self_of_nhds (min η1 η2) q0.le (min_le_left _ _)
  have a4 := k2.self_of_nhds (min η1 η2) q0.le (min_le_right _ _)
  have a5 := h.le _ a1 z hz
  rw [a2, a3, u0, smul_zero, add_zero, sub_self, norm_zero, dist_self, add_zero, mul_zero] at a5
  rw [dist_le_zero.1 a5] at a4
  have a6 := mul_pos r0 q0
  linarith only [a4, a6]

/-! ### Tubes -/

/-- The coordinates of the points of a tube. -/
def Box {V Ω : Type} [NormedAddCommGroup V] [MetricSpace Ω] (E : Set V) (z' : Ω) (a : ℝ) (p : V) (t : ℝ)
    (ω : Ω) : Prop :=
  p ∈ E ∧ ‖p‖ ≤ a ∧ |t| ≤ a ∧ dist ω z' ≤ a

/-- A tube of size `a` around a point of the open set `U`. It is a part of the compact set `B`. -/
structure IsTube {Y V Ω : Type} [MetricSpace Y] [NormedAddCommGroup V] [MetricSpace Ω] (U : Set Y) (w : Y → V)
    (τ : Y → ℝ) (pr : Y → Ω) (E : Set V) (Ψ : V → ℝ → Ω → Y) (z' : Ω) (a L : ℝ) (B : Set Y) : Prop where
  pos : 0 < a
  L0 : 0 < L
  isOpen : IsOpen U
  compact : IsCompact B
  sub : B ⊆ U
  cw : ContinuousOn w U
  ct : ContinuousOn τ U
  cpr : ContinuousOn pr U
  mem : ∀ x ∈ U, ‖w x‖ ≤ a → |τ x| ≤ a → dist (pr x) z' ≤ a → x ∈ B ∧ w x ∈ E ∧ Ψ (w x) (τ x) (pr x) = x
  coord : ∀ p t ω, Box E z' a p t ω → Ψ p t ω ∈ B ∧ w (Ψ p t ω) = p ∧ τ (Ψ p t ω) = t ∧ pr (Ψ p t ω) = ω
  lip : ∀ p t ω p' t' ω', Box E z' a p t ω → Box E z' a p' t' ω' →
    dist (Ψ p t ω) (Ψ p' t' ω') ≤ L * (‖p - p'‖ + |t - t'| + dist ω ω')

/-- Each point of a chart has tubes in each direction. -/
theorem IsChart.exists_tube [ProperSpace Y] (h : IsChart D m k U v pr C) {z : Y} (hz : z ∈ U) {u : V}
    (u0 : u ≠ 0) {N : Set Y} (hN : N ∈ 𝓝 z) :
    ∃ (w : Y → V) (τ : Y → ℝ) (E : Set V) (Ψ : V → ℝ → Ω → Y) (B : Set Y) (a L : ℝ),
      IsTube U w τ pr E Ψ (pr z) a L B ∧ B ⊆ N ∧ w z = 0 ∧ τ z = 0 ∧
        ∀ x q s, v q = v x + s • u → w q = w x ∧ τ q = τ x + s := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) u0
  have C0 : 0 < C := one_pos.trans_le h.one_le
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 h.image _ ⟨z, hz, rfl⟩
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 (inter_mem (h.isOpen.mem_nhds hz) hN)
  have n0 : 0 ≤ ‖u‖ := norm_nonneg u
  have A0 : 0 < 2 + ‖u‖ := by linarith only [n0]
  obtain ⟨L, hL⟩ : ∃ L, L = C * (2 + ‖u‖) := ⟨_, rfl⟩
  have L0 : 0 < L := by
    rw [hL]
    exact mul_pos C0 A0
  -- the size of the tube
  obtain ⟨a, a0, a1, a2⟩ : ∃ a > 0, a * (2 + ‖u‖) < ε ∧ L * (3 * a) ≤ ρ / 2 := by
    refine ⟨min (ε / 2 / (2 + ‖u‖)) (ρ / 6 / L), lt_min (div_pos (half_pos ε0) A0)
      (div_pos (by linarith only [ρ0]) L0), ?_, ?_⟩
    · have k := (le_div_iff₀ A0).1 (min_le_left (ε / 2 / (2 + ‖u‖)) (ρ / 6 / L))
      linarith only [k, ε0]
    · have k := (le_div_iff₀ L0).1 (min_le_right (ε / 2 / (2 + ‖u‖)) (ρ / 6 / L))
      linarith only [k]
  -- the coordinates
  obtain ⟨τ, hτ⟩ : ∃ τ : Y → ℝ, ∀ x, τ x = ℓ (v x - v z) := ⟨fun x => ℓ (v x - v z), fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Y → V, ∀ x, w x = v x - v z - τ x • u := ⟨fun x => v x - v z - τ x • u, fun _ => rfl⟩
  have wE : ∀ x, ℓ (w x) = 0 := fun x => by
    rw [hw x, map_sub, map_smul, hℓ, ← hτ x, smul_eq_mul, mul_one, sub_self]
  have self : ∀ x, v x = v z + w x + τ x • u := fun x => by
    rw [hw x]
    abel
  have co : ∀ q p t, ℓ p = 0 → v q = v z + p + t • u → w q = p ∧ τ q = t := by
    intro q p t h1 h2
    have e : v q - v z = p + t • u := by
      rw [h2]
      abel
    have e2 : τ q = t := by rw [hτ q, e, map_add, map_smul, h1, hℓ, smul_eq_mul, mul_one, zero_add]
    exact ⟨by rw [hw q, e2, e, add_sub_cancel_right], e2⟩
  have rel : ∀ x q s, v q = v x + s • u → w q = w x ∧ τ q = τ x + s := by
    intro x q s hq
    have e : v q - v z = v x - v z + s • u := by
      rw [hq]
      abel
    have e2 : τ q = τ x + s := by rw [hτ q, hτ x, e, map_add, map_smul, hℓ, smul_eq_mul, mul_one]
    refine ⟨?_, e2⟩
    rw [hw q, hw x, e2, e, add_smul]
    abel
  have wz : w z = 0 ∧ τ z = 0 := co z 0 0 (map_zero ℓ) (by rw [add_zero, zero_smul, add_zero])
  -- the distances
  have dl : ∀ x ∈ U, ∀ q ∈ U, dist x q ≤ L * (‖w x - w q‖ + |τ x - τ q| + dist (pr x) (pr q)) := by
    intro x hx q hq
    have e : v x - v q = (w x - w q) + (τ x - τ q) • u := by
      rw [hw x, hw q, sub_smul]
      abel
    have k1 : ‖v x - v q‖ ≤ ‖w x - w q‖ + |τ x - τ q| * ‖u‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have p1 := mul_nonneg n0 (norm_nonneg (w x - w q))
    have p2 := mul_nonneg n0 (dist_nonneg : 0 ≤ dist (pr x) (pr q))
    have p3 := norm_nonneg (w x - w q)
    have p4 := abs_nonneg (τ x - τ q)
    have p5 : 0 ≤ dist (pr x) (pr q) := dist_nonneg
    have k2 : ‖v x - v q‖ + dist (pr x) (pr q) ≤
        (2 + ‖u‖) * (‖w x - w q‖ + |τ x - τ q| + dist (pr x) (pr q)) := by
      linarith only [k1, p1, p2, p3, p4, p5]
    rw [hL, mul_assoc]
    exact (h.le x hx q hq).trans (mul_le_mul_of_nonneg_left k2 C0.le)
  have near : ∀ x ∈ U, ‖w x‖ ≤ a → |τ x| ≤ a → dist (pr x) (pr z) ≤ a → x ∈ closedBall z (ρ / 2) := by
    intro x hx h1 h2 h3
    have k := dl x hx z hz
    rw [wz.1, wz.2, sub_zero, sub_zero] at k
    have k1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) L0.le
    exact mem_closedBall.2 (by linarith only [k, k1, a2])
  -- the point with given coordinates
  have ex : ∀ (p : V) (t : ℝ) (ω : Ω), ∃ q, ‖p‖ ≤ a → |t| ≤ a → dist ω (pr z) ≤ a →
      q ∈ U ∧ v q = v z + p + t • u ∧ pr q = ω := fun p t ω => by
    by_cases hq : (v z + p + t • u, ω) ∈ ball (v z, pr z) ε
    · obtain ⟨q, q1, q2⟩ := hε hq
      obtain ⟨f1, f2⟩ := Prod.mk.inj q2
      exact ⟨q, fun _ _ _ => ⟨q1, f1, f2⟩⟩
    · refine ⟨z, fun h1 h2 h3 => absurd ?_ hq⟩
      have m1 := mul_nonneg a0.le n0
      rw [mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · show dist (v z + p + t • u) (v z) < ε
        have e : v z + p + t • u - v z = p + t • u := by abel
        rw [dist_eq_norm, e]
        have k1 := norm_add_le p (t • u)
        have k2 : ‖t • u‖ ≤ a * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h2 n0
        linarith only [k1, k2, h1, a1, a0]
      · show dist ω (pr z) < ε
        linarith only [h3, m1, a1, a0]
  choose Ψ hΨ using ex
  have cv : ContinuousOn v U := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal C) fun y hy q hq => ?_).continuousOn
    rw [dist_eq_norm]
    exact (h.v_le y hy q hq).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) dist_nonneg)
  have cτ : ContinuousOn τ U :=
    (ℓ.continuous.comp_continuousOn (cv.sub continuousOn_const)).congr fun x _ => hτ x
  have cw : ContinuousOn w U :=
    ((cv.sub continuousOn_const).sub (cτ.smul continuousOn_const)).congr fun x _ => hw x
  have coord : ∀ p t ω, Box {p | ℓ p = 0} (pr z) a p t ω →
      Ψ p t ω ∈ U ∧ w (Ψ p t ω) = p ∧ τ (Ψ p t ω) = t ∧ pr (Ψ p t ω) = ω := by
    rintro p t ω ⟨h0, h1, h2, h3⟩
    obtain ⟨f0, f1, f2⟩ := hΨ p t ω h1 h2 h3
    obtain ⟨f3, f4⟩ := co _ p t h0 f1
    exact ⟨f0, f3, f4, f2⟩
  have sub : closedBall z (ρ / 2) ⊆ U ∩ N := (closedBall_subset_ball (by linarith only [ρ0])).trans hρ
  refine ⟨w, τ, {p | ℓ p = 0}, Ψ, closedBall z (ρ / 2), a, L,
    { pos := a0
      L0 := L0
      isOpen := h.isOpen
      compact := isCompact_closedBall z (ρ / 2)
      sub := fun _ hx => (sub hx).1
      cw := cw
      ct := cτ
      cpr := h.continuousOn_pr
      mem := fun x hx h1 h2 h3 => ⟨near x hx h1 h2 h3, wE x, ?_⟩
      coord := fun p t ω b => ?_
      lip := fun p t ω p' t' ω' b b' => ?_ }, fun _ hx => (sub hx).2, wz.1, wz.2, rel⟩
  · obtain ⟨f0, f1, f2⟩ := hΨ (w x) (τ x) (pr x) h1 h2 h3
    have k := h.le _ f0 x hx
    rw [f1, ← self x, f2, sub_self, norm_zero, dist_self, add_zero, mul_zero] at k
    exact dist_le_zero.1 k
  · obtain ⟨f0, f1, f2, f3⟩ := coord p t ω b
    exact ⟨near _ f0 (by rw [f1]; exact b.2.1) (by rw [f2]; exact b.2.2.1) (by rw [f3]; exact b.2.2.2), f1, f2, f3⟩
  · obtain ⟨f0, f1, f2, f3⟩ := coord p t ω b
    obtain ⟨g0, g1, g2, g3⟩ := coord p' t' ω' b'
    have k := dl _ f0 _ g0
    rwa [f1, f2, f3, g1, g2, g3] at k

variable {w : Y → V} {τ : Y → ℝ} {E : Set V} {Ψ : V → ℝ → Ω → Y} {z' : Ω} {a L : ℝ} {B : Set Y}

/-- A function that is served at all points of the tube falls on the lines of the tube. -/
theorem IsTube.fall (T : IsTube U w τ pr E Ψ z' a L B) {g : ℝ → Y → Y} {u : V} {r : ℝ} {φ : Y → ℝ}
    (rel : ∀ x q s, v q = v x + s • u → w q = w x ∧ τ q = τ x + s) (sh : ∀ x ∈ B, IsShift U v pr u g x)
    (srv : ∀ x ∈ B, Serves g x r φ) (cont : Continuous φ) {p : V} {t t' : ℝ} {ω : Ω} (b : Box E z' a p t ω)
    (b' : Box E z' a p t' ω) (tt : t ≤ t') : φ (Ψ p t' ω) ≤ φ (Ψ p t ω) - r * (t' - t) := by
  have box : ∀ s, t ≤ s → s ≤ t' → Box E z' a p s ω := fun s h1 h2 =>
    ⟨b.1, b.2.1, abs_le.2 ⟨(abs_le.1 b.2.2.1).1.trans h1, h2.trans (abs_le.1 b'.2.2.1).2⟩, b.2.2.2⟩
  have cΨ : ContinuousOn (fun s => Ψ p s ω) (Icc t t') := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun s hs s' hs' => ?_).continuousOn
    have k := T.lip p s ω p s' ω (box s hs.1 hs.2) (box s' hs'.1 hs'.2)
    rw [sub_self, norm_zero, dist_self, zero_add, add_zero] at k
    rw [Real.dist_eq]
    exact k.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
  refine decrease_of_local (f := fun s => φ (Ψ p s ω)) (cont.comp_continuousOn cΨ) (fun s hs => ?_) t'
    ⟨tt, le_rfl⟩
  obtain ⟨c1, c2, c3, c4⟩ := T.coord p s ω (box s hs.1 hs.2.le)
  obtain ⟨η1, p1, k1⟩ := sh _ c1
  obtain ⟨η2, p2, k2⟩ := srv _ c1
  refine ⟨min η1 η2, lt_min p1 p2, fun d d0 d1 d2 => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := k1.self_of_nhds d d0 (d1.trans (min_le_left _ _))
  have a4 := k2.self_of_nhds d d0 (d1.trans (min_le_right _ _))
  obtain ⟨a5, a6⟩ := rel _ _ d a2
  rw [c2] at a5
  rw [c3] at a6
  rw [c4] at a3
  have bx := box (s + d) (by linarith only [hs.1, d0]) d2
  have e := (T.mem _ a1 (by rw [a5]; exact bx.2.1) (by rw [a6]; exact bx.2.2.1)
    (by rw [a3]; exact bx.2.2.2)).2.2
  rw [a5, a6, a3] at e
  show φ (Ψ p (s + d) ω) ≤ φ (Ψ p s ω) - r * d
  rw [e]
  exact a4

omit [NormedSpace ℝ V] in
/-- The point of the tube is a continuous function of its coordinates. -/
theorem IsTube.continuous_comp (T : IsTube U w τ pr E Ψ z' a L B) {Z : Type*} [TopologicalSpace Z] {p : Z → V}
    {t : Z → ℝ} {ω : Z → Ω} (cp : Continuous p) (ct : Continuous t) (cω : Continuous ω)
    (box : ∀ q, Box E z' a (p q) (t q) (ω q)) : Continuous fun q => Ψ (p q) (t q) (ω q) := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Tendsto (fun q => L * (‖p q - p q₀‖ + |t q - t q₀| + dist (ω q) (ω q₀))) (𝓝 q₀) (𝓝 0) := by
    have c1 : Continuous fun q => L * (‖p q - p q₀‖ + |t q - t q₀| + dist (ω q) (ω q₀)) :=
      continuous_const.mul (((cp.sub continuous_const).norm.add
        (continuous_abs.comp (ct.sub continuous_const))).add (cω.dist continuous_const))
    have k := c1.tendsto q₀
    rwa [sub_self, norm_zero, sub_self, abs_zero, dist_self, add_zero, add_zero, mul_zero] at k
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => T.lip _ _ _ _ _ _ (box q) (box q₀)) lim

end SmoothCAT
