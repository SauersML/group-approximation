import GroupApproximation.SmoothCAT.VertexStar

/-!
# The link condition, with one radius for all Gram matrices near a given one

Let `L` be a complex of spherical simplices whose vertex links are CAT(1). Then every ball of the radius
`ballRadius U κ M` is CAT(1) (`isSpherical_ball`), where `κ` and `M` are the constants of `Good`. So the
radius is the same for all Gram matrices near a given one.

The proof: a point `x` has a coordinate `x u` that is not small. The coordinates are Lipschitz functions.
So all short chains that start near `x` stay in the star of `u`, which is a piece of the suspension of the
link of `u` (`dist_eq_ang`), and the suspension is CAT(1).

* `linkCondition`: this gives `LinkCondition` (PART M3).
-/

open Filter Real
open scoped Topology

namespace SmoothCAT

/-- A space with at most one point is CAT(1). -/
theorem IsSpherical.of_forall_eq {X : Type*} [MetricSpace X] (h : ∀ x y : X, x = y) :
    IsSpherical X where
  le_pi x y := by
    rw [h x y, dist_self]
    exact pi_pos.le
  seg x y _ s hs := by
    rw [h x y, dist_self] at hs
    refine ⟨x, ?_, ?_⟩
    · rw [dist_self]
      exact le_antisymm hs.1 hs.2
    · rw [h x y, dist_self]
      linarith [hs.1, hs.2]
  stewart x y p _ _ z := by
    rw [h x z, h y z, h p z, dist_self, sin_zero, zero_mul, add_zero]

section Compare

variable {U : Type*} [Fintype U] [DecidableEq U] {L : Cx U} {G : Matrix U U ℝ} {κ M : ℝ} {u : U}

theorem pos_of_lt_sqrt_mul {a t : ℝ} (h0 : 0 ≤ a) (h : a < √κ * t) : 0 < t := by
  by_contra n
  have k := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg κ) (not_lt.1 n)
  linarith

omit [DecidableEq U] in
theorem Sph.mem_star {y : Sph L G} (h : 0 < y.1 u) : y.1 ∈ starSet G u L := by
  obtain ⟨h0, h1 | ⟨s, hs, k⟩⟩ := y.2.1
  · rw [h1] at h
    exact absurd h (lt_irrefl (0 : ℝ))
  · exact ⟨y.2.2, fun a _ => h0 a, s, hs, k u h.ne', k⟩

omit [DecidableEq U] in
theorem Star.mem_sph {c : Star G u L} (h : 0 ≤ c.1 u) :
    c.1 ∈ L.cone ∧ gramForm G c.1 c.1 = 1 := by
  obtain ⟨h1, h2, s, hs, -, k⟩ := c.2
  refine ⟨⟨fun a => ?_, Or.inr ⟨s, hs, k⟩⟩, h1⟩
  by_cases e : a = u
  · rw [e]
    exact h
  · exact h2 a e

variable (H : Good L κ M G) (hκ : 0 < κ)
include H hκ

omit [DecidableEq U] in
theorem Sph.coord_chain {y z : Sph L G} {a : ℝ} (k : Chain Sph.cell Sph.len y z a) (b : U) :
    √κ * |y.1 b - z.1 b| ≤ a := by
  induction k with
  | nil _ => rw [sub_self, abs_zero, mul_zero]
  | @cons x y w _ h1 _ ih =>
    have k1 : √κ * |x.1 b - y.1 b| ≤ Sph.len x y := H.coord_le hκ h1 x.2.2 y.2.2 b
    have k3 := mul_le_mul_of_nonneg_left (abs_sub_le (x.1 b) (y.1 b) (w.1 b)) (sqrt_nonneg κ)
    rw [mul_add] at k3
    linarith

omit [DecidableEq U] in
/-- A chain of `L` that starts far enough from the faces without `u` is a chain in the star. -/
theorem star_of_chain {y z : Sph L G} {a : ℝ} (k : Chain Sph.cell Sph.len y z a) :
    a < √κ * y.1 u → ∃ (hy : y.1 ∈ starSet G u L) (hz : z.1 ∈ starSet G u L),
      Chain Star.cell Star.len (⟨y.1, hy⟩ : Star G u L) ⟨z.1, hz⟩ a := by
  induction k with
  | nil _ =>
    intro h
    have hx := Sph.mem_star (pos_of_lt_sqrt_mul le_rfl h)
    exact ⟨hx, hx, Chain.nil _⟩
  | @cons x y _ a h1 h2 ih =>
    intro h
    have a0 : 0 ≤ a := h2.length_nonneg fun _ _ => arccos_nonneg _
    have l0 : 0 ≤ Sph.len x y := arccos_nonneg _
    have hx := pos_of_lt_sqrt_mul (add_nonneg l0 a0) h
    have k1 : √κ * |x.1 u - y.1 u| ≤ Sph.len x y := H.coord_le hκ h1 x.2.2 y.2.2 u
    have k2 := mul_le_mul_of_nonneg_left (le_abs_self (x.1 u - y.1 u)) (sqrt_nonneg κ)
    rw [mul_sub] at k2
    obtain ⟨hy, hw, c⟩ := ih (by linarith)
    obtain ⟨s, hs, k3, k4⟩ := h1
    have ce : Star.cell (⟨x.1, Sph.mem_star hx⟩ : Star G u L) ⟨y.1, hy⟩ :=
      ⟨s, hs, k3 u hx.ne', k3, k4⟩
    have e : Star.len (⟨x.1, Sph.mem_star hx⟩ : Star G u L) ⟨y.1, hy⟩ = Sph.len x y := rfl
    have k := Chain.cons (len := Star.len) ce c
    rw [e] at k
    exact ⟨Sph.mem_star hx, hw, k⟩

omit [DecidableEq U] in
/-- A chain in the star that starts far enough from the faces without `u` is a chain of `L`. -/
theorem sph_of_chain {c c' : Star G u L} {a : ℝ} (k : Chain Star.cell Star.len c c' a) :
    a < √κ * c.1 u → ∃ (hy : c.1 ∈ L.cone ∧ gramForm G c.1 c.1 = 1)
      (hz : c'.1 ∈ L.cone ∧ gramForm G c'.1 c'.1 = 1),
      Chain Sph.cell Sph.len (⟨c.1, hy⟩ : Sph L G) ⟨c'.1, hz⟩ a := by
  induction k with
  | nil _ =>
    intro h
    have hx := Star.mem_sph (pos_of_lt_sqrt_mul le_rfl h).le
    exact ⟨hx, hx, Chain.nil _⟩
  | @cons x y _ a h1 h2 ih =>
    intro h
    have a0 : 0 ≤ a := h2.length_nonneg fun _ _ => arccos_nonneg _
    have l0 : 0 ≤ Star.len x y := arccos_nonneg _
    have hx := pos_of_lt_sqrt_mul (add_nonneg l0 a0) h
    obtain ⟨s, hs, -, k3, k4⟩ := h1
    have k1 : √κ * |x.1 u - y.1 u| ≤ Star.len x y :=
      H.coord_le hκ ⟨s, hs, k3, k4⟩ x.2.1 y.2.1 u
    have k2 := mul_le_mul_of_nonneg_left (le_abs_self (x.1 u - y.1 u)) (sqrt_nonneg κ)
    rw [mul_sub] at k2
    obtain ⟨hy, hw, c⟩ := ih (by linarith)
    have ce : Sph.cell (⟨x.1, Star.mem_sph hx.le⟩ : Sph L G) ⟨y.1, hy⟩ := ⟨s, hs, k3, k4⟩
    have e : Sph.len (⟨x.1, Star.mem_sph hx.le⟩ : Sph L G) ⟨y.1, hy⟩ = Star.len x y := rfl
    have k := Chain.cons (len := Sph.len) ce c
    rw [e] at k
    exact ⟨Star.mem_sph hx.le, hw, k⟩

/-- If the link of `u` is empty, then there is only one point with a positive coordinate at `u`. -/
theorem Sph.eq_of_isEmpty (hu : 0 < G u u) (emp : IsEmpty (Lk L G u)) {y z : Sph L G}
    (hy : 0 < y.1 u) (hz : 0 < z.1 u) : y = z := by
  have zero : ∀ x : Sph L G, 0 < x.1 u → ∀ a, a ≠ u → x.1 a = 0 := by
    intro x hx
    obtain ⟨-, h0, h1⟩ := exists_direction hu H hκ (Sph.mem_star hx)
    by_cases e : gramForm (linkMatrix G u) x.1 x.1 = 0
    · exact h0 e
    · obtain ⟨ζ, -⟩ := h1 e
      exact emp.elim ζ
  have e : y.1 = (y.1 u / z.1 u) • z.1 := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = u
    · rw [ha, div_mul_cancel₀ _ hz.ne']
    · rw [zero y hy a ha, zero z hz a ha, mul_zero]
  have t0 : 0 < y.1 u / z.1 u := div_pos hy hz
  have k := y.2.2
  rw [e, gramForm_smul_left, gramForm_smul_right, z.2.2, mul_one] at k
  have t1 : y.1 u / z.1 u = 1 := by
    have q : (y.1 u / z.1 u - 1) * (y.1 u / z.1 u + 1) = 0 := by linear_combination k
    exact sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_right (add_pos t0 one_pos).ne')
  rw [t1, one_smul] at e
  exact Subtype.ext e

variable (hu : 0 < G u u) [d : MetricSpace (Lk L G u)]
  (hd : IsLinkMetric (linkCx L u) (linkMatrix G u) d) [e : MetricSpace (Sph L G)]
  (he : IsLinkMetric L G e)
include hu hd he

/-- Near a point with a large coordinate at `u` the distance in `L` is the distance in the suspension of
the link of `u`. -/
theorem dist_eq_ang {y z : Sph L G} {p q : Pt L G u} (hp : (p.star H.symm hu).1 = y.1)
    (hq : (q.star H.symm hu).1 = z.1) {R : ℝ} (hR : R ≤ π) (hy : R < √κ * y.1 u)
    (h : dist y z < R ∨ p.ang q < R) : dist y z = p.ang q := by
  have p1 : dist y z < R → p.ang q ≤ dist y z := by
    intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb, c⟩ := he.chain y z (h.trans_le hR) (min R (dist y z + ε))
      (lt_min h (lt_add_of_pos_right _ hε))
    obtain ⟨h1, h2, c'⟩ := star_of_chain H hκ c ((hb.trans_le (min_le_left _ _)).trans hy)
    exact (Pt.ang_le_of_chain hu hd H hκ c' p q (Subtype.ext hp) (Subtype.ext hq)).trans
      (hb.le.trans (min_le_right _ _))
  have p2 : p.ang q < R → dist y z ≤ p.ang q := by
    intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb, c⟩ := Pt.exists_chain hu hd H hκ p q (lt_min hε (sub_pos.2 h))
    have b1 : b < p.ang q + ε :=
      hb.trans_le (add_le_add le_rfl (min_le_left _ _))
    have b2 : b < R := by
      have k := min_le_right ε (R - p.ang q)
      linarith
    obtain ⟨h1, h2, c'⟩ := sph_of_chain H hκ c (by rw [hp]; exact b2.trans hy)
    have k := he.dist_le_length c'
    have e1 : (⟨(p.star H.symm hu).1, h1⟩ : Sph L G) = y := Subtype.ext hp
    have e2 : (⟨(q.star H.symm hu).1, h2⟩ : Sph L G) = z := Subtype.ext hq
    rw [e1, e2] at k
    exact k.trans b1.le
  rcases h with h | h
  · exact le_antisymm (p2 ((p1 h).trans_lt h)) (p1 h)
  · exact le_antisymm (p2 h) (p1 ((p2 h).trans_lt h))

omit he e in
/-- Points of the suspension near a point of `L` with a large coordinate at `u` lie in `L`. -/
theorem exists_sph {y : Sph L G} {p q : Pt L G u} (hp : (p.star H.symm hu).1 = y.1) {R : ℝ}
    (hy : R < √κ * y.1 u) (h : p.ang q < R) : ∃ z : Sph L G, (q.star H.symm hu).1 = z.1 := by
  obtain ⟨_, hb, c⟩ := Pt.exists_chain hu hd H hκ p q (sub_pos.2 h)
  rw [add_sub_cancel] at hb
  obtain ⟨-, h2, -⟩ := sph_of_chain H hκ c (by rw [hp]; exact hb.trans hy)
  exact ⟨⟨_, h2⟩, rfl⟩

omit [DecidableEq U] hu hd d in
theorem Sph.coord_dist {y z : Sph L G} (h : dist y z < π) (b : U) :
    √κ * y.1 b - dist y z ≤ √κ * z.1 b := by
  have k : √κ * |y.1 b - z.1 b| ≤ dist y z := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨_, ha, c⟩ := he.chain y z h (dist y z + ε) (lt_add_of_pos_right _ hε)
    exact (Sph.coord_chain H hκ c b).trans ha.le
  have k2 := mul_le_mul_of_nonneg_left (le_abs_self (y.1 b - z.1 b)) (sqrt_nonneg κ)
  rw [mul_sub] at k2
  linarith

end Compare

/-! ### Balls -/

/-- A radius for which all balls are CAT(1), if the vertex links are CAT(1). -/
noncomputable def ballRadius (U : Type*) [Fintype U] (κ M : ℝ) : ℝ :=
  min (√κ * coordBound U M / 8) (1 / 4)

theorem ballRadius_pos {U : Type*} [Fintype U] {κ M : ℝ} (hκ : 0 < κ) (hM : 0 < M) :
    0 < ballRadius U κ M :=
  lt_min (div_pos (mul_pos (sqrt_pos.2 hκ) (coordBound_pos hM)) (by norm_num)) (by norm_num)

/-- Balls of radius less than `π / 2` are convex. -/
theorem lt_of_spherical_ineq {l s a b c r : ℝ} (l0 : 0 < l) (l1 : l < π) (s0 : 0 ≤ s) (s1 : s ≤ l)
    (r1 : r ≤ π / 2) (a0 : 0 ≤ a) (a1 : a < r) (b0 : 0 ≤ b) (b1 : b < r) (c1 : c ≤ π)
    (h : sin (l - s) * cos a + sin s * cos b ≤ sin l * cos c) : c < r := by
  by_contra n
  push Not at n
  have r0 : 0 < r := a0.trans_lt a1
  have S0 : 0 < sin l := sin_pos_of_pos_of_lt_pi l0 l1
  have p1 : 0 ≤ sin (l - s) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith only [s1]) (by linarith only [s0, l1])
  have p2 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi s0 (by linarith only [s1, l1])
  have add : sin l ≤ sin (l - s) + sin s := by
    have k := sin_add (l - s) s
    rw [sub_add_cancel] at k
    rw [k]
    have k1 := mul_le_mul_of_nonneg_left (cos_le_one s) p1
    have k2 := mul_le_mul_of_nonneg_right (cos_le_one (l - s)) p2
    linarith only [k1, k2]
  have ka : cos r < cos a := cos_lt_cos_of_nonneg_of_le_pi a0 (by linarith only [r1, pi_pos]) a1
  have kb : cos r < cos b := cos_lt_cos_of_nonneg_of_le_pi b0 (by linarith only [r1, pi_pos]) b1
  have kc : cos c ≤ cos r := cos_le_cos_of_nonneg_of_le_pi r0.le c1 n
  have kr : 0 ≤ cos r :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [r0, pi_pos]) r1
  obtain ⟨m, hm⟩ : ∃ m, m = min (cos a) (cos b) := ⟨_, rfl⟩
  have m0 : cos r < m := by
    rw [hm]
    exact lt_min ka kb
  have m1 : m ≤ cos a := by
    rw [hm]
    exact min_le_left _ _
  have m2 : m ≤ cos b := by
    rw [hm]
    exact min_le_right _ _
  have q1 := mul_le_mul_of_nonneg_left m1 p1
  have q2 := mul_le_mul_of_nonneg_left m2 p2
  have q3 := mul_le_mul_of_nonneg_right add (kr.trans m0.le)
  have q4 := mul_lt_mul_of_pos_left m0 S0
  have q5 := mul_le_mul_of_nonneg_left kc S0.le
  rw [add_mul] at q3
  linarith only [h, q1, q2, q3, q4, q5]

/-- **The link condition with a uniform radius.** If the vertex links are CAT(1), then all balls of the
radius `ballRadius U κ M` are CAT(1). -/
theorem isSpherical_ball {U : Type} [Fintype U] [DecidableEq U] {L : Cx U} {G : Matrix U U ℝ}
    {κ M : ℝ} (h2 : LinkMetricExists) (H : Good L κ M G) (hκ : 0 < κ) (hM : 0 < M)
    (hL : ∀ u, {u} ∈ L.faces → LinkIsSpherical (linkCx L u) (linkMatrix G u))
    (e : MetricSpace (Sph L G)) (he : IsLinkMetric L G e) (x : Sph L G) :
    IsSpherical (Metric.ball x (ballRadius U κ M)) := by
  obtain ⟨u, hxu⟩ := H.exists_coord hM x.2.1.1 x.2.2
  have sκ : 0 < √κ := sqrt_pos.2 hκ
  obtain ⟨r, hr⟩ : ∃ r, r = ballRadius U κ M := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    exact ballRadius_pos hκ hM
  have r1 : r ≤ √κ * coordBound U M / 8 := by
    rw [hr]
    exact min_le_left _ _
  have r2 : r ≤ 1 / 4 := by
    rw [hr]
    exact min_le_right _ _
  have xu : 8 * r ≤ √κ * x.1 u := by
    have k := mul_le_mul_of_nonneg_left hxu sκ.le
    linarith only [k, r1]
  have p3 := pi_gt_three
  have rπ : 4 * r ≤ π := by linarith only [r2, p3]
  have hx0 : 0 < x.1 u := (coordBound_pos hM).trans_le hxu
  have huL : {u} ∈ L.faces := by
    obtain ⟨-, -, s, hs, hus, -⟩ := Sph.mem_star hx0
    exact (L.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hus)
      (Finset.singleton_nonempty u)
  have hu : 0 < G u u := H.vertex_pos hκ huL
  obtain ⟨d, hd, -⟩ := h2 U (linkCx L u) (linkMatrix G u) ((H.isGram hκ).link hu)
  have sph : IsSpherical (Lk L G u) := hL u huL d hd
  have yu : ∀ y ∈ Metric.ball x r, 7 * r ≤ √κ * y.1 u := by
    intro y hy
    rw [Metric.mem_ball'] at hy
    have k := Sph.coord_dist H hκ he (y := x) (z := y) (by linarith only [hy, rπ, r0]) u
    linarith only [k, xu, hy]
  rw [← hr]
  rcases isEmpty_or_nonempty (Lk L G u) with emp | _
  · refine IsSpherical.of_forall_eq fun y z => Subtype.ext ?_
    exact Sph.eq_of_isEmpty H hκ hu emp
      (pos_of_lt_sqrt_mul (κ := κ) le_rfl (by linarith only [yu y.1 y.2, r0]))
      (pos_of_lt_sqrt_mul (κ := κ) le_rfl (by linarith only [yu z.1 z.2, r0]))
  have rep : ∀ y ∈ Metric.ball x r, ∃ p : Pt L G u, (p.star H.symm hu).1 = y.1 := by
    intro y hy
    have k : 0 < y.1 u := pos_of_lt_sqrt_mul (κ := κ) le_rfl (by linarith only [yu y hy, r0])
    obtain ⟨p, hp⟩ := Pt.exists_star hu H hκ ⟨y.1, Sph.mem_star k⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  have near : ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, dist y z < 2 * r := by
    intro y hy z hz
    rw [Metric.mem_ball'] at hy hz
    have k := dist_triangle_left y z x
    linarith only [k, hy, hz]
  -- the inequality for points of the ball
  have claim : ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r, ∀ s ∈ Set.Icc 0 (dist y z),
      ∃ p ∈ Metric.ball x r, dist y p = s ∧ dist p z = dist y z - s ∧ ∀ v ∈ Metric.ball x r,
        sin (dist y z - s) * cos (dist y v) + sin s * cos (dist z v) ≤
          sin (dist y z) * cos (dist p v) := by
    intro y hy z hz s hs
    obtain ⟨s0, s1⟩ := hs
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist y z) with l0 | l0
    · have s2 : s = 0 := by linarith only [l0, s0, s1]
      refine ⟨y, hy, by rw [dist_self, s2], by rw [s2, sub_zero], fun v _ => ?_⟩
      rw [← l0, s2, sub_zero, sin_zero]
      simp
    obtain ⟨P, hP⟩ := rep y hy
    obtain ⟨Q, hQ⟩ := rep z hz
    have y4 : 4 * r < √κ * y.1 u := by linarith only [yu y hy, r0]
    have z4 : 4 * r < √κ * z.1 u := by linarith only [yu z hz, r0]
    have l2 := near y hy z hz
    have e1 : dist y z = P.ang Q :=
      dist_eq_ang H hκ hu hd he hP hQ rπ y4 (Or.inl (by linarith only [l2, r0]))
    have l3 : dist y z < π := by linarith only [l2, rπ, r0]
    obtain ⟨w, w1, w2, w3⟩ := Pt.exists_between sph P Q l0 l3 (by rw [e1, Pt.cos_ang]) s0 s1
    have a1 : P.ang w = s := by
      unfold Pt.ang
      rw [w1, arccos_cos s0 (by linarith only [s1, l3])]
    have a2 : w.ang Q = dist y z - s := by
      unfold Pt.ang
      rw [w2, arccos_cos (by linarith only [s1]) (by linarith only [s0, l3])]
    have a1' : P.ang w < 4 * r := by linarith only [a1, s1, l2, r0]
    obtain ⟨p, hp⟩ := exists_sph H hκ hu hd hP y4 a1'
    have d1 : dist y p = s := (dist_eq_ang H hκ hu hd he hP hp rπ y4 (Or.inr a1')).trans a1
    have p4 : 4 * r < √κ * p.1 u := by
      have k := Sph.coord_dist H hκ he (y := y) (z := p) (by linarith only [d1, s1, l3]) u
      linarith only [k, yu y hy, d1, s1, l2, r0]
    have d2 : dist p z = dist y z - s :=
      (dist_eq_ang H hκ hu hd he hp hQ rπ p4 (Or.inr (by linarith only [a2, s0, l2, r0]))).trans a2
    have ineq : ∀ v ∈ Metric.ball x r, sin (dist y z - s) * cos (dist y v) +
        sin s * cos (dist z v) ≤ sin (dist y z) * cos (dist p v) := by
      intro v hv
      obtain ⟨V, hV⟩ := rep v hv
      have n1 := near y hy v hv
      have n2 := near z hz v hv
      have n3 : dist p v < 4 * r := by
        have k := dist_triangle p y v
        rw [dist_comm p y, d1] at k
        linarith only [k, s1, l2, n1]
      rw [dist_eq_ang H hκ hu hd he hP hV rπ y4 (Or.inl (by linarith only [n1, r0])),
        dist_eq_ang H hκ hu hd he hQ hV rπ z4 (Or.inl (by linarith only [n2, r0])),
        dist_eq_ang H hκ hu hd he hp hV rπ p4 (Or.inl n3), Pt.cos_ang, Pt.cos_ang, Pt.cos_ang]
      exact w3 V
    refine ⟨p, ?_, d1, d2, ineq⟩
    have hy' := Metric.mem_ball.1 hy
    have hz' := Metric.mem_ball.1 hz
    have r3 : r ≤ π / 2 := by linarith only [rπ, r0]
    exact Metric.mem_ball.2 (lt_of_spherical_ineq l0 l3 s0 s1 r3 dist_nonneg hy' dist_nonneg hz'
      (he.le_pi p x) (ineq x (Metric.mem_ball_self r0)))
  refine IsSpherical.of_points (fun y z => he.le_pi y.1 z.1) fun y z _ s hs => ?_
  obtain ⟨p, hp, d1, d2, d3⟩ := claim y.1 y.2 z.1 z.2 s hs
  exact ⟨⟨p, hp⟩, d1, d2, fun v => d3 v.1 v.2⟩

/-- **PART M3** follows from PART M2: if the links of the vertices are CAT(1), then `L` is locally
CAT(1). -/
theorem linkCondition (h2 : LinkMetricExists) : LinkCondition := by
  intro U _ _ L G hG hL d hd x
  obtain ⟨κ, hκ, M, hM, ev⟩ := hG.exists_good
  exact ⟨ballRadius U κ M, ballRadius_pos hκ hM,
    isSpherical_ball h2 (ev.self_of_nhds hG.symm) hκ hM hL d hd x⟩

end SmoothCAT
