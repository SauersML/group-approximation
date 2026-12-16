import GroupApproximation.SmoothCAT.ChainMetric

/-!
# Near a cone point the metric of lengths is the metric of a cone

Let `P` be a space with cells and the metric of lengths. Suppose that near a point `o` every point
`p` has a distance `r p` from `o` and a direction `dir p` in a space `Q`, which is also a space with
cells and the metric of lengths, and that in each cell the distance of two points `p` and `q` is
given by a formula `D (r p) (r q) θ`, where `θ` is the distance of the two directions in a cell of
`Q`. Then the same formula holds for the metrics of lengths on `P` and `Q`, for all points near `o`
(`IsConePoint.dist_eq`).

* `IsConeDist D R` collects what is needed of the formula. `D r₁ r₂ θ` stands for the distance of
  two points in a plane, at the distances `r₁` and `r₂` from a fixed point, that are seen from there
  under the angle `θ`.
* `isConeDist_sphCone`: the formula of the unit sphere has these properties.
-/

open Real Set
open scoped Topology

namespace SmoothCAT

/-! ### The formula -/

/-- The properties of the distance `D r₁ r₂ θ` of two points of a plane that have the distances `r₁`
and `r₂` from a fixed point and are seen from there under the angle `θ`. -/
structure IsConeDist (D : ℝ → ℝ → ℝ → ℝ) (R : ℝ) : Prop where
  left : ∀ r ∈ Ico 0 R, ∀ θ, D 0 r θ = r
  right : ∀ r ∈ Ico 0 R, ∀ θ, D r 0 θ = r
  self : ∀ r ∈ Ico 0 R, D r r 0 = 0
  opposite : ∀ r₁ ∈ Ico 0 R, ∀ r₂ ∈ Ico 0 R, D r₁ r₂ π = r₁ + r₂
  continuous : ∀ r₁ r₂, Continuous (D r₁ r₂)
  triangle : ∀ r₁ ∈ Ico 0 R, ∀ r₂ ∈ Ico 0 R, ∀ r₃ ∈ Ico 0 R, ∀ α ∈ Icc 0 π, ∀ β ∈ Icc 0 π,
    ∀ γ ∈ Icc 0 π, γ ≤ α + β → D r₁ r₃ γ ≤ D r₁ r₂ α + D r₂ r₃ β
  /-- The segment between two points crosses every ray between them. -/
  cross : ∀ r₁ ∈ Ioo 0 R, ∀ r₃ ∈ Ioo 0 R, ∀ α β, 0 ≤ α → 0 ≤ β → α + β < π →
    ∃ r₂ ∈ Ioo 0 R, D r₁ r₂ α + D r₂ r₃ β ≤ D r₁ r₃ (α + β)

theorem IsConeDist.mono {D : ℝ → ℝ → ℝ → ℝ} {R : ℝ} (h : IsConeDist D R) {r₁ r₃ α γ : ℝ}
    (h₁ : r₁ ∈ Ico 0 R) (h₃ : r₃ ∈ Ico 0 R) (hγ : 0 ≤ γ) (hγα : γ ≤ α) (hα : α ≤ π) :
    D r₁ r₃ γ ≤ D r₁ r₃ α := by
  have k := h.triangle r₁ h₁ r₁ h₁ r₃ h₃ 0 ⟨le_rfl, pi_pos.le⟩ α ⟨hγ.trans hγα, hα⟩ γ
    ⟨hγ, hγα.trans hα⟩ (by rw [zero_add]; exact hγα)
  rwa [h.self r₁ h₁, zero_add] at k

/-! ### Cone points -/

section ConePoint

variable {P Q : Type*} [MetricSpace P] [dQ : MetricSpace Q]

/-- `o` is a cone point: on a set `N` around `o` there are the distance `r p` from `o` and the
direction `dir p`, and in the cells they determine the distance of two points by the formula `D`. -/
structure IsConePoint (cell : P → P → Prop) (len : P → P → ℝ) (cellQ : Q → Q → Prop)
    (lenQ : Q → Q → ℝ) (D : ℝ → ℝ → ℝ → ℝ) (R : ℝ) (o : P) (N : Set P) (r : P → ℝ)
    (dir : P → Q) : Prop where
  symm : ∀ p q, cell p q → cell q p
  len_symm : ∀ p q, len p q = len q p
  nhds : ∃ ρ > 0, Metric.ball o ρ ⊆ N
  apex : r o = 0
  range : ∀ p ∈ N, r p ∈ Ico 0 R
  eq_apex : ∀ p ∈ N, r p = 0 → p = o
  cell_apex : ∀ p ∈ N, cell p o ∧ len p o = r p
  inner : ∀ p ∈ N, ∀ q ∈ N, 0 < r p → 0 < r q → cell p q →
    cellQ (dir p) (dir q) ∧ len p q = D (r p) (r q) (lenQ (dir p) (dir q))
  outer : ∀ p ∈ N, ∀ q ∈ N, 0 < r p → 0 < r q → cellQ (dir p) (dir q) → cell p q
  point : ∀ ξ, ∀ t ∈ Ioo 0 R, ∃ w ∈ N, r w = t ∧ dir w = ξ
  /-- The cells of `Q`. -/
  cellQ_self : ∀ ξ, cellQ ξ ξ ∧ lenQ ξ ξ = 0
  lenQ_le : ∀ ξ η, lenQ ξ η ≤ π

variable {cell : P → P → Prop} {len : P → P → ℝ} {cellQ : Q → Q → Prop} {lenQ : Q → Q → ℝ}
  {D : ℝ → ℝ → ℝ → ℝ} {R : ℝ} {o : P} {N : Set P} {r : P → ℝ} {dir : P → Q}

theorem Chain.dist_le (hle : ∀ x y, cell x y → dist x y ≤ len x y) {x y : P} {a : ℝ}
    (k : Chain cell len x y a) : dist x y ≤ a := by
  induction k with
  | nil x => exact (dist_self x).le
  | cons h1 _ ih => exact (dist_triangle _ _ _).trans (add_le_add (hle _ _ h1) ih)

/-- A chain near `o` is at least as long as the formula says. -/
theorem IsConePoint.le_chain (h : IsConePoint cell len cellQ lenQ D R o N r dir)
    (hD : IsConeDist D R) (hle : ∀ x y, cell x y → dist x y ≤ len x y)
    (hQ : ∀ ξ η, cellQ ξ η → dist ξ η ≤ lenQ ξ η) (hQ' : ∀ ξ η : Q, dist ξ η ≤ π) {ρ : ℝ}
    (hρ : Metric.ball o ρ ⊆ N) {x y : P} {b : ℝ} (k : Chain cell len x y b) :
    dist x o + b < ρ → D (r x) (r y) (dist (dir x) (dir y)) ≤ b := by
  induction k with
  | nil x =>
    intro hx
    rw [add_zero] at hx
    rw [dist_self, hD.self _ (h.range x (hρ hx))]
  | @cons x m y a h1 h2 ih =>
    intro hx
    have d1 := hle x m h1
    have d2 := h2.dist_le hle
    have d3 := dist_triangle m x o
    have d4 := dist_triangle y m o
    rw [dist_comm m x] at d3
    rw [dist_comm y m] at d4
    have p1 := dist_nonneg (x := x) (y := m)
    have p2 := dist_nonneg (x := m) (y := y)
    have xN : x ∈ N := hρ (by rw [Metric.mem_ball]; linarith)
    have mN : m ∈ N := hρ (by rw [Metric.mem_ball]; linarith)
    have yN : y ∈ N := hρ (by rw [Metric.mem_ball]; linarith)
    have step : D (r x) (r m) (dist (dir x) (dir m)) ≤ len x m := by
      rcases (h.range x xN).1.eq_or_lt with h0 | h0
      · have e := h.eq_apex x xN h0.symm
        rw [← h0, hD.left _ (h.range m mN), e, h.len_symm, (h.cell_apex m mN).2]
      rcases (h.range m mN).1.eq_or_lt with h0' | h0'
      · have e := h.eq_apex m mN h0'.symm
        rw [← h0', hD.right _ (h.range x xN), e, (h.cell_apex x xN).2]
      obtain ⟨c1, c2⟩ := h.inner x xN m mN h0 h0' h1
      rw [c2]
      exact hD.mono (h.range x xN) (h.range m mN) dist_nonneg (hQ _ _ c1) (h.lenQ_le _ _)
    refine (hD.triangle _ (h.range x xN) _ (h.range m mN) _ (h.range y yN) _
      ⟨dist_nonneg, hQ' (dir x) (dir m)⟩ _ ⟨dist_nonneg, hQ' (dir m) (dir y)⟩ _
      ⟨dist_nonneg, hQ' _ _⟩ (dist_triangle _ _ _)).trans ?_
    exact add_le_add step (ih (by linarith))

/-- A chain of directions gives a chain of points, by the segments that cross the rays. -/
theorem IsConePoint.lift (h : IsConePoint cell len cellQ lenQ D R o N r dir)
    (hD : IsConeDist D R) (hle : ∀ x y, cell x y → dist x y ≤ len x y)
    (hQ : ∀ ξ η, cellQ ξ η → dist ξ η ≤ lenQ ξ η) {ξ η : Q} {b : ℝ}
    (k : Chain cellQ lenQ ξ η b) : b < π → ∀ p ∈ N, ∀ q ∈ N, 0 < r p → 0 < r q → dir p = ξ →
      dir q = η → dist p q ≤ D (r p) (r q) b := by
  induction k with
  | nil ξ =>
    intro _ p hp q hq h1 h2 e1 e2
    have c : cell p q := h.outer p hp q hq h1 h2 (by
      rw [e1, e2]
      exact (h.cellQ_self ξ).1)
    have l := (h.inner p hp q hq h1 h2 c).2
    rw [e1, e2, (h.cellQ_self ξ).2] at l
    exact (hle p q c).trans_eq l
  | @cons ξ ζ η a c1 c2 ih =>
    intro hb p hp q hq h1 h2 e1 e2
    have l0 : 0 ≤ lenQ ξ ζ := dist_nonneg.trans (hQ _ _ c1)
    have a0 : 0 ≤ a := dist_nonneg.trans (c2.dist_le hQ)
    obtain ⟨t, ht, k⟩ := hD.cross (r p) ⟨h1, (h.range p hp).2⟩ (r q) ⟨h2, (h.range q hq).2⟩ _ _
      l0 a0 hb
    obtain ⟨w, hw, w1, w2⟩ := h.point ζ t ht
    have w0 : 0 < r w := by
      rw [w1]
      exact ht.1
    have c : cell p w := h.outer p hp w hw h1 w0 (by
      rw [e1, w2]
      exact c1)
    have l := (h.inner p hp w hw h1 w0 c).2
    rw [w1, e1, w2] at l
    have i := ih (by linarith) w hw q hq w0 h2 w2 e2
    rw [w1] at i
    have d := hle p w c
    have d' := dist_triangle p w q
    linarith

/-- The distance is at most the one given by the formula. -/
theorem IsConePoint.dist_le (h : IsConePoint cell len cellQ lenQ D R o N r dir)
    (hD : IsConeDist D R) (hle : ∀ x y, cell x y → dist x y ≤ len x y)
    (hQ : IsCutChainMetric dQ cellQ lenQ) {p q : P} (hp : p ∈ N)
    (hq : q ∈ N) : dist p q ≤ D (r p) (r q) (dist (dir p) (dir q)) := by
  have rp := h.range p hp
  have rq := h.range q hq
  have dp := (hle p o (h.cell_apex p hp).1).trans_eq (h.cell_apex p hp).2
  have dq := (hle q o (h.cell_apex q hq).1).trans_eq (h.cell_apex q hq).2
  have tri := dist_triangle p o q
  rw [dist_comm o q] at tri
  rcases rp.1.eq_or_lt with h0 | h0
  · rw [← h0, hD.left _ rq]
    linarith
  rcases rq.1.eq_or_lt with h0' | h0'
  · rw [← h0', hD.right _ rp]
    linarith
  rcases (hQ.le_pi (dir p) (dir q)).eq_or_lt with hθ | hθ
  · rw [hθ, hD.opposite _ rp _ rq]
    linarith
  by_contra hn
  rw [not_le] at hn
  have o1 : {b : ℝ | D (r p) (r q) b < dist p q} ∈ 𝓝 (dist (dir p) (dir q)) :=
    (isOpen_lt (hD.continuous (r p) (r q)) continuous_const).mem_nhds hn
  have o2 : Iio π ∈ 𝓝 (dist (dir p) (dir q)) := isOpen_Iio.mem_nhds hθ
  obtain ⟨ε, hε, k⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem o1 o2)
  obtain ⟨a, ha⟩ : ∃ a, a = dist (dir p) (dir q) + ε / 2 := ⟨_, rfl⟩
  have ha' : a ∈ Metric.ball (dist (dir p) (dir q)) ε := by
    rw [Metric.mem_ball, Real.dist_eq, ha, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨k1, k2⟩ := k ha'
  have k1' : D (r p) (r q) a < dist p q := k1
  have k2' : a < π := k2
  obtain ⟨b, hb, c⟩ := hQ.chain (dir p) (dir q) hθ a (by linarith)
  have b1 := h.lift hD hle hQ.le c (hb.trans k2') p hp q hq h0 h0' rfl rfl
  have b0 : 0 ≤ b := dist_nonneg.trans (c.dist_le hQ.le)
  have b2 := hD.mono rp rq b0 hb.le k2'.le
  linarith

/-- **Near a cone point the metric of lengths is the metric of a cone.** -/
theorem IsConePoint.dist_eq (h : IsConePoint cell len cellQ lenQ D R o N r dir)
    (hD : IsConeDist D R) (hle : ∀ x y, cell x y → dist x y ≤ len x y) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hch : ∀ x y : P, dist x y < ε₀ → ∀ a > dist x y, ∃ b < a, Chain cell len x y b)
    (hQ : IsCutChainMetric dQ cellQ lenQ) :
    ∃ ε > 0, Metric.ball o ε ⊆ N ∧ ∀ p ∈ Metric.ball o ε, ∀ q ∈ Metric.ball o ε,
      dist p q = D (r p) (r q) (dist (dir p) (dir q)) := by
  obtain ⟨ρ, ρ0, hρ⟩ := h.nhds
  have e1 : min (ρ / 4) (ε₀ / 2) ≤ ρ / 4 := min_le_left _ _
  have e2 : min (ρ / 4) (ε₀ / 2) ≤ ε₀ / 2 := min_le_right _ _
  have e0 : 0 < min (ρ / 4) (ε₀ / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (ρ / 4) (ε₀ / 2) := ⟨_, rfl⟩
  rw [← hε] at e0 e1 e2
  have sub : Metric.ball o ε ⊆ N := (Metric.ball_subset_ball (by linarith)).trans hρ
  refine ⟨ε, e0, sub, fun p hp q hq => le_antisymm (h.dist_le hD hle hQ (sub hp) (sub hq)) ?_⟩
  have hp' := Metric.mem_ball.1 hp
  have hq' := Metric.mem_ball.1 hq
  have d := dist_triangle p o q
  rw [dist_comm o q] at d
  by_contra hn
  rw [not_le] at hn
  obtain ⟨b, hb, c⟩ := hch p q (by linarith)
    (min (D (r p) (r q) (dist (dir p) (dir q))) (ρ / 2)) (lt_min hn (by linarith))
  have b1 := hb.trans_le (min_le_left _ _)
  have b2 := hb.trans_le (min_le_right _ _)
  exact absurd (h.le_chain hD hle hQ.le hQ.le_pi hρ c (by linarith)) (not_le.2 b1)

end ConePoint

/-! ### The formula of the sphere -/

section Sphere

/-- The distance of two points of the unit sphere that have the distances `r₁` and `r₂` from the
pole and are seen from there under the angle `θ`. -/
noncomputable def sphCone (r₁ r₂ θ : ℝ) : ℝ := arccos (cos r₁ * cos r₂ + sin r₁ * sin r₂ * cos θ)

/-- The point of the unit sphere with the distance `r` from the pole and the longitude `φ`. -/
noncomputable def sphVec (r φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos r, sin r * cos φ, sin r * sin φ]

theorem inner_sphVec (r φ r' φ' : ℝ) : inner ℝ (sphVec r φ) (sphVec r' φ') =
    cos r * cos r' + sin r * sin r' * cos (φ' - φ) := by
  rw [cos_sub, PiLp.inner_apply, Fin.sum_univ_three]
  show inner ℝ (cos r) (cos r') + inner ℝ (sin r * cos φ) (sin r' * cos φ') +
    inner ℝ (sin r * sin φ) (sin r' * sin φ') = _
  have e : ∀ a b : ℝ, inner ℝ a b = b * a := fun a b => by simp
  rw [e, e, e]
  ring

theorem norm_sphVec (r φ : ℝ) : ‖sphVec r φ‖ = 1 := by
  have k := real_inner_self_eq_norm_sq (sphVec r φ)
  rw [inner_sphVec, sub_self, cos_zero, mul_one] at k
  have k' : ‖sphVec r φ‖ ^ 2 = 1 := by
    rw [← k]
    linarith [sin_sq_add_cos_sq r]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 k'

theorem angle_sphVec (r φ r' φ' : ℝ) :
    InnerProductGeometry.angle (sphVec r φ) (sphVec r' φ') = sphCone r r' (φ' - φ) := by
  unfold InnerProductGeometry.angle sphCone
  rw [inner_sphVec, norm_sphVec, norm_sphVec, mul_one, div_one]

theorem cos_sphCone (r r' θ : ℝ) :
    cos (sphCone r r' θ) = cos r * cos r' + sin r * sin r' * cos θ := by
  have k := abs_real_inner_le_norm (sphVec r 0) (sphVec r' θ)
  rw [inner_sphVec, norm_sphVec, norm_sphVec, mul_one, sub_zero, abs_le] at k
  exact cos_arccos k.1 k.2

theorem sphCone_mono {r₁ r₂ γ α : ℝ} (h : 0 ≤ sin r₁ * sin r₂) (h0 : 0 ≤ γ) (h1 : γ ≤ α)
    (h2 : α ≤ π) : sphCone r₁ r₂ γ ≤ sphCone r₁ r₂ α := by
  refine arccos_le_arccos ?_
  have k := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi h0 h2 h1) h
  linarith

/-- The segment between two points of the sphere crosses every meridian between them. -/
theorem sphCone_cross {r₁ r₃ α β R : ℝ} (hR : R ≤ π / 2) (h₁ : r₁ ∈ Ioo 0 R) (h₃ : r₃ ∈ Ioo 0 R)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β < π) :
    ∃ r₂ ∈ Ioo 0 R, sphCone r₁ r₂ α + sphCone r₂ r₃ β ≤ sphCone r₁ r₃ (α + β) := by
  have sn : ∀ r ∈ Ioo 0 R, 0 < sin r := fun r hr =>
    sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, pi_pos])
  have cn : ∀ r ∈ Ioo 0 R, 0 < cos r := fun r hr =>
    cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], by linarith [hr.2]⟩
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
  · have a0 : α = 0 := by linarith
    have b0 : β = 0 := by linarith
    refine ⟨r₁, h₁, ?_⟩
    have e : sphCone r₁ r₁ 0 = 0 := by
      unfold sphCone
      rw [cos_zero, mul_one, ← arccos_one]
      exact congrArg arccos (by linarith [sin_sq_add_cos_sq r₁])
    rw [a0, b0, e, zero_add, zero_add]
  obtain ⟨x, hx⟩ : ∃ x, x = sin r₃ * sin β := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = sin r₁ * sin α := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (sn r₃ h₃).le (sin_nonneg_of_nonneg_of_le_pi hβ (by linarith))
  have y0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (sn r₁ h₁).le (sin_nonneg_of_nonneg_of_le_pi hα (by linarith))
  have xy : 0 < x + y := by
    rcases hα.eq_or_lt with ha | ha
    · have : 0 < x := by
        rw [hx]
        exact mul_pos (sn r₃ h₃) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      linarith
    · have : 0 < y := by
        rw [hy]
        exact mul_pos (sn r₁ h₁) (sin_pos_of_pos_of_lt_pi ha (by linarith))
      linarith
  -- the point on the segment, not yet of length 1
  obtain ⟨W, hW⟩ : ∃ W, W = x • sphVec r₁ 0 + y • sphVec r₃ (α + β) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x * cos r₁ + y * cos r₃ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = sin r₁ * sin r₃ * sin (α + β) := ⟨_, rfl⟩
  have v0 : 0 < v := by
    rw [hv]
    exact mul_pos (mul_pos (sn r₁ h₁) (sn r₃ h₃)) (sin_pos_of_pos_of_lt_pi h0 h)
  obtain ⟨m, hm⟩ : ∃ m, m = min (cos r₁) (cos r₃) := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    exact lt_min (cn r₁ h₁) (cn r₃ h₃)
  have um : m * (x + y) ≤ u := by
    have k1 : m ≤ cos r₁ := by
      rw [hm]
      exact min_le_left _ _
    have k2 : m ≤ cos r₃ := by
      rw [hm]
      exact min_le_right _ _
    rw [hu]
    linarith [mul_le_mul_of_nonneg_left k1 x0, mul_le_mul_of_nonneg_left k2 y0]
  have u0 : 0 < u := (mul_pos m0 xy).trans_le um
  have n0' : 0 < u ^ 2 + v ^ 2 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = √(u ^ 2 + v ^ 2) := ⟨_, rfl⟩
  have n0 : 0 < n := by
    rw [hn]
    exact sqrt_pos.2 n0'
  have n2 : n ^ 2 = u ^ 2 + v ^ 2 := by
    rw [hn]
    exact sq_sqrt n0'.le
  have un : u < n := lt_of_pow_lt_pow_left₀ 2 n0.le (by linarith [pow_pos v0 2])
  obtain ⟨t, ht⟩ : ∃ t, t = arccos (u / n) := ⟨_, rfl⟩
  have ct : cos t = u / n := by
    rw [ht]
    exact cos_arccos (by linarith [div_pos u0 n0]) ((div_le_one n0).2 un.le)
  have st : sin t = v / n := by
    rw [ht, sin_arccos]
    have e : 1 - (u / n) ^ 2 = (v / n) ^ 2 := by
      field_simp
      linarith
    rw [e, sqrt_sq (div_nonneg v0.le n0.le)]
  have ct' : n * cos t = u := by
    rw [ct]
    field_simp
  have st' : n * sin t = v := by
    rw [st]
    field_simp
  have eW : W = n • sphVec t α := by
    rw [hW]
    ext i
    have s1 : sin β = sin (α + β) * cos α - cos (α + β) * sin α := by
      have k := sin_sub (α + β) α
      rwa [add_sub_cancel_left] at k
    fin_cases i
    · show x * cos r₁ + y * cos r₃ = n * cos t
      rw [ct', hu]
    · show x * (sin r₁ * cos 0) + y * (sin r₃ * cos (α + β)) = n * (sin t * cos α)
      rw [cos_zero]
      linear_combination (-cos α) * st' - cos α * hv + sin r₁ * hx + sin r₃ * cos (α + β) * hy +
        sin r₁ * sin r₃ * s1
    · show x * (sin r₁ * sin 0) + y * (sin r₃ * sin (α + β)) = n * (sin t * sin α)
      rw [sin_zero]
      linear_combination (-sin α) * st' - sin α * hv + sin r₃ * sin (α + β) * hy
  have nW : ‖W‖ = n := by
    rw [eW, norm_smul, norm_sphVec, mul_one, Real.norm_eq_abs, abs_of_pos n0]
  have nxy : n ≤ x + y := by
    rw [← nW, hW]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, norm_sphVec, norm_sphVec, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg x0, abs_of_nonneg y0, mul_one, mul_one]
  have mt : m ≤ cos t := by
    rw [ct, le_div_iff₀ n0]
    exact (mul_le_mul_of_nonneg_left nxy m0.le).trans um
  have t1 : t ≤ π := by
    rw [ht]
    exact arccos_le_pi _
  have t0 : 0 < t := by
    rw [ht]
    exact arccos_pos.2 ((div_lt_one n0).2 un)
  have tR : t < R := by
    by_contra hge
    rw [not_lt] at hge
    have k1 := cos_lt_cos_of_nonneg_of_le_pi h₁.1.le t1 (h₁.2.trans_le hge)
    have k3 := cos_lt_cos_of_nonneg_of_le_pi h₃.1.le t1 (h₃.2.trans_le hge)
    have k := lt_min k1 k3
    rw [← hm] at k
    linarith
  refine ⟨t, ⟨t0, tR⟩, le_of_eq ?_⟩
  have W0 : W ≠ 0 := by
    intro e
    rw [e, norm_zero] at nW
    exact n0.ne nW
  have key := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
    (x := sphVec r₁ 0) (y := W) (z := sphVec r₃ (α + β)) W0
    (Submodule.mem_span_pair.2 ⟨⟨x, x0⟩, ⟨y, y0⟩, hW.symm⟩)
  rw [eW, InnerProductGeometry.angle_smul_right_of_pos _ _ n0,
    InnerProductGeometry.angle_smul_left_of_pos _ _ n0, angle_sphVec, angle_sphVec, angle_sphVec,
    sub_zero, sub_zero, add_sub_cancel_left] at key
  exact key.symm

/-- The formula of the unit sphere has the properties `IsConeDist`. -/
theorem isConeDist_sphCone {R : ℝ} (hR : R ≤ π / 2) : IsConeDist sphCone R where
  left r hr θ := by
    unfold sphCone
    rw [cos_zero, sin_zero, one_mul, zero_mul, zero_mul, add_zero,
      arccos_cos hr.1 (by linarith [hr.2, pi_pos])]
  right r hr θ := by
    unfold sphCone
    rw [cos_zero, sin_zero, mul_one, mul_zero, zero_mul, add_zero,
      arccos_cos hr.1 (by linarith [hr.2, pi_pos])]
  self r _ := by
    unfold sphCone
    rw [cos_zero, mul_one, ← arccos_one]
    exact congrArg arccos (by linarith [sin_sq_add_cos_sq r])
  opposite r₁ h₁ r₂ h₂ := by
    unfold sphCone
    have e : cos r₁ * cos r₂ + sin r₁ * sin r₂ * cos π = cos (r₁ + r₂) := by
      rw [cos_pi, cos_add]
      ring
    rw [e, arccos_cos (add_nonneg h₁.1 h₂.1) (by linarith [h₁.2, h₂.2])]
  continuous r₁ r₂ := by
    have c : Continuous fun θ : ℝ => cos r₁ * cos r₂ + sin r₁ * sin r₂ * cos θ :=
      continuous_const.add (continuous_const.mul continuous_cos)
    exact continuous_arccos.comp c
  triangle r₁ h₁ r₂ h₂ r₃ h₃ α hα β hβ γ hγ h := by
    have sn : ∀ r ∈ Ico 0 R, 0 ≤ sin r := fun r hr =>
      sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2, pi_pos])
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min β (π - α) := ⟨_, rfl⟩
    have d0 : 0 ≤ δ := by
      rw [hδ]
      exact le_min hβ.1 (sub_nonneg.2 hα.2)
    have d1 : δ ≤ β := by
      rw [hδ]
      exact min_le_left _ _
    have d2 : α + δ ≤ π := by
      have k : δ ≤ π - α := by
        rw [hδ]
        exact min_le_right _ _
      linarith
    have d3 : γ ≤ α + δ := by
      rcases min_choice β (π - α) with e | e
      · rw [hδ, e]
        exact h
      · rw [hδ, e]
        linarith [hγ.2]
    have k := InnerProductGeometry.angle_le_angle_add_angle (sphVec r₁ 0) (sphVec r₂ α)
      (sphVec r₃ (α + δ))
    rw [angle_sphVec, angle_sphVec, angle_sphVec, sub_zero, sub_zero, add_sub_cancel_left] at k
    have m1 := sphCone_mono (mul_nonneg (sn r₁ h₁) (sn r₃ h₃)) hγ.1 d3 d2
    have m2 := sphCone_mono (mul_nonneg (sn r₂ h₂) (sn r₃ h₃)) d0 d1 hβ.2
    linarith
  cross r₁ h₁ r₃ h₃ α β hα hβ h := sphCone_cross hR h₁ h₃ hα hβ h

end Sphere

end SmoothCAT
