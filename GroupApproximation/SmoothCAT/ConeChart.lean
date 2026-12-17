import GroupApproximation.SmoothCAT.ChainMetric

/-!
# A metric of lengths near a point is a cone

Let `P` be a space with cells and the metric of lengths. Near a point `c` each cell is a cone with apex
`c`, and the directions at `c` form a space `L` with cells, the link. Then the metric of lengths of `P`
is, near `c`, the cone metric over the metric of lengths of `L`.

This is proved for all laws of cosines at the same time. `D a b θ` is the third side of a triangle with
the sides `a, b` and the angle `θ` between them; `IsLaw D ρ₀` lists what is needed for sides less
than `ρ₀`. The hyperbolic law is in `HypLaw.lean`.

* `IsConeChart`: the relation between the cells of `P` near `c` and the cells of `L`.
* `IsConeChart.dist_eq`: `dist u v = D (r u) (r v) (dist (dir u) (dir v))` near `c`.
-/

open Filter
open scoped Topology

namespace SmoothCAT

/-- What `IsChainMetric` and `IsCutChainMetric` have in common: distances less than `π` are infima of
lengths of chains. -/
structure IsNearChainMetric {P : Type*} (d : MetricSpace P) (cell : P → P → Prop)
    (len : P → P → ℝ) : Prop where
  le : ∀ x y, cell x y → dist x y ≤ len x y
  chain : ∀ x y, dist x y < Real.pi → ∀ a > dist x y, ∃ b < a, Chain cell len x y b

theorem IsChainMetric.isNear {P : Type*} {d : MetricSpace P} {cell : P → P → Prop}
    {len : P → P → ℝ} (h : IsChainMetric d cell len) : IsNearChainMetric d cell len :=
  ⟨h.le, fun x y _ => h.chain x y⟩

theorem IsCutChainMetric.isNear {P : Type*} {d : MetricSpace P} {cell : P → P → Prop}
    {len : P → P → ℝ} (h : IsCutChainMetric d cell len) : IsNearChainMetric d cell len :=
  ⟨h.le, h.chain⟩

theorem Chain.nonneg {P : Type*} {cell : P → P → Prop} {len : P → P → ℝ} (h : ∀ x y, 0 ≤ len x y)
    {x y : P} {a : ℝ} (k : Chain cell len x y a) : 0 ≤ a := by
  induction k with
  | nil x => exact le_rfl
  | cons _ _ ih => exact add_nonneg (h _ _) ih

/-! ### Laws of cosines -/

/-- `D a b θ` behaves like the third side of a triangle with sides `a, b < ρ₀` and angle `θ`. -/
structure IsLaw (D : ℝ → ℝ → ℝ → ℝ) (ρ₀ : ℝ) : Prop where
  mono : ∀ a b, 0 ≤ a → a < ρ₀ → 0 ≤ b → b < ρ₀ → ∀ θ θ', 0 ≤ θ → θ ≤ θ' → θ' ≤ Real.pi →
    D a b θ ≤ D a b θ'
  tri : ∀ a b c, 0 ≤ a → a < ρ₀ → 0 ≤ b → b < ρ₀ → 0 ≤ c → c < ρ₀ → ∀ α β, 0 ≤ α → α ≤ Real.pi →
    0 ≤ β → β ≤ Real.pi → D a c (min Real.pi (α + β)) ≤ D a b α + D b c β
  /-- The third side is cut by a ray between the two other sides. -/
  cut : ∀ a b, 0 < a → a < ρ₀ → 0 < b → b < ρ₀ → ∀ α β, 0 ≤ α → 0 ≤ β → α + β < Real.pi →
    ∃ t, 0 < t ∧ t ≤ max a b ∧ D a t α + D t b β = D a b (α + β)
  cont : ∀ a b, 0 ≤ a → a < ρ₀ → 0 ≤ b → b < ρ₀ → Continuous (D a b)
  left : ∀ b θ, 0 ≤ b → b < ρ₀ → D 0 b θ = b
  right : ∀ a θ, 0 ≤ a → a < ρ₀ → D a 0 θ = a
  pi : ∀ a b, 0 ≤ a → a < ρ₀ → 0 ≤ b → b < ρ₀ → D a b Real.pi = a + b
  diag : ∀ a, 0 ≤ a → a < ρ₀ → D a a 0 = 0

/-! ### Charts -/

/-- `N` is a neighbourhood of `c` in which the cells of `P` are cones over the cells of `L`. The point
`u` has the distance `r u` from the apex `c` and the direction `dir u`. -/
structure IsConeChart {P L : Type*} [dP : MetricSpace P] [dL : MetricSpace L] (cell : P → P → Prop)
    (len : P → P → ℝ) (cellL : L → L → Prop) (lenL : L → L → ℝ) (D : ℝ → ℝ → ℝ → ℝ) (ρ₀ : ℝ)
    (N : Set P) (c : P) (r : P → ℝ) (dir : P → L) : Prop where
  near : IsNearChainMetric dP cell len
  nearL : IsNearChainMetric dL cellL lenL
  le_pi : ∀ ξ η : L, dist ξ η ≤ Real.pi
  law : IsLaw D ρ₀
  reflL : ∀ ξ, cellL ξ ξ ∧ lenL ξ ξ = 0
  lenL_mem : ∀ ξ η, 0 ≤ lenL ξ η ∧ lenL ξ η ≤ Real.pi
  apex : c ∈ N ∧ r c = 0
  rad : ∀ u ∈ N, 0 ≤ r u ∧ r u < ρ₀
  star : ∀ u ∈ N, cell c u ∧ len c u = r u
  /-- The law of cosines in the cells. -/
  len_eq : ∀ u ∈ N, ∀ v ∈ N, cell u v → len u v = D (r u) (r v) (lenL (dir u) (dir v)) ∧
    (r u ≠ 0 → r v ≠ 0 → cellL (dir u) (dir v))
  cell_of : ∀ u ∈ N, ∀ v ∈ N, r u ≠ 0 → r v ≠ 0 → cellL (dir u) (dir v) → cell u v
  point : ∀ ξ t, 0 < t → t < ρ₀ → ∃ w ∈ N, r w = t ∧ dir w = ξ

namespace IsConeChart

variable {P L : Type*} [dP : MetricSpace P] [dL : MetricSpace L] {cell : P → P → Prop}
  {len : P → P → ℝ} {cellL : L → L → Prop} {lenL : L → L → ℝ} {D : ℝ → ℝ → ℝ → ℝ} {ρ₀ : ℝ}
  {N : Set P} {c : P} {r : P → ℝ} {dir : P → L}

theorem dist_apex_le (h : IsConeChart cell len cellL lenL D ρ₀ N c r dir) {u : P} (hu : u ∈ N) :
    dist c u ≤ r u := by
  obtain ⟨h1, h2⟩ := h.star u hu
  exact (h.near.le _ _ h1).trans_eq h2

/-- A chain in the link gives a path in `P`. -/
theorem dist_le_of_chain (h : IsConeChart cell len cellL lenL D ρ₀ N c r dir) {ξ η : L} {b : ℝ}
    (k : Chain cellL lenL ξ η b) : ∀ u ∈ N, ∀ v ∈ N, 0 < r u → 0 < r v → dir u = ξ → dir v = η →
      b < Real.pi → dist u v ≤ D (r u) (r v) b := by
  induction k with
  | nil ξ =>
    intro u hu v hv u0 v0 e1 e2 _
    have c1 : cell u v := h.cell_of u hu v hv u0.ne' v0.ne' (by
      rw [e1, e2]
      exact (h.reflL ξ).1)
    refine (h.near.le _ _ c1).trans_eq ?_
    rw [(h.len_eq u hu v hv c1).1, e1, e2, (h.reflL ξ).2]
  | @cons ξ ξ' η b h1 k1 ih =>
    intro u hu v hv u0 v0 e1 e2 hb
    have b0 : 0 ≤ b := Chain.nonneg (fun ξ η => (h.lenL_mem ξ η).1) k1
    have l0 := (h.lenL_mem ξ ξ').1
    obtain ⟨-, u1⟩ := h.rad u hu
    obtain ⟨-, v1⟩ := h.rad v hv
    obtain ⟨t, t0, t1, t2⟩ := h.law.cut (r u) (r v) u0 u1 v0 v1 _ _ l0 b0 hb
    obtain ⟨w, hw, w1, w2⟩ := h.point ξ' t t0 (t1.trans_lt (max_lt u1 v1))
    have w0 : 0 < r w := by
      rw [w1]
      exact t0
    have c1 : cell u w := h.cell_of u hu w hw u0.ne' w0.ne' (by
      rw [e1, w2]
      exact h1)
    have d1 : dist u w ≤ D (r u) t (lenL ξ ξ') := by
      refine (h.near.le _ _ c1).trans_eq ?_
      rw [(h.len_eq u hu w hw c1).1, e1, w1, w2]
    have d2 := ih w hw v hv w0 v0 w2 e2 (by linarith)
    rw [w1] at d2
    rw [← t2]
    exact (dist_triangle u w v).trans (add_le_add d1 d2)

theorem dist_le (h : IsConeChart cell len cellL lenL D ρ₀ N c r dir) {u v : P} (hu : u ∈ N)
    (hv : v ∈ N) : dist u v ≤ D (r u) (r v) (dist (dir u) (dir v)) := by
  obtain ⟨u0, u1⟩ := h.rad u hu
  obtain ⟨v0, v1⟩ := h.rad v hv
  have tr : dist u v ≤ r u + r v := by
    refine (dist_triangle u c v).trans (add_le_add ?_ (h.dist_apex_le hv))
    rw [dist_comm]
    exact h.dist_apex_le hu
  rcases u0.eq_or_lt with hu0 | hu0
  · rw [← hu0, h.law.left _ _ v0 v1]
    rwa [← hu0, zero_add] at tr
  rcases v0.eq_or_lt with hv0 | hv0
  · rw [← hv0, h.law.right _ _ u0 u1]
    rwa [← hv0, add_zero] at tr
  rcases (h.le_pi (dir u) (dir v)).eq_or_lt with e | lt
  · rw [e, h.law.pi _ _ u0 u1 v0 v1]
    exact tr
  · have lim : Tendsto (D (r u) (r v)) (𝓝[>] (dist (dir u) (dir v)))
        (𝓝 (D (r u) (r v) (dist (dir u) (dir v)))) :=
      ((h.law.cont _ _ u0 u1 v0 v1).tendsto _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT lt] with a ha
    obtain ⟨b, hb, k⟩ := h.nearL.chain _ _ lt a ha.1
    exact (h.dist_le_of_chain k u hu v hv hu0 hv0 rfl rfl (hb.trans ha.2)).trans
      (h.law.mono _ _ u0 u1 v0 v1 _ _ (Chain.nonneg (fun ξ η => (h.lenL_mem ξ η).1) k) hb.le
        ha.2.le)

/-- A chain in `P` near `c` is at least as long as the third side. -/
theorem le_of_chain (h : IsConeChart cell len cellL lenL D ρ₀ N c r dir) {R : ℝ}
    (hR : Metric.ball c R ⊆ N) {u v : P} {a : ℝ} (k : Chain cell len u v a) :
    dist c u + a < R → D (r u) (r v) (dist (dir u) (dir v)) ≤ a ∧ 0 ≤ a := by
  have mem : ∀ w, dist c w < R → w ∈ N := fun w hw => hR (by rwa [Metric.mem_ball, dist_comm])
  induction k with
  | nil u =>
    intro lt
    rw [add_zero] at lt
    obtain ⟨u0, u1⟩ := h.rad u (mem u lt)
    rw [dist_self, h.law.diag _ u0 u1]
    exact ⟨le_rfl, le_rfl⟩
  | @cons u w v a c1 k1 ih =>
    intro lt
    have n1 := h.near.le _ _ c1
    have n2 : 0 ≤ len u w := dist_nonneg.trans n1
    have n3 : dist c w ≤ dist c u + len u w := (dist_triangle c u w).trans (add_le_add le_rfl n1)
    obtain ⟨i1, i2⟩ := ih (by linarith)
    refine ⟨?_, add_nonneg n2 i2⟩
    have hu := mem u (by linarith)
    have hw := mem w (by linarith)
    have hv : v ∈ N := by
      have g : ∀ {x y : P} {b : ℝ}, Chain cell len x y b → dist x y ≤ b := by
        intro x y b q
        induction q with
        | nil x => exact (dist_self x).le
        | cons q1 _ iq => exact (dist_triangle _ _ _).trans (add_le_add (h.near.le _ _ q1) iq)
      exact mem v (by linarith [dist_triangle c w v, g k1])
    obtain ⟨u0, u1⟩ := h.rad u hu
    obtain ⟨w0, w1⟩ := h.rad w hw
    obtain ⟨v0, v1⟩ := h.rad v hv
    obtain ⟨e1, e2⟩ := h.len_eq u hu w hw c1
    obtain ⟨l0, l1⟩ := h.lenL_mem (dir u) (dir w)
    have p0 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    -- it is enough to find an angle that is large enough
    have fin : ∀ α, 0 ≤ α → α ≤ Real.pi → len u w = D (r u) (r w) α →
        dist (dir u) (dir v) ≤ α + dist (dir w) (dir v) →
          D (r u) (r v) (dist (dir u) (dir v)) ≤ len u w + a := by
      intro α a0 a1 e le
      have t1 := h.law.tri _ _ _ u0 u1 w0 w1 v0 v1 α _ a0 a1 dist_nonneg (h.le_pi (dir w) (dir v))
      have t2 := h.law.mono _ _ u0 u1 v0 v1 (dist (dir u) (dir v))
        (min Real.pi (α + dist (dir w) (dir v))) dist_nonneg (le_min (h.le_pi _ _) le)
        (min_le_left _ _)
      rw [e]
      linarith
    by_cases w2 : r w = 0
    · refine fin Real.pi p0 le_rfl ?_ ?_
      · rw [e1, w2, h.law.right _ _ u0 u1, h.law.right _ _ u0 u1]
      · exact (h.le_pi _ _).trans (le_add_of_nonneg_right dist_nonneg)
    by_cases u2 : r u = 0
    · refine fin Real.pi p0 le_rfl ?_ ?_
      · rw [e1, u2, h.law.left _ _ w0 w1, h.law.left _ _ w0 w1]
      · exact (h.le_pi _ _).trans (le_add_of_nonneg_right dist_nonneg)
    · refine fin _ l0 l1 e1 ?_
      exact (dist_triangle _ (dir w) _).trans (add_le_add (h.nearL.le _ _ (e2 u2 w2)) le_rfl)

/-- **Near the apex the metric of lengths is the cone metric over the link.** -/
theorem dist_eq (h : IsConeChart cell len cellL lenL D ρ₀ N c r dir) {R : ℝ} (hR0 : R ≤ 1)
    (hR : Metric.ball c R ⊆ N) {u v : P} (hu : dist c u < R / 3) (hv : dist c v < R / 3) :
    dist u v = D (r u) (r v) (dist (dir u) (dir v)) := by
  have hc := dist_nonneg (x := c) (y := u)
  have mem : ∀ w, dist c w < R / 3 → w ∈ N := fun w hw => hR (by
    rw [Metric.mem_ball, dist_comm]
    linarith)
  refine le_antisymm (h.dist_le (mem u hu) (mem v hv)) (le_of_forall_gt_imp_ge_of_dense ?_)
  intro a ha
  have uv : dist u v < 2 * (R / 3) := by
    have t := dist_triangle u c v
    rw [dist_comm u c] at t
    linarith
  have pi : dist u v < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨b, hb, k⟩ := h.near.chain u v pi (min a (2 * (R / 3))) (lt_min ha uv)
  have b1 := hb.trans_le (min_le_right _ _)
  exact (h.le_of_chain hR k (by linarith)).1.trans (hb.le.trans (min_le_left _ _))

theorem dist_apex (h : IsConeChart cell len cellL lenL D ρ₀ N c r dir) {R : ℝ} (hR0 : R ≤ 1)
    (hR : Metric.ball c R ⊆ N) {u : P} (hu : dist c u < R / 3) : dist c u = r u := by
  have hc := dist_nonneg (x := c) (y := u)
  have mem : u ∈ N := hR (by
    rw [Metric.mem_ball, dist_comm]
    linarith)
  obtain ⟨u0, u1⟩ := h.rad u mem
  rw [h.dist_eq hR0 hR (by rw [dist_self]; linarith) hu, h.apex.2, h.law.left _ _ u0 u1]

end IsConeChart

end SmoothCAT
