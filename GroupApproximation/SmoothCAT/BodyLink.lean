import GroupApproximation.SmoothCAT.Spherical
import GroupApproximation.SmoothCAT.CornerChart
import GroupApproximation.SmoothCAT.Boost

/-!
# The link condition for the closed manifold

`bodyLinkCondition`: if the links of the corners of `body K X` are CAT(1), then its metric is locally
CAT(-1) (`BodyLinkCondition`, part M8). The proof has three steps.

* A small ball at a corner is the hyperbolic cone over the link (`isConeChart_corner`), so it is CAT(-1)
  by the theorem of Berestovskii (`IsHyperbolic.of_cone`).
* Each point `x` lies in an open cell that has a corner `c` such that the segment from `c` to `x` lies in
  this open cell. So there is a point `y` of the same open cell near `c`, and small balls around `y` are
  CAT(-1).
* A boost maps a neighbourhood of `x` to a neighbourhood of `y`.
-/

open scoped Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### General facts -/

theorem IsHyperbolic.of_subsingleton {X : Type*} [MetricSpace X] (h : ∀ x y : X, x = y) :
    IsHyperbolic X where
  geodesic x y := by
    refine ⟨fun _ => x, rfl, h _ _, fun s hs t ht => ?_⟩
    have e : dist x y = 0 := by rw [h x y, dist_self]
    rw [e] at hs ht
    rw [dist_self, le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, sub_self, abs_zero]
  stewart x y p z _ := by
    rw [h y x, h p x, h z x, dist_self, Real.sinh_zero]
    linarith

/-- A ball inside a CAT(-1) ball is CAT(-1). -/
theorem IsHyperbolic.ball_of_subset {P : Type*} [MetricSpace P] {c y : P} {R r : ℝ}
    (h : IsHyperbolic (Metric.ball c R)) (hy : y ∈ Metric.ball c R)
    (hs : Metric.ball y r ⊆ Metric.ball c R) : IsHyperbolic (Metric.ball y r) :=
  (h.ball ⟨y, hy⟩ r).of_surjective (fun u => ⟨⟨u.1, hs u.2⟩, u.2⟩) (fun _ _ => rfl)
    fun u => ⟨⟨u.1.1, u.2⟩, rfl⟩

/-- A small ball at the apex of a hyperbolic cone chart over a CAT(1) space is CAT(-1). -/
theorem IsConeChart.isHyperbolic_ball {P L : Type*} [MetricSpace P] [MetricSpace L]
    {cell : P → P → Prop} {len : P → P → ℝ} {cellL : L → L → Prop} {lenL : L → L → ℝ} {ρ₀ : ℝ}
    {N : Set P} {c : P} {r : P → ℝ} {dir : P → L}
    (h : IsConeChart cell len cellL lenL hypLaw ρ₀ N c r dir) (hL : IsSpherical L) {R : ℝ}
    (R0 : 0 < R) (R1 : R ≤ 1) (hR : Metric.ball c R ⊆ N) :
    IsHyperbolic (Metric.ball c (R / 3)) := by
  have b : ∀ u : Metric.ball c (R / 3), dist c u.1 < R / 3 := fun u => by
    rw [dist_comm]
    exact u.2
  have mem : ∀ u : Metric.ball c (R / 3), u.1 ∈ N := fun u => hR (by
    rw [Metric.mem_ball, dist_comm]
    linarith [b u])
  refine IsHyperbolic.of_cone hL (fun u => r u.1) (fun u => dir u.1) (fun u => (h.rad _ (mem u)).1)
    (fun u v => ?_) (fun u t t0 t1 ξ => ?_)
  · show Real.cosh (dist u.1 v.1) = _
    rw [h.dist_eq R1 hR (b u) (b v), cosh_hypLaw (h.rad _ (mem u)).1 (h.rad _ (mem v)).1]
    rfl
  · rcases t0.eq_or_lt with h0 | h0
    · refine ⟨⟨c, Metric.mem_ball_self (by linarith)⟩, h.apex.2.trans h0, fun k => ?_⟩
      exact absurd h0.symm k
    · obtain ⟨w, hw, w1, w2⟩ := h.point ξ t h0 (t1.trans_lt (h.rad _ (mem u)).2)
      refine ⟨⟨w, ?_⟩, w1, fun _ => w2⟩
      have k := h.dist_apex_le hw
      have k' := h.dist_apex R1 hR (b u)
      rw [Metric.mem_ball, dist_comm]
      have t1' : t ≤ r u.1 := t1
      linarith [b u]

/-! ### The metric and the old metric -/

section Body

variable {V W : Type*} [Fintype V] [Fintype W] {K : Cx V} {X : V → Cx W} {z : ℝ}

/-- The distance in the surrounding space is at most a multiple of the length of a chain. -/
theorem exists_mul_dist_le_chain (hz : 0 < z) : ∃ k > 0, ∀ (x y : body K X) (a : ℝ),
    Chain bodyCell (bodyLen z) x y a → k * dist x.1 y.1 ≤ a := by
  obtain ⟨k, hk, l⟩ := (isCellular_body (K := K) (X := X) hz).lower
  exact ⟨k, hk, fun x y a q => Chain.lower hk l q⟩

/-- The length of a cell is at most a multiple of the distance in the surrounding space. -/
theorem exists_bodyLen_le (hz : 0 < z) : ∃ C > 0, ∀ x y : body K X,
    bodyCell x y → bodyLen z x y ≤ C * dist x.1 y.1 := by
  obtain ⟨C, hC, l⟩ := (isCellular_body (K := K) (X := X) hz).upper
  exact ⟨C, hC, l⟩

/-- The distance in the surrounding space, written `dist x.1 y.1` so that it is not confused with the one of `d`,
is at most a multiple of the new distance. -/
theorem exists_mul_dist_le (hz : 0 < z) (d : MetricSpace (body K X)) (hd : IsBodyMetric K X z d) :
    ∃ k > 0, ∀ x y : body K X, k * dist x.1 y.1 ≤ @dist _ d.toDist x y := by
  obtain ⟨k, hk, l⟩ := exists_mul_dist_le_chain (K := K) (X := X) hz
  refine ⟨k, hk, fun x y => le_of_forall_gt_imp_ge_of_dense fun a ha => ?_⟩
  obtain ⟨b, hb, q⟩ := hd.chain x y a ha
  exact (l x y b q).trans hb.le

variable [DecidableEq V] [DecidableEq W] {v : V} {e : W → ℝ}

/-- Points near the corner in the old metric are in the domain of the chart. -/
theorem mem_cornerNhd {c : body K X} (hc : c.1 = cornerPt v e) {p : body K X} (h' : dist c.1 p.1 < 1) :
    p ∈ cornerNhd K X v e := by
  have h : dist c p < 1 := h'
  obtain ⟨h1, h2⟩ := abs_coord_le c p
  refine ⟨?_, fun j => ?_⟩
  · have k := h1 v
    have k1 : c.1.1 v = 1 := by
      rw [hc]
      exact Pi.single_eq_same v 1
    rw [k1] at k
    have k2 := (abs_le.1 k).2
    linarith
  · have k := h2 j
    have k1 : c.1.2 j = e j := by rw [hc]; rfl
    rw [k1, abs_sub_comm] at k
    linarith

/-- A small ball at a corner is CAT(-1). -/
theorem corner_isHyperbolic (h2 : LinkMetricExists) {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {K : Cx V} {X : V → Cx W} {v : V} {e : W → ℝ} (hz : 0 < z)
    (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X} (hc : c.1 = cornerPt v e)
    (hL : LinkIsSpherical (vertexLink K X v) (linkGram z)) (d : MetricSpace (body K X))
    (hd : IsBodyMetric K X z d) (ne : Nonempty (Sph (vertexLink K X v) (linkGram z))) :
    ∃ R > 0, @IsHyperbolic (@Metric.ball _ d.toPseudoMetricSpace c R)
      (@Subtype.metricSpace _ _ d) := by
  obtain ⟨ξ₀⟩ := ne
  obtain ⟨dL, l1, -, -⟩ := h2 (V ⊕ W) (vertexLink K X v) (linkGram z) (isGram_linkGram z _)
  obtain ⟨ρ₀, hρ, chart⟩ := isConeChart_corner hz he hc ξ₀ d hd dL l1
  obtain ⟨k, hk, low⟩ := exists_mul_dist_le hz d hd
  obtain ⟨C, hC, up⟩ := exists_bodyLen_le (K := K) (X := X) hz
  have m0 : 0 < min 1 (ρ₀ / C) := lt_min one_pos (div_pos hρ hC)
  have R0 : 0 < min 1 (k * min 1 (ρ₀ / C)) := lt_min one_pos (mul_pos hk m0)
  have sub : @Metric.ball _ d.toPseudoMetricSpace c (min 1 (k * min 1 (ρ₀ / C))) ⊆
      {p | p ∈ cornerNhd K X v e ∧ bodyLen z c p < ρ₀} := by
    intro p hp
    have p1 : @dist _ d.toDist c p < min 1 (k * min 1 (ρ₀ / C)) := by
      have p2 : @dist _ d.toDist p c < min 1 (k * min 1 (ρ₀ / C)) := hp
      rwa [@dist_comm _ d.toPseudoMetricSpace] at p2
    have p3 : dist c.1 p.1 < min 1 (ρ₀ / C) :=
      lt_of_mul_lt_mul_left ((low c p).trans_lt (p1.trans_le (min_le_right _ _))) hk.le
    have n := mem_cornerNhd hc (p3.trans_le (min_le_left _ _))
    refine ⟨n, (up c p (corner_star he hc n)).trans_lt ?_⟩
    have p4 := (lt_div_iff₀ hC).1 (p3.trans_le (min_le_right _ _))
    rwa [mul_comm]
  exact ⟨_, div_pos R0 three_pos, @IsConeChart.isHyperbolic_ball _ _ d dL _ _ _ _ _ _ _ _ _ chart
    (hL dL l1) _ R0 (min_le_left _ _) sub⟩

/-- If the link of a corner is empty, then the corner is an open cell. -/
theorem eq_corner_of_isEmpty (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) (h : ¬ Nonempty (Sph (vertexLink K X v) (linkGram z)))
    {p : body K X} (hp : p ∈ cornerNhd K X v e) : p = c := by
  have k : cornerVec z v e p.1 = 0 := by
    by_contra hn
    have g := gramForm_linkGram_pos z hn
    refine h ⟨⟨(√(gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1)))⁻¹ •
      cornerVec z v e p.1, Cx.smul_mem_cone (cornerVec_mem_cone hz he hp)
        (inv_nonneg.2 (Real.sqrt_nonneg _)), ?_⟩⟩
    rw [gramForm_smul_left, gramForm_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt g.le, inv_mul_cancel₀ g.ne']
  have k1 : ∀ b, b ≠ v → p.1.1 b = 0 := fun b hb => by
    by_contra hn
    exact (cornerVec_inl_ne (z := z) (v := v) (e := e) hz).2 ⟨hb, hn⟩ (congrFun k (Sum.inl b))
  have k2 : ∀ j, p.1.2 j = e j := fun j => by
    by_contra hn
    exact (cornerVec_inr_ne (z := z) (v := v) (e := e) hz).2 hn (congrFun k (Sum.inr j))
  have k3 : p.1.1 v = 1 := by
    have s := (body_coords p).2.1
    rwa [Finset.sum_eq_single v (fun b _ hb => k1 b hb)
      (fun hn => absurd (Finset.mem_univ v) hn)] at s
  refine Subtype.ext ?_
  rw [hc]
  refine Prod.ext (funext fun b => ?_) (funext k2)
  show p.1.1 b = (Pi.single v 1 : V → ℝ) b
  by_cases hb : b = v
  · rw [hb, k3, Pi.single_eq_same]
  · rw [k1 b hb, Pi.single_eq_of_ne hb]

/-- Near a corner of an open cell there are points of the open cell. -/
theorem exists_sameType (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {c x : body K X}
    (hc : c.1 = cornerPt v e) (hx : x ∈ cornerNhd K X v e) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : body K X, SameType x.1 y.1 ∧ bodyCell c y ∧ bodyLen z c y < ε := by
  obtain ⟨C, hC, up⟩ := (isCellular_body (K := K) (X := X) hz).upper
  have D0 : 0 < dist c x + 1 := by linarith [dist_nonneg (x := c) (y := x)]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min 1 (ε / (2 * (C * (dist c x + 1)))) := ⟨_, rfl⟩
  have t0 : 0 < τ := by
    rw [hτ]
    exact lt_min one_pos (by positivity)
  have t1 : τ ≤ 1 := by
    rw [hτ]
    exact min_le_left _ _
  obtain ⟨y, hy, y1, -⟩ := combo_mem (corner_star he hc hx) t0.le t1
  have c1 : ∀ b, c.1.1 b = (Pi.single v 1 : V → ℝ) b := fun b => by rw [hc]; rfl
  have c2 : ∀ j, c.1.2 j = e j := fun j => by rw [hc]; rfl
  have q1 : ∀ b, y.1.1 b = (1 - τ) * c.1.1 b + τ * x.1.1 b := fun b => by rw [hy]; rfl
  have q2 : ∀ j, y.1.2 j = (1 - τ) * c.1.2 j + τ * x.1.2 j := fun j => by rw [hy]; rfl
  obtain ⟨x1, -, x3⟩ := body_coords x
  refine ⟨y, ⟨fun b => ?_, fun j => ?_, fun j => ?_⟩, y1, (up c y y1).trans_lt ?_⟩
  · rw [q1, c1]
    by_cases hb : b = v
    · rw [hb, Pi.single_eq_same, mul_one]
      have k := mul_pos t0 hx.1
      exact ⟨fun g => absurd g hx.1.ne', fun g => by linarith⟩
    · rw [Pi.single_eq_of_ne hb, mul_zero, zero_add]
      exact ⟨fun g => by rw [g, mul_zero], fun g => (mul_eq_zero.1 g).resolve_left t0.ne'⟩
  · rw [q2, c2]
    rcases he j with h | h
    · rw [h, mul_zero, zero_add]
      exact ⟨fun g => by rw [g, mul_zero], fun g => (mul_eq_zero.1 g).resolve_left t0.ne'⟩
    · have k := hx.2 j
      rw [h] at k ⊢
      have k1 := (abs_lt.1 k).1
      have k2 : 0 < x.1.2 j := by linarith
      have k3 := mul_pos t0 k2
      exact ⟨fun g => absurd g k2.ne', fun g => by linarith⟩
  · rw [q2, c2]
    rcases he j with h | h
    · have k := hx.2 j
      rw [h] at k ⊢
      have k1 := (abs_lt.1 k).2
      have k2 : 0 < 2 - x.1.2 j := by linarith
      have k3 := mul_pos t0 k2
      exact ⟨fun g => by linarith, fun g => by linarith⟩
    · rw [h]
      constructor
      · intro g
        rw [g]
        ring
      · intro g
        have k : τ * (2 - x.1.2 j) = 0 := by linarith
        linarith [(mul_eq_zero.1 k).resolve_left t0.ne']
  · -- the distance
    have k : dist c y ≤ τ * dist c x := by
      have m0 : 0 ≤ τ * dist c x := mul_nonneg t0.le dist_nonneg
      obtain ⟨a1, a2⟩ := abs_coord_le c x
      rw [Subtype.dist_eq, Prod.dist_eq]
      refine max_le ((dist_pi_le_iff m0).2 fun b => ?_) ((dist_pi_le_iff m0).2 fun j => ?_)
      · rw [Real.dist_eq, q1]
        have g : c.1.1 b - ((1 - τ) * c.1.1 b + τ * x.1.1 b) = τ * (c.1.1 b - x.1.1 b) := by ring
        rw [g, abs_mul, abs_of_pos t0]
        exact mul_le_mul_of_nonneg_left (a1 b) t0.le
      · rw [Real.dist_eq, q2]
        have g : c.1.2 j - ((1 - τ) * c.1.2 j + τ * x.1.2 j) = τ * (c.1.2 j - x.1.2 j) := by ring
        rw [g, abs_mul, abs_of_pos t0]
        exact mul_le_mul_of_nonneg_left (a2 j) t0.le
    have k1 : τ ≤ ε / (2 * (C * (dist c x + 1))) := by
      rw [hτ]
      exact min_le_right _ _
    have k2 := (le_div_iff₀ (by positivity)).1 k1
    have k3 := mul_le_mul_of_nonneg_left k hC.le
    have k4 : 0 < C * τ := mul_pos hC t0
    nlinarith
end Body

/-- PART M8. -/
theorem bodyLinkCondition (h2 : LinkMetricExists) : BodyLinkCondition := by
  intro V W _ _ _ _ K X z hz hv hL d hd x
  classical
  -- a corner of the open cell of `x`
  obtain ⟨x1, x2, x3⟩ := body_coords x
  obtain ⟨v, v0⟩ : ∃ v, x.1.1 v ≠ 0 := by
    by_contra h
    push Not at h
    have k : ∑ a, x.1.1 a = 0 := Finset.sum_eq_zero fun a _ => h a
    exact zero_ne_one (k.symm.trans x2)
  obtain ⟨e, he'⟩ : ∃ e : W → ℝ, ∀ j, e j = if x.1.2 j = 2 then 2 else 0 := ⟨_, fun _ => rfl⟩
  have he : ∀ j, e j = 0 ∨ e j = 2 := fun j => by
    rw [he']
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have memc : cornerPt v e ∈ body K X := by
    refine ⟨⟨fun a => ?_, ?_, {v}, hv v, fun a ha => ?_⟩, fun j => ?_, fun t ht h' _ _ => ?_⟩
    · show 0 ≤ (Pi.single v 1 : V → ℝ) a
      by_cases h : a = v
      · rw [h, Pi.single_eq_same]
        exact zero_le_one
      · rw [Pi.single_eq_of_ne h]
    · show ∑ a, (Pi.single v 1 : V → ℝ) a = 1
      rw [Finset.sum_eq_single v (fun b _ hb =>
          (Pi.single_eq_of_ne hb 1 : (Pi.single v 1 : V → ℝ) b = 0))
        (fun hn => absurd (Finset.mem_univ v) hn), Pi.single_eq_same]
    · by_contra h
      have hn : a ≠ v := fun k => h (Finset.mem_singleton.2 k)
      exact ha (Pi.single_eq_of_ne hn 1 : (Pi.single v 1 : V → ℝ) a = 0)
    · show 0 ≤ e j ∧ e j ≤ 2
      rcases he j with h | h <;> rw [h] <;> norm_num
    · obtain ⟨j, hj⟩ := ht
      obtain ⟨k1, k2⟩ := (h' j).1 hj
      have k1' : 0 < e j := k1
      have k2' : e j < 2 := k2
      rcases he j with h | h
      · rw [h] at k1'
        exact absurd k1' (lt_irrefl _)
      · rw [h] at k2'
        exact absurd k2' (lt_irrefl _)
  obtain ⟨c, hc⟩ : ∃ c : body K X, c.1 = cornerPt v e := ⟨⟨_, memc⟩, rfl⟩
  have hx : x ∈ cornerNhd K X v e := by
    refine ⟨lt_of_le_of_ne (x1 v).1 (Ne.symm v0), fun j => ?_⟩
    rw [he']
    split_ifs with h
    · rw [h, sub_self, abs_zero]
      exact two_pos
    · rw [sub_zero, abs_of_nonneg (x3 j).1]
      exact lt_of_le_of_ne (x3 j).2 h
  obtain ⟨k, hk, low⟩ := exists_mul_dist_le hz d hd
  by_cases ne : Nonempty (Sph (vertexLink K X v) (linkGram z))
  · obtain ⟨R, R0, hR⟩ := corner_isHyperbolic h2 hz he hc (hL v) d hd ne
    obtain ⟨y, ty, y1, y2⟩ := exists_sameType hz he hc hx R0
    have y3 : @dist _ d.toDist y c < R := by
      rw [@dist_comm _ d.toPseudoMetricSpace]
      exact (hd.le c y y1).trans_lt y2
    obtain ⟨ε₁, e1, n1⟩ := boostMap_near (z := z) ty
    obtain ⟨ε₂, e2, n2⟩ := boostMap_near (z := z) ty.symm
    obtain ⟨S, hS⟩ : ∃ S, S = min 1 (k * min ε₁ ε₂) := ⟨_, rfl⟩
    have S0 : 0 < S := by
      rw [hS]
      exact lt_min one_pos (mul_pos hk (lt_min e1 e2))
    have near1 : ∀ u, @dist _ d.toDist x u < S → BoostNear z x y u := fun u hu => by
      rw [hS] at hu
      exact n1 u ((lt_of_mul_lt_mul_left ((low x u).trans_lt (hu.trans_le (min_le_right _ _)))
        hk.le).trans_le (min_le_left _ _))
    have near2 : ∀ u, @dist _ d.toDist y u < S → BoostNear z y x u := fun u hu => by
      rw [hS] at hu
      exact n2 u ((lt_of_mul_lt_mul_left ((low y u).trans_lt (hu.trans_le (min_le_right _ _)))
        hk.le).trans_le (min_le_right _ _))
    have self1 : boostMap z x y x = y := by
      have b := near1 x (by rw [@dist_self _ d.toPseudoMetricSpace]; exact S0)
      obtain ⟨κ, κ0, hκ⟩ := boostVec_self (z := z) x y
      refine Subtype.ext ((boostMap_eq b).trans ?_)
      rw [hκ, mass_smul, mass_body, mul_one, smul_smul, inv_mul_cancel₀ κ0.ne', one_smul]
    have self2 : boostMap z y x y = x := by
      have b := near2 y (by rw [@dist_self _ d.toPseudoMetricSpace]; exact S0)
      obtain ⟨κ, κ0, hκ⟩ := boostVec_self (z := z) y x
      refine Subtype.ext ((boostMap_eq b).trans ?_)
      rw [hκ, mass_smul, mass_body, mul_one, smul_smul, inv_mul_cancel₀ κ0.ne', one_smul]
    have r0 : 0 < min (S / 3) (R - @dist _ d.toDist y c) :=
      lt_min (div_pos S0 three_pos) (sub_pos.2 y3)
    refine ⟨_, r0, ?_⟩
    have hy : @IsHyperbolic (@Metric.ball _ d.toPseudoMetricSpace y
        (min (S / 3) (R - @dist _ d.toDist y c))) (@Subtype.metricSpace _ _ d) := by
      refine @IsHyperbolic.ball_of_subset _ d _ _ _ _ hR y3 ?_
      intro u hu
      have u1 : @dist _ d.toDist u y < min (S / 3) (R - @dist _ d.toDist y c) := hu
      have u2 := @dist_triangle _ d.toPseudoMetricSpace u y c
      have u3 := u1.trans_le (min_le_right _ _)
      show @dist _ d.toDist u c < R
      linarith
    exact @IsNearChainMetric.isHyperbolic_ball _ d _ _ hd.isNear x y S _
      (by rw [hS]; exact min_le_left _ _) r0 (min_le_left _ _) (boostMap z x y) (boostMap z y x)
      (fun u w hu hw h => boostMap_cell (near1 u hu) (near1 w hw) h)
      (fun u w hu hw h => boostMap_cell (near2 u hu) (near2 w hw) h) self1 self2
      (fun u hu => boostMap_inv (near1 u hu)) (fun u hu => boostMap_inv (near2 u hu)) hy
  · -- the corner is an open cell, and it is a component
    have xc : x = c := eq_corner_of_isEmpty hz he hc ne hx
    refine ⟨k, hk, @IsHyperbolic.of_subsingleton _ (@Subtype.metricSpace _ _ d) fun p q => ?_⟩
    have key : ∀ u, u ∈ @Metric.ball _ d.toPseudoMetricSpace x k → u = c := by
      intro u hu
      refine eq_corner_of_isEmpty hz he hc ne (mem_cornerNhd hc ?_)
      have u1 : @dist _ d.toDist u x < k := hu
      rw [@dist_comm _ d.toPseudoMetricSpace] at u1
      have u2 := (low x u).trans_lt u1
      rw [← xc]
      by_contra hn
      push Not at hn
      have u3 := mul_le_mul_of_nonneg_left hn hk.le
      rw [mul_one] at u3
      linarith
    exact Subtype.ext ((key p.1 p.2).trans (key q.1 q.2).symm)

end SmoothCAT
