import GroupApproximation.SmoothCAT.BodyLink
import GroupApproximation.SmoothCAT.ConePoint
import GroupApproximation.SmoothCAT.ConicPieces
import GroupApproximation.SmoothCAT.SphericalComplex

/-!
# The closed manifold is conic

`conicBody`: if the links of the corners of `body K X` are conic spheres, then `body K X` is conic (`ConicBody`).

* A small ball at a corner is the hyperbolic cone over the link. By `hasCone_of_isConeAt` it is a cone around each
  of its points (`IsConeChart.hasCone`).
* A general point `x` lies in an open cell that has points `y` close to a corner. A boost maps a neighbourhood of
  `x` to one of `y` and preserves the distance, so the cone at `y` gives a cone at `x` (`IsNearChainMetric.hasCone`).
-/

open Set Metric

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### Cones and maps that preserve the distance near a point -/

theorem IsConeAt.pull {Y Y' L : Type*} [MetricSpace Y] [MetricSpace Y'] [MetricSpace L]
    {D : ℝ → ℝ → ℝ → ℝ} {z : Y} {z' : Y'} {R r : ℝ} {dir : Y' → L} (h : IsConeAt D z' R dir)
    (r0 : 0 < r) (hr : r ≤ R) {f : Y → Y'} (fz : f z = z')
    (hf : ∀ u v, dist z u < r → dist z v < r → dist (f u) (f v) = dist u v)
    (hs : ∀ w, dist z' w < r → ∃ u, dist z u < r ∧ f u = w) : IsConeAt D z r fun u => dir (f u) := by
  have e : ∀ u, dist z u < r → dist z' (f u) = dist z u := fun u hu => by
    rw [← fz]
    exact hf z u (by rwa [dist_self]) hu
  refine ⟨r0, fun u v hu hv => ?_, fun ξ t t0 tr => ?_⟩
  · rw [← hf u v hu hv, ← e u hu, ← e v hv]
    exact h.dist_eq _ _ ((e u hu).trans_lt (hu.trans_le hr)) ((e v hv).trans_lt (hv.trans_le hr))
  · obtain ⟨w, w1, w2⟩ := h.point ξ t t0 (tr.trans_le hr)
    obtain ⟨u, u1, u2⟩ := hs w (w1.trans_lt tr)
    refine ⟨u, ?_, ?_⟩
    · rw [← e u u1, u2, w1]
    · show dir (f u) = ξ
      rw [u2, w2]

theorem HasCone.pull {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {Y Y' : Type} [MetricSpace Y] [MetricSpace Y'] {z : Y}
    {z' : Y'} {R r : ℝ} (h : HasCone m D z' R) (r0 : 0 < r) (hr : r ≤ R) {f : Y → Y'} (fz : f z = z')
    (hf : ∀ u v, dist z u < r → dist z v < r → dist (f u) (f v) = dist u v)
    (hs : ∀ w, dist z' w < r → ∃ u, dist z u < r ∧ f u = w) : HasCone m D z r := by
  cases m with
  | zero => exact trivial
  | succ m =>
    obtain ⟨L, dL, dir, k1, k2, k3, k4, k5⟩ := h
    exact ⟨L, dL, fun u => dir (f u), k1, k2, k3, k4, k5.pull r0 hr fz hf hs⟩

/-! ### The points near a corner -/

/-- A cone chart at `c` over a conic sphere gives cone charts at all points near `c`. -/
theorem IsConeChart.hasCone {P L : Type} [MetricSpace P] [iL : MetricSpace L] {cell : P → P → Prop}
    {len : P → P → ℝ} {cellL : L → L → Prop} {lenL : L → L → ℝ} {ρ₀ : ℝ} {N : Set P} {c : P} {r : P → ℝ}
    {dir : P → L} {m : ℕ} (h : IsConeChart cell len cellL lenL hypLaw ρ₀ N c r dir) (hL : IsConicSphere m L)
    {R : ℝ} (R0 : 0 < R) (R1 : R ≤ 1) (hR : ball c R ⊆ N) :
    ∃ S > 0, ∀ y, dist c y < S → ∃ t > 0, HasCone (m + 1) hypLaw y t := by
  have ρ0 : 0 < ρ₀ := by
    obtain ⟨k0, k1⟩ := h.rad c h.apex.1
    exact k0.trans_lt k1
  obtain ⟨S, hS⟩ : ∃ S, S = min (R / 3) ρ₀ := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]
    exact lt_min (div_pos R0 three_pos) ρ0
  have S1 : S ≤ R / 3 := by
    rw [hS]
    exact min_le_left _ _
  have S2 : S ≤ ρ₀ := by
    rw [hS]
    exact min_le_right _ _
  -- the ball around `c` is a cone
  have C : IsConeAt hypLaw c S dir := by
    refine ⟨S0, fun u v hu hv => ?_, fun ξ t t0 t1 => ?_⟩
    · have hu' := hu.trans_le S1
      have hv' := hv.trans_le S1
      rw [h.dist_eq R1 hR hu' hv', h.dist_apex R1 hR hu', h.dist_apex R1 hR hv']
    · obtain ⟨w, hw, w1, w2⟩ := h.point ξ t t0 (t1.trans_le S2)
      have k := (h.dist_apex_le hw).trans_eq w1
      exact ⟨w, (h.dist_apex R1 hR (k.trans_lt (t1.trans_le S1))).trans w1, w2⟩
  refine ⟨S, S0, fun y hy => ?_⟩
  rcases (dist_nonneg : 0 ≤ dist c y).eq_or_lt with y0 | y0
  · have e : c = y := dist_eq_zero.1 y0.symm
    have ro : Nonempty (L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := hL.round
    have k : HasCone (m + 1) hypLaw c S := ⟨L, iL, dir, hL.compact, hL.spherical, hL.conic, ro, C⟩
    rw [← e]
    exact ⟨S, S0, k⟩
  · -- the ball as a space of its own
    have hc : c ∈ ball c (R / 3) := mem_ball_self (div_pos R0 three_pos)
    have hY : IsHyperbolic (ball c S) :=
      (h.isHyperbolic_ball hL.spherical R0 R1 hR).ball_of_subset hc (ball_subset_ball S1)
    have hY' : IsCurved hypLaw (ball c S) := Or.inl ⟨rfl, hY⟩
    have cS : c ∈ ball c S := mem_ball_self S0
    have mem : ∀ u, dist c u < S → u ∈ ball c S := fun u hu => by
      rw [mem_ball, dist_comm]
      exact hu
    have C' : IsConeAt hypLaw (⟨c, cS⟩ : ball c S) S fun u => dir u.1 :=
      C.pull (f := Subtype.val) S0 le_rfl rfl (fun _ _ _ _ => rfl) fun w hw => ⟨⟨w, mem w hw⟩, hw, rfl⟩
    obtain ⟨t, t0, t1, ht⟩ := hL.conic.exists_hasCone (dir y)
    obtain ⟨C₁, C1, hC⟩ := hasCone_of_isConeAt m hY' hL.compact hL.spherical hL.conic hL.round C' y0 hy
    have e : dist (⟨c, cS⟩ : ball c S) ⟨y, mem y hy⟩ = dist c y := rfl
    have k := hC ⟨y, mem y hy⟩ e.ge e.le t t0 t1 ht
    have T0 : 0 < min (t / C₁) (S - dist c y) :=
      lt_min (div_pos t0 (one_pos.trans_le C1)) (sub_pos.2 hy)
    have near : ∀ u, dist y u < min (t / C₁) (S - dist c y) → u ∈ ball c S := fun u hu => mem u (by
      have k1 := hu.trans_le (min_le_right _ _)
      have k2 := dist_triangle c y u
      linarith)
    classical
    obtain ⟨f, hf⟩ : ∃ f : P → ball c S, ∀ (u : P) (hu : u ∈ ball c S), f u = ⟨u, hu⟩ :=
      ⟨fun u => if hu : u ∈ ball c S then ⟨u, hu⟩ else ⟨c, cS⟩, fun u hu => dif_pos hu⟩
    exact ⟨_, T0, k.pull (f := f) T0 (min_le_left _ _) (hf y (mem y hy))
      (fun u v hu hv => (congrArg₂ dist (hf u (near u hu)) (hf v (near v hv))).trans (Subtype.dist_eq _ _))
      fun w hw => ⟨w.1, hw, hf w.1 w.2⟩⟩

/-- If maps that preserve the cells take a neighbourhood of `x` to one of `x'`, then a cone chart at `x'` gives one
at `x`. -/
theorem IsNearChainMetric.hasCone {P : Type} [d : MetricSpace P] {cell : P → P → Prop} {len : P → P → ℝ}
    (h : IsNearChainMetric d cell len) {x x' : P} {R : ℝ} (R0 : 0 < R) (R1 : R ≤ 1) {Φ Ψ : P → P}
    (hΦ : ∀ u v, dist x u < R → dist x v < R → cell u v →
      cell (Φ u) (Φ v) ∧ len (Φ u) (Φ v) = len u v)
    (hΨ : ∀ u v, dist x' u < R → dist x' v < R → cell u v →
      cell (Ψ u) (Ψ v) ∧ len (Ψ u) (Ψ v) = len u v)
    (e1 : Φ x = x') (e2 : Ψ x' = x) (e3 : ∀ u, dist x u < R → Ψ (Φ u) = u)
    (e4 : ∀ u, dist x' u < R → Φ (Ψ u) = u) {m : ℕ} {D : ℝ → ℝ → ℝ → ℝ} {t : ℝ} (t0 : 0 < t)
    (k : HasCone m D x' t) : ∃ t > 0, HasCone m D x t := by
  have R3 : 0 < R / 3 := div_pos R0 three_pos
  have r0 : 0 < min (R / 3) t := lt_min R3 t0
  have b1 : ∀ u, dist x u < R / 3 → dist x' (Φ u) ≤ dist x u := fun u hu => by
    have k := h.dist_map_le R1 hΦ (u := x) (v := u) (by rwa [dist_self]) hu
    rwa [e1] at k
  have b2 : ∀ u, dist x' u < R / 3 → dist x (Ψ u) ≤ dist x' u := fun u hu => by
    have k := h.dist_map_le R1 hΨ (u := x') (v := u) (by rwa [dist_self]) hu
    rwa [e2] at k
  refine ⟨_, r0, k.pull (f := Φ) r0 (min_le_right _ _) e1 (fun u v hu hv => ?_) fun w hw => ?_⟩
  · have u1 := hu.trans_le (min_le_left _ _)
    have v1 := hv.trans_le (min_le_left _ _)
    refine le_antisymm (h.dist_map_le R1 hΦ u1 v1) ?_
    have k := h.dist_map_le R1 hΨ ((b1 u u1).trans_lt u1) ((b1 v v1).trans_lt v1)
    rwa [e3 u (by linarith), e3 v (by linarith)] at k
  · have w1 := hw.trans_le (min_le_left _ _)
    exact ⟨Ψ w, (b2 w w1).trans_lt hw, e4 w (by linarith)⟩

/-! ### The manifold -/

section Body

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {K : Cx V} {X : V → Cx W}

/-- The open cell of a point has a corner. -/
theorem exists_corner (hv : ∀ v, {v} ∈ K.faces) (x : body K X) :
    ∃ (v : V) (e : W → ℝ) (c : body K X), (∀ j, e j = 0 ∨ e j = 2) ∧ c.1 = cornerPt v e ∧
      x ∈ cornerNhd K X v e := by
  classical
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
  refine ⟨v, e, ⟨_, memc⟩, he, rfl, lt_of_le_of_ne (x1 v).1 (Ne.symm v0), fun j => ?_⟩
  rw [he']
  split_ifs with h
  · rw [h, sub_self, abs_zero]
    exact two_pos
  · rw [sub_zero, abs_of_nonneg (x3 j).1]
    exact lt_of_le_of_ne (x3 j).2 h

/-- At the points near a corner there are cone charts. -/
theorem corner_hasCone {z : ℝ} (hz : 0 < z) {v : V} {e : W → ℝ} (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) (d : MetricSpace (body K X)) (hd : IsBodyMetric K X z d) {m : ℕ}
    (hL : ∀ dL : MetricSpace (Sph (vertexLink K X v) (linkGram z)),
      IsLinkMetric (vertexLink K X v) (linkGram z) dL →
        @IsConicSphere m (Sph (vertexLink K X v) (linkGram z)) dL) :
    ∃ S > 0, ∀ y, @dist _ d.toDist c y < S → ∃ t > 0, @HasCone (m + 1) hypLaw (body K X) d y t := by
  obtain ⟨dL, l1, -, -⟩ := linkMetricExists (V ⊕ W) (vertexLink K X v) (linkGram z) (isGram_linkGram z _)
  have cL := hL dL l1
  obtain ⟨ξ₀⟩ := @nonempty_of_sphere _ dL.toUniformSpace.toTopologicalSpace m cL.round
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
  exact @IsConeChart.hasCone _ _ d dL _ _ _ _ _ _ _ _ _ _ chart cL _ R0 (min_le_left _ _) sub

end Body

/-- **The closed manifold is conic.** -/
theorem conicBody : ConicBody := by
  intro V W _ _ _ _ K X z m hz hv hL d hd x
  suffices H : ∃ t > 0, @HasCone (m + 1) hypLaw (body K X) d x t by
    obtain ⟨t, -, L, iL, dir, k1, k2, k3, k4, k5⟩ := H
    exact ⟨L, iL, t, dir, k1, k2, k3, k4, k5⟩
  obtain ⟨v, e, c, he, hc, hx⟩ := exists_corner hv x
  obtain ⟨k, hk, low⟩ := exists_mul_dist_le hz d hd
  obtain ⟨S₁, hS₁, near⟩ := corner_hasCone hz he hc d hd (hL v)
  obtain ⟨y, ty, y1, y2⟩ := exists_sameType hz he hc hx hS₁
  obtain ⟨t, t0, ht⟩ := near y ((hd.le c y y1).trans_lt y2)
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
  exact @IsNearChainMetric.hasCone _ d _ _ hd.isNear x y S S0 (by rw [hS]; exact min_le_left _ _)
    (boostMap z x y) (boostMap z y x)
    (fun u w hu hw h => boostMap_cell (near1 u hu) (near1 w hw) h)
    (fun u w hu hw h => boostMap_cell (near2 u hu) (near2 w hw) h) self1 self2
    (fun u hu => boostMap_inv (near1 u hu)) (fun u hu => boostMap_inv (near2 u hu)) _ _ _ t0 ht

end SmoothCAT
