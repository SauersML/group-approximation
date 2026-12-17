import GroupApproximation.SmoothCAT.BodyMetric
import GroupApproximation.SmoothCAT.HypLaw
import GroupApproximation.SmoothCAT.LocalIsometry
import GroupApproximation.SmoothCAT.Gram

/-!
# The closed manifold near a corner

A corner of `body K X` is a point `c = (v, e)` with a vertex `v` of `K` and a vertex `e` of the cube.
Near `c` the cells are hyperbolic cones over the simplices of the link `vertexLink K X v`, with the Gram
matrix `linkGram z`. The coordinates in the cone are `cornerVec`:

* `bodyForm_eq_corner`: minus the inner product of `p` and `q` is
  `bodyForm p c * bodyForm q c - gramForm (cornerVec p) (cornerVec q)`;
* `isConeChart_corner`: so there is a chart in the sense of `IsConeChart`.
-/

open scoped Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

theorem Cx.smul_mem_cone {U : Type*} {L : Cx U} {x : U → ℝ} (h : x ∈ L.cone) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ L.cone := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a => mul_nonneg ht (h1 a), ?_⟩
  rcases h2 with h2 | ⟨s, hs, h2⟩
  · left
    rw [h2, smul_zero]
  · exact Or.inr ⟨s, hs, fun a ha => h2 a fun k => ha (by
      rw [Pi.smul_apply, k, smul_zero])⟩

section Corner

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The corner with the vertex `v` and the vertex `e` of the cube. -/
def cornerPt (v : V) (e : W → ℝ) : (V → ℝ) × (W → ℝ) := (Pi.single v 1, e)

/-- The coordinates of the point `p` in the cone at the corner `(v, e)`. -/
noncomputable def cornerVec (z : ℝ) (v : V) (e : W → ℝ) (p : (V → ℝ) × (W → ℝ)) : V ⊕ W → ℝ :=
  Sum.elim (fun b => if b = v then 0 else Real.sinh z * p.1 b)
    (fun j => Real.sinh z * Real.cosh z * |p.2 j - e j|)

variable {z : ℝ} {v : V} {e : W → ℝ}

theorem abs_corner {x a : ℝ} (ha : a = 0 ∨ a = 2) (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    1 - (x - 1) * (a - 1) = |x - a| := by
  rcases ha with rfl | rfl
  · rw [sub_zero, abs_of_nonneg h0]
    ring
  · rw [abs_of_nonpos (by linarith)]
    ring

theorem abs_corner_mul {x y a : ℝ} (ha : a = 0 ∨ a = 2) (h0 : 0 ≤ x) (h2 : x ≤ 2) (k0 : 0 ≤ y)
    (k2 : y ≤ 2) : 1 - (x - 1) * (y - 1) = |x - a| + |y - a| - |x - a| * |y - a| := by
  rcases ha with rfl | rfl
  · rw [sub_zero, sub_zero, abs_of_nonneg h0, abs_of_nonneg k0]
    ring
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem bodyForm_corner (he : ∀ j, e j = 0 ∨ e j = 2) {p : (V → ℝ) × (W → ℝ)}
    (hp : ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ 2) : bodyForm z p (cornerPt v e) =
      Real.cosh z - (Real.cosh z - 1) * p.1 v + Real.sinh z ^ 2 * ∑ j, |p.2 j - e j| := by
  have s1 : ∑ a, p.1 a * (cornerPt v e).1 a = p.1 v := by
    have k : ∀ a, p.1 a * (cornerPt v e).1 a = if a = v then p.1 a else 0 := fun a => by
      show p.1 a * (Pi.single v 1 : V → ℝ) a = _
      rw [Pi.single_apply]
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun a _ => k a, Finset.sum_ite_eq' Finset.univ v p.1,
      if_pos (Finset.mem_univ v)]
  have s2 : ∑ j, (1 - (p.2 j - 1) * ((cornerPt v e).2 j - 1)) = ∑ j, |p.2 j - e j| :=
    Finset.sum_congr rfl fun j _ => abs_corner (he j) (hp j).1 (hp j).2
  unfold bodyForm
  rw [s1, s2]

theorem bodyForm_eq_corner (he : ∀ j, e j = 0 ∨ e j = 2) {p q : (V → ℝ) × (W → ℝ)}
    (hp : ∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ 2) (hq : ∀ j, 0 ≤ q.2 j ∧ q.2 j ≤ 2)
    (p1 : ∑ a, p.1 a = 1) (q1 : ∑ a, q.1 a = 1) : bodyForm z p q =
      bodyForm z p (cornerPt v e) * bodyForm z q (cornerPt v e) -
        gramForm (linkGram z) (cornerVec z v e p) (cornerVec z v e q) := by
  rw [bodyForm_corner he hp, bodyForm_corner he hq]
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh z := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by
    rw [hC]
    exact Real.one_le_cosh z
  have hS : s ^ 2 = C ^ 2 - 1 := by
    rw [hC, hs]
    exact Real.sinh_sq z
  obtain ⟨P, hP⟩ : ∃ P, P = p.1 v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q.1 v := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ a, p.1 a * q.1 a := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ j, |p.2 j - e j| := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ j, |q.2 j - e j| := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ j, |p.2 j - e j| * |q.2 j - e j| := ⟨_, rfl⟩
  have l1 : ∀ r : (V → ℝ) × (W → ℝ), ∑ a, r.1 a = 1 →
      ∑ a, cornerVec z v e r (Sum.inl a) = s * (1 - r.1 v) := by
    intro r hr
    have k : ∀ a, cornerVec z v e r (Sum.inl a) = s * r.1 a - if a = v then s * r.1 a else 0 :=
      fun a => by
        show (if a = v then 0 else Real.sinh z * r.1 a) = _
        rw [← hs]
        split_ifs
        · rw [sub_self]
        · rw [sub_zero]
    rw [Finset.sum_congr rfl fun a _ => k a, Finset.sum_sub_distrib, ← Finset.mul_sum, hr,
      Finset.sum_ite_eq' Finset.univ v fun a => s * r.1 a, if_pos (Finset.mem_univ v)]
    ring
  have l2 : ∑ a, cornerVec z v e p (Sum.inl a) * cornerVec z v e q (Sum.inl a) =
      s ^ 2 * (M - P * Q) := by
    have k : ∀ a, cornerVec z v e p (Sum.inl a) * cornerVec z v e q (Sum.inl a) =
        s ^ 2 * (p.1 a * q.1 a) - if a = v then s ^ 2 * (p.1 a * q.1 a) else 0 := fun a => by
      show (if a = v then 0 else Real.sinh z * p.1 a) *
        (if a = v then 0 else Real.sinh z * q.1 a) = _
      rw [← hs]
      split_ifs
      · ring
      · ring
    rw [Finset.sum_congr rfl fun a _ => k a, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hM,
      Finset.sum_ite_eq' Finset.univ v fun a => s ^ 2 * (p.1 a * q.1 a),
      if_pos (Finset.mem_univ v), hP, hQ]
    ring
  have r1 : ∀ r : (V → ℝ) × (W → ℝ),
      ∑ j, cornerVec z v e r (Sum.inr j) = s * C * ∑ j, |r.2 j - e j| := by
    intro r
    rw [Finset.mul_sum, hs, hC]
    rfl
  have r2 : ∑ j, cornerVec z v e p (Sum.inr j) * cornerVec z v e q (Sum.inr j) =
      s ^ 2 * C ^ 2 * F := by
    rw [hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show Real.sinh z * Real.cosh z * |p.2 j - e j| * (Real.sinh z * Real.cosh z * |q.2 j - e j|) = _
    rw [← hs, ← hC]
    ring
  have b2 : ∑ j, (1 - (p.2 j - 1) * (q.2 j - 1)) = D + E - F := by
    rw [hD, hE, hF, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      abs_corner_mul (he j) (hp j).1 (hp j).2 (hq j).1 (hq j).2
  unfold linkGram
  rw [gramForm_threeValues, l1 p p1, l1 q q1, l2, r1, r1, r2]
  unfold bodyForm
  rw [b2, ← hM, ← hP, ← hQ, ← hD, ← hE, ← hC, ← hs]
  have g : (1 - C / (C + 1)) * (s ^ 2 * (M - P * Q)) +
      C / (C + 1) * (s * (1 - P) * (s * (1 - Q))) +
      ((1 - s ^ 2 / C ^ 2) * (s ^ 2 * C ^ 2 * F) + s ^ 2 / C ^ 2 * (s * C * D * (s * C * E))) +
      (C - 1) / C * (s * (1 - P) * (s * C * E) + s * C * D * (s * (1 - Q))) =
      s ^ 2 * ((1 - C / (C + 1)) * (M - P * Q) + C / (C + 1) * ((1 - P) * (1 - Q)) +
        (1 - s ^ 2 / C ^ 2) * C ^ 2 * F + s ^ 2 / C ^ 2 * (C ^ 2 * (D * E)) +
          (C - 1) / C * (C * ((1 - P) * E + D * (1 - Q)))) := by
    ring
  rw [g, hS]
  have c0 : C ≠ 0 := by linarith
  have c1 : C + 1 ≠ 0 := by linarith
  field_simp
  ring

end Corner

/-! ### The chart -/

section Chart

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {K : Cx V}
  {X : V → Cx W} {z : ℝ} {v : V} {e : W → ℝ}

/-- The points of `body K X` whose cells contain the corner `(v, e)`. -/
def cornerNhd (K : Cx V) (X : V → Cx W) (v : V) (e : W → ℝ) : Set (body K X) :=
  {p | 0 < p.1.1 v ∧ ∀ j, |p.1.2 j - e j| < 2}

theorem corner_eq (he : ∀ j, e j = 0 ∨ e j = 2) {p : body K X} (hp : p ∈ cornerNhd K X v e) {j : W}
    (h : p.1.2 j = 0 ∨ p.1.2 j = 2) : p.1.2 j = e j := by
  have k := hp.2 j
  rcases h with h | h <;> rcases he j with h' | h' <;> rw [h, h'] at k ⊢
  · norm_num at k
  · norm_num at k

theorem cornerVec_inl_ne (hz : 0 < z) {p : (V → ℝ) × (W → ℝ)} {b : V} :
    cornerVec z v e p (Sum.inl b) ≠ 0 ↔ b ≠ v ∧ p.1 b ≠ 0 := by
  have s0 : Real.sinh z ≠ 0 := (Real.sinh_pos_iff.2 hz).ne'
  show (if b = v then 0 else Real.sinh z * p.1 b) ≠ 0 ↔ _
  by_cases h : b = v
  · rw [if_pos h]
    exact ⟨fun k => absurd rfl k, fun k => absurd h k.1⟩
  · rw [if_neg h]
    exact ⟨fun k => ⟨h, right_ne_zero_of_mul k⟩, fun k => mul_ne_zero s0 k.2⟩

theorem cornerVec_inr_ne (hz : 0 < z) {p : (V → ℝ) × (W → ℝ)} {j : W} :
    cornerVec z v e p (Sum.inr j) ≠ 0 ↔ p.2 j ≠ e j := by
  have s0 : Real.sinh z * Real.cosh z ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.2 hz).ne' (Real.cosh_pos z).ne'
  show Real.sinh z * Real.cosh z * |p.2 j - e j| ≠ 0 ↔ _
  rw [mul_ne_zero_iff, abs_ne_zero, sub_ne_zero]
  exact ⟨fun k => k.2, fun k => ⟨s0, k⟩⟩

theorem cornerVec_nonneg (hz : 0 < z) (p : body K X) (i : V ⊕ W) :
    0 ≤ cornerVec z v e p.1 i := by
  have s0 : 0 ≤ Real.sinh z := (Real.sinh_pos_iff.2 hz).le
  obtain ⟨h1, -, -⟩ := body_coords p
  rcases i with b | j
  · show 0 ≤ if b = v then 0 else Real.sinh z * p.1.1 b
    split_ifs
    · exact le_rfl
    · exact mul_nonneg s0 (h1 b).1
  · exact mul_nonneg (mul_nonneg s0 (Real.cosh_pos z).le) (abs_nonneg _)

/-- The face of the link that belongs to a cell at the corner. -/
theorem face_of_cell {s : Finset V} {t : Finset W} (hs : s ∈ K.faces) (hv : v ∈ s)
    (ht : t.Nonempty → ∀ w ∈ s, t ∈ (X w).faces) (hn : ((s.erase v).disjSum t).Nonempty) :
    (s.erase v).disjSum t ∈ (vertexLink K X v).faces := by
  refine ⟨hn, ?_, ?_, fun h w hw => ?_⟩
  · rw [Finset.toLeft_disjSum]
    exact Finset.notMem_erase v s
  · rw [Finset.toLeft_disjSum, Finset.insert_erase hv]
    exact hs
  · rw [Finset.toRight_disjSum] at h ⊢
    rw [Finset.toLeft_disjSum, Finset.insert_erase hv] at hw
    exact ht h w hw

theorem mem_disjSum_of_ne (hz : 0 < z) {s : Finset V} {t : Finset W} {p : (V → ℝ) × (W → ℝ)}
    (h1 : ∀ b, p.1 b ≠ 0 → b ∈ s) (h2 : ∀ j, p.2 j ≠ e j → j ∈ t) (i : V ⊕ W)
    (hi : cornerVec z v e p i ≠ 0) : i ∈ (s.erase v).disjSum t := by
  rcases i with b | j
  · obtain ⟨k1, k2⟩ := (cornerVec_inl_ne hz).1 hi
    exact Finset.inl_mem_disjSum.2 (Finset.mem_erase.2 ⟨k1, h1 b k2⟩)
  · exact Finset.inr_mem_disjSum.2 (h2 j ((cornerVec_inr_ne hz).1 hi))

/-- The smallest cell of a point near the corner. -/
theorem exists_cell (he : ∀ j, e j = 0 ∨ e j = 2) {p : body K X} (hp : p ∈ cornerNhd K X v e) :
    ∃ s ∈ K.faces, ∃ t : Finset W, v ∈ s ∧ (t.Nonempty → ∀ w ∈ s, t ∈ (X w).faces) ∧
      (∀ b, p.1.1 b ≠ 0 → b ∈ s) ∧ ∀ j, p.1.2 j ≠ e j → j ∈ t := by
  classical
  obtain ⟨-, -, p3⟩ := body_coords p
  obtain ⟨⟨-, -, f, hf, q4⟩, -, q5⟩ := p.2
  have mS : ∀ a, a ∈ Finset.univ.filter (fun a => p.1.1 a ≠ 0) ↔ p.1.1 a ≠ 0 := fun a => by simp
  have mT : ∀ i, i ∈ Finset.univ.filter (fun i => 0 < p.1.2 i ∧ p.1.2 i < 2) ↔
      0 < p.1.2 i ∧ p.1.2 i < 2 := fun i => by simp
  have hv := (mS v).2 hp.1.ne'
  refine ⟨Finset.univ.filter (fun a => p.1.1 a ≠ 0), ?_,
    Finset.univ.filter (fun i => 0 < p.1.2 i ∧ p.1.2 i < 2), hv, fun hne w hw => ?_,
    fun b hb => (mS b).2 hb, fun j hj => (mT j).2 ?_⟩
  · have hsub : Finset.univ.filter (fun a => p.1.1 a ≠ 0) ⊆ f := fun a ha => q4 a ((mS a).1 ha)
    exact (K.isRelLowerSet_faces hf).2 hsub ⟨v, hv⟩
  · exact q5 _ hne mT w ((mS w).1 hw)
  · refine ⟨lt_of_le_of_ne (p3 j).1 fun h => hj (corner_eq he hp (Or.inl h.symm)),
      lt_of_le_of_ne (p3 j).2 fun h => hj (corner_eq he hp (Or.inr h))⟩

theorem cornerVec_mem_cone (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {p : body K X}
    (hp : p ∈ cornerNhd K X v e) : cornerVec z v e p.1 ∈ (vertexLink K X v).cone := by
  refine ⟨cornerVec_nonneg hz p, ?_⟩
  by_cases h : cornerVec z v e p.1 = 0
  · exact Or.inl h
  · obtain ⟨s, hs, t, hv, ht, h1, h2⟩ := exists_cell he hp
    have m := mem_disjSum_of_ne (z := z) (v := v) (e := e) hz h1 h2
    obtain ⟨i, hi⟩ : ∃ i, cornerVec z v e p.1 i ≠ 0 := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    exact Or.inr ⟨_, face_of_cell hs hv ht ⟨i, m i hi⟩, m⟩

/-- The direction of a point at the corner; `ξ₀` is the value where there is none. -/
noncomputable def cornerDir (z : ℝ) (v : V) (e : W → ℝ) (ξ₀ : Sph (vertexLink K X v) (linkGram z))
    (p : body K X) : Sph (vertexLink K X v) (linkGram z) := by
  classical exact
    if h : cornerVec z v e p.1 ≠ 0 ∧ cornerVec z v e p.1 ∈ (vertexLink K X v).cone then
      ⟨(√(gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1)))⁻¹ •
        cornerVec z v e p.1, Cx.smul_mem_cone h.2 (inv_nonneg.2 (Real.sqrt_nonneg _)), by
          have g := gramForm_linkGram_pos z h.1
          rw [gramForm_smul_left, gramForm_smul_right, ← mul_assoc, ← mul_inv,
            Real.mul_self_sqrt g.le, inv_mul_cancel₀ g.ne']⟩
    else ξ₀

/-- The coordinates are the length times the direction. -/
theorem cornerVec_eq (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2)
    (ξ₀ : Sph (vertexLink K X v) (linkGram z)) {p : body K X} (hp : p ∈ cornerNhd K X v e) :
    cornerVec z v e p.1 =
      √(gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1)) •
        (cornerDir z v e ξ₀ p).1 := by
  by_cases h : cornerVec z v e p.1 = 0
  · have g : gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1) = 0 := by
      rw [h, gramForm_zero_left]
    rw [g, Real.sqrt_zero, zero_smul, h]
  · have g := gramForm_linkGram_pos z h
    have k : (cornerDir z v e ξ₀ p).1 =
        (√(gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1)))⁻¹ •
          cornerVec z v e p.1 := by
      have hh : cornerVec z v e p.1 ≠ 0 ∧ cornerVec z v e p.1 ∈ (vertexLink K X v).cone :=
        ⟨h, cornerVec_mem_cone hz he hp⟩
      unfold cornerDir
      rw [dif_pos hh]
    rw [k, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 g).ne', one_smul]

/-- The distance from the corner, and its hyperbolic functions. -/
theorem corner_radius (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) (p : body K X) :
    0 ≤ bodyLen z c p ∧ 0 < bodyForm z p.1 p.1 ∧
      Real.cosh (bodyLen z c p) = bodyForm z p.1 (cornerPt v e) / √(bodyForm z p.1 p.1) ∧
      Real.sinh (bodyLen z c p) =
        √(gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1)) /
          √(bodyForm z p.1 p.1) := by
  obtain ⟨p1, p2, p3⟩ := body_coords p
  have n1 := one_le_bodyForm z p
  have n0 : 0 < bodyForm z p.1 p.1 := by linarith
  have g0 := gramForm_linkGram_nonneg z (cornerVec z v e p.1)
  have k := bodyForm_eq_corner (z := z) (v := v) he p3 p3 p2 p2
  have a0 : 0 < bodyForm z p.1 (cornerPt v e) := by
    rw [bodyForm_corner he p3]
    have C1 := Real.one_le_cosh z
    have t1 := mul_nonneg (sub_nonneg.2 C1) (sub_nonneg.2 (p1 v).2)
    have t2 : 0 ≤ Real.sinh z ^ 2 * ∑ j, |p.1.2 j - e j| :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    linarith
  have cc : bodyForm z c.1 c.1 = 1 := by
    have c3 := (body_coords c).2.2
    have k := bodyForm_corner (z := z) (v := v) he c3
    rw [← hc] at k
    rw [k, hc]
    show Real.cosh z - (Real.cosh z - 1) * (Pi.single v 1 : V → ℝ) v +
      Real.sinh z ^ 2 * ∑ j, |e j - e j| = 1
    rw [Pi.single_eq_same, Finset.sum_eq_zero fun j _ => by rw [sub_self, abs_zero]]
    ring
  have len : bodyLen z c p = Real.arcosh (bodyForm z p.1 (cornerPt v e) / √(bodyForm z p.1 p.1)) := by
    unfold bodyLen
    rw [cc, one_mul, bodyForm_comm z c.1 p.1, hc]
  obtain ⟨r1, r2⟩ := arcosh_div_sqrt n0 a0 (Real.sqrt_nonneg
    (gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1))) (by
      rw [Real.sq_sqrt g0, k]
      ring)
  rw [len]
  exact ⟨Real.arcosh_nonneg r1, n0, Real.cosh_arcosh r1, r2⟩

theorem cornerVec_ne_zero (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) {p : body K X} (h : bodyLen z c p ≠ 0) :
    cornerVec z v e p.1 ≠ 0 := by
  intro k
  obtain ⟨r0, -, -, r3⟩ := corner_radius (z := z) he hc p
  rw [k, gramForm_zero_left, Real.sqrt_zero, zero_div] at r3
  exact h (Real.sinh_eq_zero.1 r3)

/-- The law of cosines at the corner. -/
theorem corner_law (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) (ξ₀ : Sph (vertexLink K X v) (linkGram z)) {p q : body K X}
    (hp : p ∈ cornerNhd K X v e) (hq : q ∈ cornerNhd K X v e) :
    bodyLen z p q = hypLaw (bodyLen z c p) (bodyLen z c q)
      (Sph.len (cornerDir z v e ξ₀ p) (cornerDir z v e ξ₀ q)) := by
  obtain ⟨-, n1, c1, s1⟩ := corner_radius (z := z) he hc p
  obtain ⟨-, -, c2, s2⟩ := corner_radius (z := z) he hc q
  obtain ⟨-, p2, p3⟩ := body_coords p
  obtain ⟨-, q2, q3⟩ := body_coords q
  have b := abs_le.1 (abs_gramForm_linkGram_le z (cornerDir z v e ξ₀ p).2.2
    (cornerDir z v e ξ₀ q).2.2)
  have g : gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e q.1) =
      √(gramForm (linkGram z) (cornerVec z v e p.1) (cornerVec z v e p.1)) *
        (√(gramForm (linkGram z) (cornerVec z v e q.1) (cornerVec z v e q.1)) *
          gramForm (linkGram z) (cornerDir z v e ξ₀ p).1 (cornerDir z v e ξ₀ q).1) := by
    rw [← gramForm_smul_right, ← gramForm_smul_left, ← cornerVec_eq hz he ξ₀ hp,
      ← cornerVec_eq hz he ξ₀ hq]
  unfold hypLaw hypCos Sph.len
  rw [Real.cos_arccos b.1 b.2, c1, c2, s1, s2]
  unfold bodyLen
  congr 1
  rw [Real.sqrt_mul n1.le, bodyForm_eq_corner (v := v) he p3 q3 p2 q2, g]
  ring

theorem cornerVec_ne_of_dir (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2)
    (ξ₀ : Sph (vertexLink K X v) (linkGram z)) {p : body K X} (hp : p ∈ cornerNhd K X v e)
    (h0 : cornerVec z v e p.1 ≠ 0) {a : V ⊕ W} :
    (cornerDir z v e ξ₀ p).1 a ≠ 0 ↔ cornerVec z v e p.1 a ≠ 0 := by
  have g := (Real.sqrt_pos.2 (gramForm_linkGram_pos z h0)).ne'
  have k := congrFun (cornerVec_eq hz he ξ₀ hp) a
  rw [Pi.smul_apply, smul_eq_mul] at k
  constructor
  · intro h h'
    rw [h'] at k
    exact (mul_ne_zero g h) k.symm
  · intro h h'
    rw [h', mul_zero] at k
    exact h k

/-- Cells at the corner and cells of the link. -/
theorem cell_dir (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2)
    (ξ₀ : Sph (vertexLink K X v) (linkGram z)) {p q : body K X} (hp : p ∈ cornerNhd K X v e)
    (hq : q ∈ cornerNhd K X v e) (h : bodyCell p q) (h0 : cornerVec z v e p.1 ≠ 0)
    (h0' : cornerVec z v e q.1 ≠ 0) :
    Sph.cell (cornerDir z v e ξ₀ p) (cornerDir z v e ξ₀ q) := by
  obtain ⟨s, hs, t, ht, h1, h2, h3⟩ := h
  have t1 : ∀ j, p.1.2 j ≠ e j → j ∈ t := fun j hj => by
    by_contra hn
    exact hj (corner_eq he hp (h3 j hn).2)
  have t2 : ∀ j, q.1.2 j ≠ e j → j ∈ t := fun j hj => by
    by_contra hn
    refine hj (corner_eq he hq ?_)
    rw [← (h3 j hn).1]
    exact (h3 j hn).2
  have m1 := mem_disjSum_of_ne (z := z) (v := v) (e := e) hz h1 t1
  have m2 := mem_disjSum_of_ne (z := z) (v := v) (e := e) hz h2 t2
  obtain ⟨i, hi⟩ : ∃ i, cornerVec z v e p.1 i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (funext hn)
  exact ⟨_, face_of_cell hs (h1 v hp.1.ne') ht ⟨i, m1 i hi⟩,
    fun a ha => m1 a ((cornerVec_ne_of_dir hz he ξ₀ hp h0).1 ha),
    fun a ha => m2 a ((cornerVec_ne_of_dir hz he ξ₀ hq h0').1 ha)⟩

theorem cell_of_dir (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2)
    (ξ₀ : Sph (vertexLink K X v) (linkGram z)) {p q : body K X} (hp : p ∈ cornerNhd K X v e)
    (hq : q ∈ cornerNhd K X v e) (h0 : cornerVec z v e p.1 ≠ 0)
    (h0' : cornerVec z v e q.1 ≠ 0)
    (h : Sph.cell (cornerDir z v e ξ₀ p) (cornerDir z v e ξ₀ q)) : bodyCell p q := by
  obtain ⟨f, ⟨-, f1, f2, f3⟩, h1, h2⟩ := h
  have key : ∀ (r : body K X), (∀ a, cornerVec z v e r.1 a ≠ 0 → a ∈ f) →
      (∀ b, r.1.1 b ≠ 0 → b ∈ insert v f.toLeft) ∧ ∀ j, j ∉ f.toRight → r.1.2 j = e j := by
    intro r hr
    refine ⟨fun b hb => ?_, fun j hj => ?_⟩
    · by_cases k : b = v
      · rw [k]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_toLeft.2 (hr _ ((cornerVec_inl_ne hz).2 ⟨k, hb⟩)))
    · by_contra k
      exact hj (Finset.mem_toRight.2 (hr _ ((cornerVec_inr_ne hz).2 k)))
  obtain ⟨p1, p2⟩ := key p fun a ha => h1 a ((cornerVec_ne_of_dir hz he ξ₀ hp h0).2 ha)
  obtain ⟨q1, q2⟩ := key q fun a ha => h2 a ((cornerVec_ne_of_dir hz he ξ₀ hq h0').2 ha)
  refine ⟨_, f2, f.toRight, f3, p1, q1, fun j hj => ⟨(p2 j hj).trans (q2 j hj).symm, ?_⟩⟩
  rw [p2 j hj]
  exact he j

theorem corner_star (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X} (hc : c.1 = cornerPt v e)
    {p : body K X} (hp : p ∈ cornerNhd K X v e) : bodyCell c p := by
  obtain ⟨s, hs, t, hv, ht, h1, h2⟩ := exists_cell he hp
  refine ⟨s, hs, t, ht, fun b hb => ?_, h1, fun j hj => ?_⟩
  · rw [hc] at hb
    by_cases k : b = v
    · rw [k]
      exact hv
    · exact absurd (Pi.single_eq_of_ne k 1 : (Pi.single v 1 : V → ℝ) b = 0) hb
  · have k : p.1.2 j = e j := by
      by_contra hn
      exact hj (h2 j hn)
    rw [hc, k]
    exact ⟨rfl, he j⟩

theorem corner_mem {c : body K X} (hc : c.1 = cornerPt v e) : c ∈ cornerNhd K X v e := by
  refine ⟨?_, fun j => ?_⟩
  · rw [hc]
    show 0 < (Pi.single v 1 : V → ℝ) v
    rw [Pi.single_eq_same]
    exact one_pos
  · rw [hc]
    show |e j - e j| < 2
    rw [sub_self, abs_zero]
    exact two_pos

theorem corner_radius_self (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) : bodyLen z c c = 0 := by
  by_contra h
  refine cornerVec_ne_zero he hc h (funext fun i => ?_)
  by_contra k
  rcases i with b | j
  · obtain ⟨k1, k2⟩ := (cornerVec_inl_ne hz).1 k
    rw [hc] at k2
    exact k2 (Pi.single_eq_of_ne k1 1 : (Pi.single v 1 : V → ℝ) b = 0)
  · have k1 := (cornerVec_inr_ne hz).1 k
    rw [hc] at k1
    exact k1 rfl

/-- In every direction there are points at each small distance from the corner. -/
theorem corner_point (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) (ξ₀ : Sph (vertexLink K X v) (linkGram z)) :
    ∃ ρ₀ > 0, ∀ (ξ : Sph (vertexLink K X v) (linkGram z)) (t : ℝ), 0 < t → t < ρ₀ →
      ∃ w ∈ cornerNhd K X v e, bodyLen z c w = t ∧ cornerDir z v e ξ₀ w = ξ := by
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cosh z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh z := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by
    rw [hC]
    exact Real.one_le_cosh z
  have C0 : 0 < C := by linarith
  have s0 : 0 < s := by
    rw [hs]
    exact Real.sinh_pos_iff.2 hz
  obtain ⟨M, hM⟩ : ∃ M, M = (C + 1) * ((Fintype.card V : ℝ) + Fintype.card W + 1) := ⟨_, rfl⟩
  have cV : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have cW : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have M0 : 0 < M := by
    rw [hM]
    positivity
  obtain ⟨q1, hq1⟩ : ∃ q, q = (C - 1) / s := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, q = s / C := ⟨_, rfl⟩
  obtain ⟨q3, hq3⟩ : ∃ q, q = 1 / s := ⟨_, rfl⟩
  obtain ⟨q4, hq4⟩ : ∃ q, q = 1 / (s * C) := ⟨_, rfl⟩
  have q10 : 0 ≤ q1 := by
    rw [hq1]
    exact div_nonneg (by linarith) s0.le
  have q20 : 0 ≤ q2 := by
    rw [hq2]
    positivity
  have q30 : 0 < q3 := by
    rw [hq3]
    positivity
  have q40 : 0 ≤ q4 := by
    rw [hq4]
    positivity
  have e3 : s * q3 = 1 := by
    rw [hq3]
    exact mul_one_div_cancel s0.ne'
  have e4 : s * C * q4 = 1 := by
    rw [hq4]
    exact mul_one_div_cancel (mul_pos s0 C0).ne'
  have e1 : (C - 1) * q3 = q1 := by
    rw [hq1, hq3]
    ring
  have e2 : s ^ 2 * q4 = q2 := by
    rw [hq2, hq4]
    field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = M * q1 + M * q2 + M * q3 + M * q4 := ⟨_, rfl⟩
  have Q0 : 0 < Q := by
    rw [hQ]
    have t1 := mul_nonneg M0.le q10
    have t2 := mul_nonneg M0.le q20
    have t3 := mul_pos M0 q30
    have t4 := mul_nonneg M0.le q40
    linarith
  refine ⟨Real.arsinh (1 / (2 * Q)), Real.arsinh_pos_iff.2 (by positivity), ?_⟩
  intro ξ t t0 t1
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sinh t := ⟨_, rfl⟩
  have T0 : 0 < T := by
    rw [hT]
    exact Real.sinh_pos_iff.2 t0
  have TQ : T * Q < 1 / 2 := by
    have k := Real.sinh_lt_sinh.2 t1
    rw [Real.sinh_arsinh, ← hT, lt_div_iff₀ (by positivity)] at k
    linarith
  -- the coordinates of the direction
  have x0 : ∀ i, 0 ≤ ξ.1 i := ξ.2.1.1
  have x1 : ∀ i, ξ.1 i ≤ C + 1 := fun i => by
    rw [hC]
    exact coord_le_of_gramForm_eq_one z ξ.2.2 i
  obtain ⟨f, ⟨-, f1, f2, f3⟩, f4⟩ : ∃ f ∈ (vertexLink K X v).faces, ∀ a, ξ.1 a ≠ 0 → a ∈ f := by
    rcases ξ.2.1.2 with h | h
    · have k := ξ.2.2
      rw [h, gramForm_zero_left] at k
      exact absurd k zero_ne_one
    · exact h
  have xv : ξ.1 (Sum.inl v) = 0 := by
    by_contra h
    exact f1 (Finset.mem_toLeft.2 (f4 _ h))
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ b, ξ.1 (Sum.inl b) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, ξ.1 (Sum.inr j) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg fun b _ => x0 _
  have B0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun b _ => x0 _
  have C2 : 0 < C + 1 := by linarith
  have A1 : A ≤ M := by
    have k : A ≤ Fintype.card V * (C + 1) := by
      rw [hA]
      exact sum_le_card_mul fun b => x1 _
    rw [hM]
    linarith [mul_nonneg cW C2.le]
  have B1 : B ≤ M := by
    have k : B ≤ Fintype.card W * (C + 1) := by
      rw [hB]
      exact sum_le_card_mul fun b => x1 _
    rw [hM]
    linarith [mul_nonneg cV C2.le]
  have x2 : ∀ i, ξ.1 i ≤ M := fun i => (x1 i).trans (by
    rw [hM]
    linarith [mul_nonneg cV C2.le, mul_nonneg cW C2.le])
  have t1' := mul_nonneg M0.le q10
  have t2' := mul_nonneg M0.le q20
  have t3' := mul_nonneg M0.le q30.le
  have t4' := mul_nonneg M0.le q40
  obtain ⟨m, hm⟩ : ∃ m, m = A * q1 + B * q2 := ⟨_, rfl⟩
  have m1 : m ≤ Q := by
    have k1 := mul_le_mul_of_nonneg_right A1 q10
    have k2 := mul_le_mul_of_nonneg_right B1 q20
    rw [hm, hQ]
    linarith
  have m3 : A * q3 ≤ Q := by
    have k1 := mul_le_mul_of_nonneg_right A1 q30.le
    rw [hQ]
    linarith
  have m4 : ∀ j, ξ.1 (Sum.inr j) * q4 ≤ Q := fun j => by
    have k1 := mul_le_mul_of_nonneg_right (x2 (Sum.inr j)) q40
    rw [hQ]
    linarith
  -- the factor of the coordinates
  obtain ⟨d, hd⟩ : ∃ d, d = Real.cosh t - T * m := ⟨_, rfl⟩
  have d1 : 1 / 2 < d := by
    have k := mul_le_mul_of_nonneg_left m1 T0.le
    have k1 := Real.one_le_cosh t
    rw [hd]
    linarith
  have d0 : 0 < d := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = T / d := ⟨_, rfl⟩
  have l0 : 0 < l := by
    rw [hl]
    exact div_pos T0 d0
  have lQ : l * Q < 1 := by
    rw [hl, div_mul_eq_mul_div, div_lt_one d0]
    linarith
  have a1 : l * (A * q3) < 1 := (mul_le_mul_of_nonneg_left m3 l0.le).trans_lt lQ
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, ∀ b, x b = l * q3 * ξ.1 (Sum.inl b) +
      if b = v then 1 - l * (A * q3) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : W → ℝ, ∀ j, δ j = l * (ξ.1 (Sum.inr j) * q4) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : W → ℝ, ∀ j, h j = e j + (1 - e j) * δ j := ⟨_, fun _ => rfl⟩
  have δ0 : ∀ j, 0 ≤ δ j := fun j => by
    rw [hδ]
    exact mul_nonneg l0.le (mul_nonneg (x0 _) q40)
  have δ1 : ∀ j, δ j < 1 := fun j => by
    rw [hδ]
    exact (mul_le_mul_of_nonneg_left (m4 j) l0.le).trans_lt lQ
  have hδ' : ∀ j, |h j - e j| = δ j := fun j => by
    rw [hh]
    rcases he j with k | k
    · rw [k]
      have k' : 0 + (1 - 0) * δ j - 0 = δ j := by ring
      rw [k', abs_of_nonneg (δ0 j)]
    · rw [k]
      have k' : 2 + (1 - 2) * δ j - 2 = -δ j := by ring
      rw [k', abs_neg, abs_of_nonneg (δ0 j)]
  have h02 : ∀ j, 0 ≤ h j ∧ h j ≤ 2 := fun j => by
    rw [hh]
    have k0 := δ0 j
    have k1 := δ1 j
    rcases he j with k | k
    · rw [k]
      constructor <;> linarith
    · rw [k]
      constructor <;> linarith
  have xv' : x v = 1 - l * (A * q3) := by
    rw [hx, xv, if_pos rfl]
    ring
  have xb : ∀ b, b ≠ v → x b = l * q3 * ξ.1 (Sum.inl b) := fun b hb => by
    rw [hx, if_neg hb, add_zero]
  have xn : ∀ b, 0 ≤ x b := fun b => by
    by_cases k : b = v
    · rw [k, xv']
      linarith
    · rw [xb b k]
      exact mul_nonneg (mul_pos l0 q30).le (x0 _)
  have xs : ∑ b, x b = 1 := by
    rw [Finset.sum_congr rfl fun b _ => hx b, Finset.sum_add_distrib, ← Finset.mul_sum, ← hA,
      Finset.sum_ite_eq' Finset.univ v fun _ => 1 - l * (A * q3), if_pos (Finset.mem_univ v)]
    ring
  have xf : ∀ b, x b ≠ 0 → b ∈ insert v f.toLeft := fun b hb => by
    by_cases k : b = v
    · rw [k]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_toLeft.2 (f4 _ fun k' => hb ?_))
      rw [xb b k, k', mul_zero]
  have mem : ((x, h) : (V → ℝ) × (W → ℝ)) ∈ body K X := by
    refine ⟨⟨xn, xs, _, f2, xf⟩, h02, fun t' hne h' b hb => ?_⟩
    have sub : t' ⊆ f.toRight := by
      intro j hj
      by_contra hn
      have k : ξ.1 (Sum.inr j) = 0 := by
        by_contra k
        exact hn (Finset.mem_toRight.2 (f4 _ k))
      have k1 : h j = e j := by
        rw [hh, hδ, k]
        ring
      obtain ⟨k2, k3⟩ := (h' j).1 hj
      have k2' : 0 < h j := k2
      have k3' : h j < 2 := k3
      rw [k1] at k2' k3'
      rcases he j with k | k
      · rw [k] at k2'
        exact lt_irrefl _ k2'
      · rw [k] at k3'
        exact lt_irrefl _ k3'
    exact ((X b).isRelLowerSet_faces (f3 (hne.mono sub) b (xf b hb))).2 sub hne
  obtain ⟨w, hw⟩ : ∃ w : body K X, w.1 = (x, h) := ⟨⟨_, mem⟩, rfl⟩
  have wn : w ∈ cornerNhd K X v e := by
    refine ⟨?_, fun j => ?_⟩
    · rw [hw]
      show 0 < x v
      rw [xv']
      linarith
    · rw [hw]
      show |h j - e j| < 2
      rw [hδ']
      linarith [δ1 j]
  have κ : cornerVec z v e w.1 = l • ξ.1 := by
    rw [hw]
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    rcases i with b | j
    · show (if b = v then 0 else Real.sinh z * x b) = _
      split_ifs with k
      · rw [k, xv, mul_zero]
      · rw [xb b k, ← hs]
        linear_combination l * ξ.1 (Sum.inl b) * e3
    · show Real.sinh z * Real.cosh z * |h j - e j| = _
      rw [hδ', hδ, ← hs, ← hC]
      linear_combination l * ξ.1 (Sum.inr j) * e4
  have g : gramForm (linkGram z) (cornerVec z v e w.1) (cornerVec z v e w.1) = l ^ 2 := by
    rw [κ, gramForm_smul_left, gramForm_smul_right, ξ.2.2]
    ring
  have α : bodyForm z w.1 (cornerPt v e) = Real.cosh t / d := by
    rw [bodyForm_corner he (body_coords w).2.2, hw]
    show Real.cosh z - (Real.cosh z - 1) * x v + Real.sinh z ^ 2 * ∑ j, |h j - e j| = _
    have sd : ∑ j, |h j - e j| = l * (B * q4) := by
      rw [Finset.sum_congr rfl fun j _ => (hδ' j).trans (hδ j), ← Finset.mul_sum,
        ← Finset.sum_mul, ← hB]
    rw [sd, xv', ← hC, ← hs]
    have k : C - (C - 1) * (1 - l * (A * q3)) + s ^ 2 * (l * (B * q4)) = 1 + l * m := by
      rw [hm]
      linear_combination l * A * e1 + l * B * e2
    rw [k, hl, eq_div_iff d0.ne', add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ d0.ne', hd]
    ring
  obtain ⟨p1, p2, p3⟩ := body_coords w
  obtain ⟨r0, n0, r1, -⟩ := corner_radius (z := z) he hc w
  have n : bodyForm z w.1 w.1 = (1 / d) ^ 2 := by
    rw [bodyForm_eq_corner (v := v) he p3 p3 p2 p2, g, α, hl]
    have k := Real.cosh_sq t
    rw [← hT] at k
    field_simp
    linarith
  refine ⟨w, wn, Real.cosh_injOn r0 t0.le ?_, Subtype.ext ?_⟩
  · rw [r1, n, Real.sqrt_sq (by positivity), α]
    field_simp
  · have k := cornerVec_eq hz he ξ₀ wn
    rw [g, Real.sqrt_sq l0.le, κ] at k
    exact (smul_right_injective _ l0.ne' k).symm

/-- **The chart at a corner.** -/
theorem isConeChart_corner (hz : 0 < z) (he : ∀ j, e j = 0 ∨ e j = 2) {c : body K X}
    (hc : c.1 = cornerPt v e) (ξ₀ : Sph (vertexLink K X v) (linkGram z))
    (d : MetricSpace (body K X)) (hd : IsBodyMetric K X z d)
    (dL : MetricSpace (Sph (vertexLink K X v) (linkGram z)))
    (hL : IsLinkMetric (vertexLink K X v) (linkGram z) dL) :
    ∃ ρ₀ > 0, @IsConeChart _ _ d dL bodyCell (bodyLen z) Sph.cell Sph.len hypLaw ρ₀
      {p | p ∈ cornerNhd K X v e ∧ bodyLen z c p < ρ₀} c (bodyLen z c) (cornerDir z v e ξ₀) := by
  obtain ⟨ρ₀, hρ, pt⟩ := corner_point (K := K) (X := X) hz he hc ξ₀
  refine ⟨ρ₀, hρ, @IsConeChart.mk _ _ d dL _ _ _ _ _ _ _ _ _ _ hd.isNear hL.isNear hL.le_pi
    (isLaw_hypLaw ρ₀) (fun ξ => ?_) (fun ξ η => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    ⟨⟨corner_mem hc, ?_⟩, corner_radius_self hz he hc⟩
    (fun p hp => ⟨(corner_radius (z := z) he hc p).1, hp.2⟩) (fun p hp => ⟨corner_star he hc hp.1, rfl⟩)
    (fun p hp q hq h => ⟨corner_law hz he hc ξ₀ hp.1 hq.1, fun r1 r2 =>
      cell_dir hz he ξ₀ hp.1 hq.1 h (cornerVec_ne_zero he hc r1)
        (cornerVec_ne_zero he hc r2)⟩)
    (fun p hp q hq r1 r2 h => cell_of_dir hz he ξ₀ hp.1 hq.1 (cornerVec_ne_zero he hc r1)
        (cornerVec_ne_zero he hc r2) h) (fun ξ t t0 t1 => ?_)⟩
  · constructor
    · rcases ξ.2.1.2 with h | ⟨s, hs, h⟩
      · have k := ξ.2.2
        rw [h, gramForm_zero_left] at k
        exact absurd k zero_ne_one
      · exact ⟨s, hs, h, h⟩
    · unfold Sph.len
      rw [ξ.2.2, Real.arccos_one]
  · rw [corner_radius_self hz he hc]
    exact hρ
  · obtain ⟨w, w1, w2, w3⟩ := pt ξ t t0 t1
    refine ⟨w, ⟨w1, ?_⟩, w2, w3⟩
    rw [w2]
    exact t1

end Chart

end SmoothCAT
