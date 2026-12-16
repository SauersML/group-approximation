import GroupApproximation.SmoothCAT.LinkMetric
import GroupApproximation.SmoothCAT.LocalIsometry
import GroupApproximation.SmoothCAT.Spherical
import GroupApproximation.SmoothCAT.SphericalPlane

/-!
# Part M3, first half: near a vertex the space is the cone over the link

Let `u` be a vertex of `L` and `p` the point of `Sph L G` at `u`. Every point near `p` has the form
`polarVec G u t ξ = cos t • p + sin t • liftVec G u ξ` for a point `ξ` of the link, where
`liftVec G u ξ` is the projection of `ξ` to the orthogonal complement of `p`.

* `gramForm_polar`: the inner product of two such points.
* `Sph.exists_polar_eq`: polar coordinates of a point.
* `Sph.isConeChart`: near `p` the cells are cones over the cells of the link (`ConeChart.lean`).
* `Sph.exists_ball_pole`: if the link is CAT(1), then so is a ball around `p`.
-/

open scoped Topology

namespace SmoothCAT

/-! ### Metrics of chains are unique -/

section Unique

variable {P : Type*} {cell : P → P → Prop} {len : P → P → ℝ}

theorem IsCutChainMetric.dist_le_dist {d d' : MetricSpace P} (h : IsCutChainMetric d cell len)
    (h' : IsCutChainMetric d' cell len) (x y : P) : d'.dist x y ≤ d.dist x y := by
  rcases lt_or_ge (d.dist x y) Real.pi with k | k
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb, c⟩ := h.chain x y k (d.dist x y + ε) (lt_add_of_pos_right _ hε)
    exact (@IsNearChainMetric.dist_le P d' cell len h'.isNear x y b c).trans hb.le
  · exact (h'.le_pi x y).trans k

theorem IsCutChainMetric.unique {d d' : MetricSpace P} (h : IsCutChainMetric d cell len)
    (h' : IsCutChainMetric d' cell len) : d = d' := by
  have e : d.dist = d'.dist := funext fun x => funext fun y =>
    le_antisymm (h'.dist_le_dist h x y) (h.dist_le_dist h' x y)
  exact MetricSpace.ext (congrArg Dist.mk e)

theorem IsSpherical.of_subsingleton {X : Type*} [MetricSpace X] (h : ∀ x y : X, x = y) :
    IsSpherical X := by
  have z : ∀ x y : X, dist x y = 0 := fun x y => by rw [h x y, dist_self]
  refine ⟨fun x y => ?_, fun x y _ s hs => ⟨x, ?_, ?_⟩, fun x y p _ _ q => ?_⟩
  · rw [z]
    exact Real.pi_pos.le
  · rw [z] at hs ⊢
    exact le_antisymm hs.1 hs.2
  · rw [z] at hs ⊢
    linarith [hs.1, hs.2]
  · rw [z p y, z x p, z x y]
    simp

end Unique

/-! ### Polar coordinates -/

section Polar

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem gramForm_single_left (G : Matrix U U ℝ) (u : U) (a : ℝ) (c : U → ℝ) :
    gramForm G (Pi.single u a) c = a * ∑ j, G u j * c j := by
  unfold gramForm
  rw [Finset.sum_eq_single u]
  · rw [Pi.single_eq_same, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne hi, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ u) h

theorem gramForm_single_right (G : Matrix U U ℝ) (u : U) (a : ℝ) (c : U → ℝ) :
    gramForm G c (Pi.single u a) = (∑ i, c i * G i u) * a := by
  unfold gramForm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single u]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ u) h

theorem gramForm_single_single (G : Matrix U U ℝ) (u : U) (a b : ℝ) :
    gramForm G (Pi.single u a) (Pi.single u b) = a * G u u * b := by
  rw [gramForm_single_left, Finset.sum_eq_single u]
  · rw [Pi.single_eq_same]
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ u) h

/-- The vector of length `1` at the vertex `u`. -/
noncomputable def poleVec (G : Matrix U U ℝ) (u : U) : U → ℝ := Pi.single u (√(G u u))⁻¹

theorem poleVec_same (G : Matrix U U ℝ) (u : U) : poleVec G u u = (√(G u u))⁻¹ :=
  Pi.single_eq_same u _

theorem poleVec_ne (G : Matrix U U ℝ) {u a : U} (h : a ≠ u) : poleVec G u a = 0 :=
  Pi.single_eq_of_ne h _

theorem poleVec_pos {G : Matrix U U ℝ} {u : U} (hN : 0 < G u u) : 0 < poleVec G u u := by
  rw [poleVec_same]
  exact inv_pos.2 (Real.sqrt_pos.2 hN)

theorem gramForm_poleVec {G : Matrix U U ℝ} {u : U} (hN : 0 < G u u) :
    gramForm G (poleVec G u) (poleVec G u) = 1 := by
  unfold poleVec
  rw [gramForm_single_single]
  have k : (√(G u u))⁻¹ * G u u * (√(G u u))⁻¹ = G u u * ((√(G u u))⁻¹ * (√(G u u))⁻¹) := by ring
  rw [k, ← mul_inv, Real.mul_self_sqrt hN.le, mul_inv_cancel₀ hN.ne']

theorem gramForm_linkMatrix {G : Matrix U U ℝ} {u : U} (hN : 0 < G u u) (c c' : U → ℝ) :
    gramForm (linkMatrix G u) c c' =
      gramForm G c c' - gramForm G c (poleVec G u) * gramForm G (poleVec G u) c' := by
  unfold poleVec
  rw [gramForm_single_left, gramForm_single_right]
  have k : (√(G u u))⁻¹ * (√(G u u))⁻¹ = (G u u)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hN.le]
  have e : (∑ i, c i * G i u) * (√(G u u))⁻¹ * ((√(G u u))⁻¹ * ∑ j, G u j * c' j) =
      (∑ i, c i * G i u) * (∑ j, G u j * c' j) * (G u u)⁻¹ := by
    rw [← k]
    ring
  rw [e, Finset.sum_mul_sum, Finset.sum_mul]
  unfold gramForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold linkMatrix
  ring

/-- The projection to the orthogonal complement of the vector at `u`. -/
noncomputable def liftVec (G : Matrix U U ℝ) (u : U) (v : U → ℝ) : U → ℝ :=
  v + (-gramForm G v (poleVec G u)) • poleVec G u

/-- The point with the distance `t` from the vertex `u`, in the direction `v`. -/
noncomputable def polarVec (G : Matrix U U ℝ) (u : U) (t : ℝ) (v : U → ℝ) : U → ℝ :=
  Real.cos t • poleVec G u + Real.sin t • liftVec G u v

theorem liftVec_ne (G : Matrix U U ℝ) {u a : U} (h : a ≠ u) (v : U → ℝ) :
    liftVec G u v a = v a := by
  unfold liftVec
  rw [Pi.add_apply, Pi.smul_apply, poleVec_ne G h, smul_zero, add_zero]

theorem liftVec_smul (G : Matrix U U ℝ) (u : U) (s : ℝ) (v : U → ℝ) :
    liftVec G u (s • v) = s • liftVec G u v := by
  unfold liftVec
  rw [gramForm_smul_left, smul_add, smul_smul]
  congr 2
  ring

theorem liftVec_add_pole {G : Matrix U U ℝ} {u : U} (hN : 0 < G u u) (s : ℝ) (v : U → ℝ) :
    liftVec G u (v + s • poleVec G u) = liftVec G u v := by
  unfold liftVec
  rw [gramForm_add_left, gramForm_smul_left, gramForm_poleVec hN]
  module

theorem gramForm_lift_pole {G : Matrix U U ℝ} {u : U} (hN : 0 < G u u) (v : U → ℝ) :
    gramForm G (liftVec G u v) (poleVec G u) = 0 := by
  unfold liftVec
  rw [gramForm_add_left, gramForm_smul_left, gramForm_poleVec hN]
  ring

theorem gramForm_lift {G : Matrix U U ℝ} {u : U} (hG : ∀ a b, G a b = G b a) (hN : 0 < G u u)
    (v w : U → ℝ) : gramForm G (liftVec G u v) (liftVec G u w) = gramForm (linkMatrix G u) v w := by
  have e : gramForm G (liftVec G u v) (liftVec G u w) = gramForm G (liftVec G u v) w := by
    have k : liftVec G u w = w + (-gramForm G w (poleVec G u)) • poleVec G u := rfl
    rw [k, gramForm_add_right, gramForm_smul_right, gramForm_lift_pole hN, mul_zero, add_zero]
  rw [e, gramForm_linkMatrix hN]
  unfold liftVec
  rw [gramForm_add_left, gramForm_smul_left]
  ring

theorem gramForm_pole_polar {G : Matrix U U ℝ} {u : U} (hG : ∀ a b, G a b = G b a)
    (hN : 0 < G u u) (t : ℝ) (v : U → ℝ) :
    gramForm G (poleVec G u) (polarVec G u t v) = Real.cos t := by
  unfold polarVec
  rw [gramForm_add_right, gramForm_smul_right, gramForm_smul_right, gramForm_poleVec hN,
    gramForm_comm hG (poleVec G u), gramForm_lift_pole hN]
  ring

theorem gramForm_polar {G : Matrix U U ℝ} {u : U} (hG : ∀ a b, G a b = G b a) (hN : 0 < G u u)
    (t t' : ℝ) (v w : U → ℝ) : gramForm G (polarVec G u t v) (polarVec G u t' w) =
      Real.cos t * Real.cos t' + Real.sin t * Real.sin t' * gramForm (linkMatrix G u) v w := by
  have k : polarVec G u t v = Real.cos t • poleVec G u + Real.sin t • liftVec G u v := rfl
  rw [k, gramForm_add_left, gramForm_smul_left, gramForm_smul_left, gramForm_pole_polar hG hN]
  unfold polarVec
  rw [gramForm_add_right, gramForm_smul_right, gramForm_smul_right, gramForm_lift_pole hN,
    gramForm_lift hG hN]
  ring

theorem polarVec_ne (G : Matrix U U ℝ) {u a : U} (h : a ≠ u) (t : ℝ) (v : U → ℝ) :
    polarVec G u t v a = Real.sin t * v a := by
  unfold polarVec
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, poleVec_ne G h, liftVec_ne G h, smul_zero,
    zero_add, smul_eq_mul]

theorem polarVec_same (G : Matrix U U ℝ) {u : U} (t : ℝ) {v : U → ℝ} (h : v u = 0) :
    polarVec G u t v u =
      poleVec G u u * (Real.cos t - Real.sin t * gramForm G v (poleVec G u)) := by
  unfold polarVec liftVec
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
  ring

theorem polarVec_zero (G : Matrix U U ℝ) (u : U) (v : U → ℝ) : polarVec G u 0 v = poleVec G u := by
  unfold polarVec
  rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

/-! ### The link of a vertex -/

variable {L : Cx U} {G : Matrix U U ℝ} {u : U}

theorem IsGram.diag_pos (h : IsGram L G) (hu : {u} ∈ L.faces) : 0 < G u u := by
  have k := h.pos {u} hu (Pi.single u 1) (fun a ha => by
    rw [Finset.mem_singleton]
    by_contra hn
    exact ha (Pi.single_eq_of_ne hn 1)) (fun h0 => by
    have k := congrFun h0 u
    rw [Pi.single_eq_same] at k
    exact one_ne_zero k)
  rwa [gramForm_single_single, one_mul, mul_one] at k

theorem IsGram.link (h : IsGram L G) (hu : {u} ∈ L.faces) :
    IsGram (linkCx L u) (linkMatrix G u) where
  symm a b := by
    unfold linkMatrix
    rw [h.symm a b, h.symm a u, h.symm u b, mul_comm (G u a)]
  pos t ht c hc hne := by
    have hN := h.diag_pos hu
    obtain ⟨t0, t1, t2⟩ := ht
    rw [← gramForm_lift h.symm hN]
    refine h.pos _ t2 _ (fun a ha => ?_) fun h0 => hne (funext fun a => ?_)
    · by_cases hau : a = u
      · rw [hau]
        exact Finset.mem_insert_self _ _
      · rw [liftVec_ne G hau] at ha
        exact Finset.mem_insert_of_mem (hc a ha)
    · by_cases hau : a = u
      · by_contra k
        exact t1 (hau ▸ hc a k)
      · rw [← liftVec_ne G hau c, h0]

namespace Sph

/-- The point at the vertex `u`. -/
noncomputable def pole (h : IsGram L G) (hu : {u} ∈ L.faces) : Sph L G :=
  ⟨poleVec G u, ⟨fun a => by
      by_cases hau : a = u
      · rw [hau]
        exact (poleVec_pos (h.diag_pos hu)).le
      · rw [poleVec_ne G hau],
    Or.inr ⟨{u}, hu, fun a ha => by
      rw [Finset.mem_singleton]
      by_contra hau
      exact ha (poleVec_ne G hau)⟩⟩, gramForm_poleVec (h.diag_pos hu)⟩

theorem link_same (ξ : Sph (linkCx L u) (linkMatrix G u)) : ξ.1 u = 0 := by
  obtain ⟨t, ht, k⟩ := ξ.exists_face
  by_contra hne
  exact ht.2.1 (k u hne)

/-- The vertex lies in a common simplex with every point that has a positive coordinate there. -/
theorem cell_pole (h : IsGram L G) (hu : {u} ∈ L.faces) {c : Sph L G} (hc : 0 < c.1 u) :
    cell (pole h hu) c := by
  obtain ⟨s, hs, k⟩ := c.exists_face
  refine ⟨s, hs, fun a ha => ?_, k⟩
  by_cases hau : a = u
  · rw [hau]
    exact k u hc.ne'
  · exact absurd (poleVec_ne G hau) ha

/-- The point `polarVec t ξ` has the distance `t` from the vertex, in their simplex. -/
theorem len_pole (h : IsGram L G) (hu : {u} ∈ L.faces) {c : Sph L G} {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ Real.pi) {v : U → ℝ} (e : c.1 = polarVec G u t v) : len (pole h hu) c = t := by
  show Real.arccos (gramForm G (poleVec G u) c.1) = t
  rw [e, gramForm_pole_polar h.symm (h.diag_pos hu), Real.arccos_cos t0 t1]

/-- **Polar coordinates.** Every point `c` with a positive coordinate at `u` that is not the vertex
has a direction. -/
theorem exists_polar_eq (h : IsGram L G) (hu : {u} ∈ L.faces) (c : Sph L G) (hc : 0 < c.1 u)
    (hne : c ≠ pole h hu) :
    ∃ ξ : Sph (linkCx L u) (linkMatrix G u), c.1 = polarVec G u (len (pole h hu) c) ξ.1 := by
  have hN := h.diag_pos hu
  obtain ⟨s, hs, k⟩ := c.exists_face
  have us : u ∈ s := k u hc.ne'
  have pc := cell_pole h hu hc
  obtain ⟨r, hr⟩ : ∃ r, r = len (pole h hu) c := ⟨_, rfl⟩
  have C1 : Real.cos r = gramForm G c.1 (poleVec G u) := by
    rw [hr, cos_len h pc, gramForm_comm h.symm]
    rfl
  have S0 : 0 ≤ Real.sin r := by
    rw [hr]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (len_nonneg _ _) (len_le_pi _ _)
  have sq : gramForm G (liftVec G u c.1) (liftVec G u c.1) = Real.sin r ^ 2 := by
    rw [gramForm_lift h.symm hN, gramForm_linkMatrix hN, c.2.2, gramForm_comm h.symm (poleVec G u),
      ← C1]
    linear_combination -(Real.sin_sq_add_cos_sq r)
  have dec : c.1 = Real.cos r • poleVec G u + liftVec G u c.1 := by
    unfold liftVec
    rw [← C1]
    module
  have l0 : liftVec G u c.1 ≠ 0 := by
    intro h0
    rw [h0, add_zero] at dec
    have k1 : Real.cos r ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq r
      rw [← sq, h0, gramForm_zero_left] at this
      linarith
    have k2 : 0 < Real.cos r := by
      have := congrFun dec u
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [this] at hc
      by_contra hn
      exact absurd hc (not_lt.2
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (poleVec_pos hN).le))
    have k3 : Real.cos r = 1 := by nlinarith [Real.cos_le_one r]
    rw [k3, one_smul] at dec
    exact hne (Subtype.ext dec)
  have S1 : 0 < Real.sin r := by
    refine lt_of_le_of_ne S0 fun e => ?_
    have : 0 < gramForm G (liftVec G u c.1) (liftVec G u c.1) := by
      refine h.pos s hs _ (fun a ha => ?_) l0
      by_cases hau : a = u
      · rwa [hau]
      · rw [liftVec_ne G hau] at ha
        exact k a ha
    rw [sq, ← e] at this
    norm_num at this
  obtain ⟨v, hv⟩ : ∃ v, v = Function.update c.1 u 0 := ⟨_, rfl⟩
  have vu : v u = 0 := by
    rw [hv]
    exact Function.update_self _ _ _
  have va : ∀ a, a ≠ u → v a = c.1 a := fun a ha => by
    rw [hv]
    exact Function.update_of_ne ha _ _
  have ev : v = c.1 + (-(c.1 u / poleVec G u u)) • poleVec G u := by
    funext a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hau : a = u
    · rw [hau, vu]
      rw [neg_mul, div_mul_cancel₀ _ (poleVec_pos hN).ne', add_neg_cancel]
    · rw [va a hau, poleVec_ne G hau, mul_zero, add_zero]
  have lv : liftVec G u v = liftVec G u c.1 := by
    rw [ev, liftVec_add_pole hN]
  have v2 : gramForm (linkMatrix G u) v v = Real.sin r ^ 2 := by
    rw [← gramForm_lift h.symm hN, lv, sq]
  have v0 : v ≠ 0 := by
    intro h0
    rw [h0, gramForm_zero_left] at v2
    exact (pow_pos S1 2).ne v2
  have sv : ∀ a, v a ≠ 0 → a ∈ s.erase u := by
    intro a ha
    have hau : a ≠ u := by
      rintro rfl
      exact ha vu
    rw [va a hau] at ha
    exact Finset.mem_erase.2 ⟨hau, k a ha⟩
  have ne : (s.erase u).Nonempty := by
    by_contra hn
    refine v0 (funext fun a => ?_)
    by_contra ha
    exact hn ⟨a, sv a ha⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Sph (linkCx L u) (linkMatrix G u), ξ.1 = (Real.sin r)⁻¹ • v := by
    refine ⟨⟨(Real.sin r)⁻¹ • v, ⟨fun a => ?_, Or.inr ⟨s.erase u, ⟨ne, Finset.notMem_erase u s, ?_⟩,
      fun a ha => sv a fun k => ha ?_⟩⟩, ?_⟩, rfl⟩
    · rw [Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.2 S0) ?_
      by_cases hau : a = u
      · rw [hau, vu]
      · rw [va a hau]
        exact c.2.1.1 a
    · rwa [Finset.insert_erase us]
    · rw [Pi.smul_apply, k, smul_zero]
    · rw [gramForm_smul_left, gramForm_smul_right, v2]
      have := S1.ne'
      field_simp
  refine ⟨ξ, ?_⟩
  rw [← hr]
  unfold polarVec
  rw [hξ, liftVec_smul, smul_smul, mul_inv_cancel₀ S1.ne', one_smul, lv]
  exact dec

/-- Two points in a simplex with the vertex `u` have directions in a simplex of the link. -/
theorem cell_dir {c c' : Sph L G} (hcc : cell c c') (cu : 0 < c.1 u) {r r' : ℝ}
    (hr : Real.sin r ≠ 0) (hr' : Real.sin r' ≠ 0) {ξ ξ' : Sph (linkCx L u) (linkMatrix G u)}
    (e : c.1 = polarVec G u r ξ.1) (e' : c'.1 = polarVec G u r' ξ'.1) : cell ξ ξ' := by
  obtain ⟨s, hs, k, k'⟩ := hcc
  have us : u ∈ s := k u cu.ne'
  have sub : ∀ (w : Sph L G) (t : ℝ) (η : Sph (linkCx L u) (linkMatrix G u)), Real.sin t ≠ 0 →
      w.1 = polarVec G u t η.1 → (∀ a, w.1 a ≠ 0 → a ∈ s) → ∀ a, η.1 a ≠ 0 → a ∈ s.erase u := by
    intro w t η ht ew hw a ha
    have hau : a ≠ u := by
      rintro rfl
      exact ha (link_same η)
    refine Finset.mem_erase.2 ⟨hau, hw a ?_⟩
    rw [ew, polarVec_ne G hau]
    exact mul_ne_zero ht ha
  have m := sub c r ξ hr e k
  have ne : (s.erase u).Nonempty := by
    by_contra hn
    refine ξ.ne_zero (funext fun a => ?_)
    by_contra ha
    exact hn ⟨a, m a ha⟩
  exact ⟨s.erase u, ⟨ne, Finset.notMem_erase u s, by rwa [Finset.insert_erase us]⟩, m,
    sub c' r' ξ' hr' e' k'⟩

/-- Two points whose directions lie in a simplex of the link lie in a simplex. -/
theorem cell_of_dir {c c' : Sph L G} {r r' : ℝ} {ξ ξ' : Sph (linkCx L u) (linkMatrix G u)}
    (e : c.1 = polarVec G u r ξ.1) (e' : c'.1 = polarVec G u r' ξ'.1) (hcc : cell ξ ξ') :
    cell c c' := by
  obtain ⟨t, ht, m, m'⟩ := hcc
  have sub : ∀ (w : Sph L G) (s : ℝ) (η : Sph (linkCx L u) (linkMatrix G u)),
      w.1 = polarVec G u s η.1 → (∀ a, η.1 a ≠ 0 → a ∈ t) → ∀ a, w.1 a ≠ 0 → a ∈ insert u t := by
    intro w s η ew hη a ha
    by_cases hau : a = u
    · rw [hau]
      exact Finset.mem_insert_self _ _
    · rw [ew, polarVec_ne G hau] at ha
      exact Finset.mem_insert_of_mem (hη a (right_ne_zero_of_mul ha))
  exact ⟨insert u t, ht.2.2, sub c r ξ e m, sub c' r' ξ' e' m'⟩

/-- **Near a vertex the cells are cones over the cells of the link.** -/
theorem isConeChart (h : IsGram L G) (hu : {u} ∈ L.faces) (d : MetricSpace (Sph L G))
    (hd : IsLinkMetric L G d) (d' : MetricSpace (Sph (linkCx L u) (linkMatrix G u)))
    (hd' : IsLinkMetric (linkCx L u) (linkMatrix G u) d') {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (hpt : ∀ t, 0 < t → t < ε → ∀ ξ : Sph (linkCx L u) (linkMatrix G u),
      ∃ w : Sph L G, w.1 = polarVec G u t ξ.1 ∧ 0 < w.1 u)
    {dir : Sph L G → Sph (linkCx L u) (linkMatrix G u)}
    (hdir : ∀ c, 0 < c.1 u → c.1 = polarVec G u (len (pole h hu) c) (dir c).1) :
    IsConeChart (P := Sph L G) (L := Sph (linkCx L u) (linkMatrix G u)) cell len cell len sphDist ε
      {c | 0 < c.1 u ∧ len (pole h hu) c < ε} (pole h hu) (len (pole h hu)) dir := by
  have hN := h.diag_pos hu
  have pi3 := Real.pi_gt_three
  have sn : ∀ t : ℝ, 0 ≤ t → t ≠ 0 → t < ε → Real.sin t ≠ 0 := fun t h0 h1 h2 =>
    (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm h1)) (by linarith)).ne'
  refine
    { near := IsCutChainMetric.isNear hd
      nearL := IsCutChainMetric.isNear hd'
      le_pi := IsCutChainMetric.le_pi hd'
      law := isLaw_sphDist (by linarith)
      reflL := fun ξ => ⟨cell_refl ξ, len_self ξ⟩
      lenL_mem := fun ξ η => ⟨len_nonneg ξ η, len_le_pi ξ η⟩
      apex := ⟨⟨poleVec_pos hN, (len_self (pole h hu)).trans_lt ε0⟩, len_self _⟩
      rad := fun c hc => ⟨len_nonneg _ c, hc.2⟩
      star := fun c hc => ⟨cell_pole h hu hc.1, rfl⟩
      len_eq := fun c hc c' hc' hcc => ?_
      cell_of := fun c hc c' hc' _ _ hcc => cell_of_dir (hdir c hc.1) (hdir c' hc'.1) hcc
      point := fun ξ t t0 t1 => ?_ }
  · have cl : len (pole h hu) c ≠ 0 → len (pole h hu) c' ≠ 0 → cell (dir c) (dir c') :=
      fun h0 h0' => cell_dir hcc hc.1 (sn _ (len_nonneg _ _) h0 hc.2)
        (sn _ (len_nonneg _ _) h0' hc'.2) (hdir c hc.1) (hdir c' hc'.1)
    refine ⟨?_, cl⟩
    have B := (congrArg₂ (gramForm G) (hdir c hc.1) (hdir c' hc'.1)).trans
      (gramForm_polar h.symm hN _ _ _ _)
    show Real.arccos (gramForm G c.1 c'.1) = Real.arccos
      (Real.cos (len (pole h hu) c) * Real.cos (len (pole h hu) c') +
        Real.sin (len (pole h hu) c) * Real.sin (len (pole h hu) c') *
          Real.cos (len (dir c) (dir c')))
    by_cases z : Real.sin (len (pole h hu) c) * Real.sin (len (pole h hu) c') = 0
    · rw [B, z, zero_mul, zero_mul]
    · have r1 : len (pole h hu) c ≠ 0 := fun k => z (by rw [k, Real.sin_zero, zero_mul])
      have r2 : len (pole h hu) c' ≠ 0 := fun k => z (by rw [k, Real.sin_zero, mul_zero])
      rw [cos_len (h.link hu) (cl r1 r2), B]
  · obtain ⟨w, w1, w2⟩ := hpt t t0 t1 ξ
    have l := len_pole h hu t0.le (by linarith) w1
    refine ⟨w, ⟨w2, l.trans_lt t1⟩, l, Subtype.ext (funext fun a => ?_)⟩
    have k := hdir w w2
    rw [l, w1] at k
    by_cases hau : a = u
    · rw [hau, link_same, link_same]
    · have k1 := congrFun k a
      rw [polarVec_ne G hau, polarVec_ne G hau] at k1
      exact (mul_left_cancel₀ (sn t t0.le t0.ne' t1) k1).symm

/-- The points `polarVec G u t ξ` with small `t` belong to `Sph L G`. -/
theorem exists_pt (h : IsGram L G) (hu : {u} ∈ L.faces) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ t, 0 < t → t < ε → ∀ ξ : Sph (linkCx L u) (linkMatrix G u),
      ∃ w : Sph L G, w.1 = polarVec G u t ξ.1 ∧ 0 < w.1 u := by
  have hN := h.diag_pos hu
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ ξ : Sph (linkCx L u) (linkMatrix G u),
      |gramForm G ξ.1 (poleVec G u)| ≤ M := by
    letI : TopologicalSpace (Sph (linkCx L u) (linkMatrix G u)) := Sph.top
    haveI : CompactSpace (Sph (linkCx L u) (linkMatrix G u)) := Sph.compactSpace (h.link hu)
    have c : Continuous fun ξ : Sph (linkCx L u) (linkMatrix G u) =>
        gramForm G ξ.1 (poleVec G u) :=
      (continuous_gramForm G).comp (continuous_val.prodMk continuous_const)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact ⟨M, fun ξ => hM ξ (Set.mem_univ ξ)⟩
  have M0 : (0 : ℝ) < 2 * (|M| + 1) := by positivity
  refine ⟨min 1 (1 / (2 * (|M| + 1))), lt_min one_pos (by positivity), min_le_left _ _,
    fun t t0 t1 ξ => ?_⟩
  have t2 := t1.le.trans (min_le_left _ _)
  have t3 : t * (2 * (|M| + 1)) ≤ 1 := by
    have := t1.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ M0] at this
  have s0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi t0.le (by linarith [Real.pi_gt_three])
  have c0 : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have b0 : gramForm G ξ.1 (poleVec G u) ≤ |M| :=
    (le_abs_self _).trans ((hM ξ).trans (le_abs_self M))
  have pos : 0 < Real.cos t - Real.sin t * gramForm G ξ.1 (poleVec G u) := by
    have k1 : Real.sin t * gramForm G ξ.1 (poleVec G u) ≤ t * |M| :=
      (mul_le_mul_of_nonneg_left b0 s0).trans
        (mul_le_mul_of_nonneg_right (Real.sin_le t0.le) (abs_nonneg M))
    have k2 : t ^ 2 ≤ t := by
      rw [sq]
      exact mul_le_of_le_one_right t0.le t2
    linarith
  have pu : 0 < polarVec G u t ξ.1 u := by
    rw [polarVec_same G t (link_same ξ)]
    exact mul_pos (poleVec_pos hN) pos
  obtain ⟨s, hs, k⟩ := ξ.exists_face
  refine ⟨⟨polarVec G u t ξ.1, ⟨fun a => ?_, Or.inr ⟨insert u s, hs.2.2, fun a ha => ?_⟩⟩, ?_⟩,
    rfl, pu⟩
  · by_cases hau : a = u
    · rw [hau]
      exact pu.le
    · rw [polarVec_ne G hau]
      exact mul_nonneg s0 (ξ.2.1.1 a)
  · by_cases hau : a = u
    · rw [hau]
      exact Finset.mem_insert_self _ _
    · rw [polarVec_ne G hau] at ha
      exact Finset.mem_insert_of_mem (k a (right_ne_zero_of_mul ha))
  · rw [gramForm_polar h.symm hN, ξ.2.2]
    linear_combination Real.sin_sq_add_cos_sq t

/-- **Near a vertex.** If the link of the vertex `u` is CAT(1), then so is a ball around the point
at `u`. -/
theorem exists_ball_pole (h : IsGram L G) (hu : {u} ∈ L.faces)
    (hl : LinkIsSpherical (linkCx L u) (linkMatrix G u)) (d : MetricSpace (Sph L G))
    (hd : IsLinkMetric L G d) (htop : d.toUniformSpace.toTopologicalSpace = Sph.top) :
    ∃ ε > 0, IsSpherical (Metric.ball (pole h hu) ε) := by
  have hN := h.diag_pos hu
  obtain ⟨ε, ε0, ε1, hpt⟩ := exists_pt h hu
  -- a ball on which polar coordinates exist
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, Metric.ball (pole h hu) δ ⊆
      {c | 0 < c.1 u ∧ len (pole h hu) c < ε} := by
    refine Metric.isOpen_iff.1 ?_ _ ⟨poleVec_pos hN, (len_self (pole h hu)).trans_lt ε0⟩
    rw [htop]
    letI : TopologicalSpace (Sph L G) := Sph.top
    exact (isOpen_lt continuous_const (continuous_coord u)).inter
      (isOpen_lt (continuous_len (pole h hu)) continuous_const)
  by_cases hem : IsEmpty (Sph (linkCx L u) (linkMatrix G u))
  · -- an isolated vertex
    refine ⟨δ, δ0, IsSpherical.of_subsingleton ?_⟩
    have k : ∀ c : Metric.ball (pole h hu) δ, c.1 = pole h hu := fun c => by
      by_contra hne
      obtain ⟨ξ, -⟩ := exists_polar_eq h hu c.1 (hδ c.2).1 hne
      exact hem.elim ξ
    exact fun x y => Subtype.ext ((k x).trans (k y).symm)
  obtain ⟨ξ₀⟩ := not_isEmpty_iff.1 hem
  obtain ⟨d', hd', -, -⟩ := linkMetricExists' (h.link hu)
  -- the direction
  obtain ⟨dir, hdir⟩ : ∃ dir : Sph L G → Sph (linkCx L u) (linkMatrix G u),
      ∀ c, 0 < c.1 u → c.1 = polarVec G u (len (pole h hu) c) (dir c).1 := by
    have k : ∀ c : Sph L G, ∃ ξ : Sph (linkCx L u) (linkMatrix G u),
        0 < c.1 u → c.1 = polarVec G u (len (pole h hu) c) ξ.1 := by
      intro c
      by_cases hc : 0 < c.1 u
      · by_cases hne : c = pole h hu
        · refine ⟨ξ₀, fun _ => ?_⟩
          rw [hne, len_self, polarVec_zero]
          rfl
        · obtain ⟨ξ, hξ⟩ := exists_polar_eq h hu c hc hne
          exact ⟨ξ, fun _ => hξ⟩
      · exact ⟨ξ₀, fun k => absurd k hc⟩
    choose dir hdir using k
    exact ⟨dir, hdir⟩
  have K := isConeChart h hu d hd d' hd' ε0 ε1 hpt hdir
  obtain ⟨R, hR⟩ : ∃ R, R = min δ 1 := ⟨_, rfl⟩
  have R0 : 0 < R := by
    rw [hR]
    exact lt_min δ0 one_pos
  have R1 : R ≤ 1 := by
    rw [hR]
    exact min_le_right _ _
  have R2 : Metric.ball (pole h hu) R ⊆ {c | 0 < c.1 u ∧ len (pole h hu) c < ε} := by
    refine (Metric.ball_subset_ball ?_).trans hδ
    rw [hR]
    exact min_le_left _ _
  have near : ∀ c : Metric.ball (pole h hu) (R / 3), dist (pole h hu) c.1 < R / 3 := fun c => by
    rw [dist_comm]
    exact c.2
  have mem : ∀ c : Metric.ball (pole h hu) (R / 3), len (pole h hu) c.1 < ε := fun c =>
    (R2 (Metric.ball_subset_ball (by linarith) c.2)).2
  have pi3 := Real.pi_gt_three
  refine ⟨R / 3, by linarith, IsSpherical.of_cone (hl d' hd')
    (fun x y => IsCutChainMetric.le_pi hd x.1 y.1) (fun c => len (pole h hu) c.1)
    (fun c => dir c.1) (fun c => len_nonneg _ _) (fun c => by linarith [mem c]) (fun x y => ?_)
    fun c t t0 t1 ξ => ?_⟩
  · have k : dist x y = sphDist (len (pole h hu) x.1) (len (pole h hu) y.1)
        (dist (dir x.1) (dir y.1)) := K.dist_eq R1 R2 (near x) (near y)
    rw [k, cos_sphDist]
  · rcases t0.eq_or_lt with z | z
    · refine ⟨⟨pole h hu, Metric.mem_ball_self (by linarith)⟩, ?_, fun k => absurd z.symm k⟩
      rw [← z]
      exact len_self _
    · obtain ⟨w, wN, w1, w2⟩ := K.point ξ t z (t1.trans_lt (mem c))
      have k1 := K.dist_apex_le wN
      have k2 := K.dist_apex R1 R2 (near c)
      have k3 := near c
      refine ⟨⟨w, ?_⟩, w1, fun _ => w2⟩
      rw [Metric.mem_ball, dist_comm]
      linarith

end Sph

end Polar

end SmoothCAT
