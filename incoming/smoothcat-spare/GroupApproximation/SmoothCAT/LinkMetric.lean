import GroupApproximation.SmoothCAT.ChainMetric
import GroupApproximation.SmoothCAT.Gram

/-!
# Part M2: the metric of a complex of spherical simplices

`Sph L G` is the realization of the complex `L` by spherical simplices with the Gram matrix `G`: the
vectors of length `1` in the cone over `L`. Two points of a simplex have the distance
`arccos (gramForm G c c')`.

* `IsGram.exists_lower`: on the simplices it is at least a constant times the square of the norm.
* `Sph.exists_arc`: two points of a simplex are joined by an arc in this simplex.
* `Sph.isCellular`: the conditions of `ChainMetric.lean`.
* `linkMetricExists`: PART M2.
-/

open scoped Topology

namespace SmoothCAT

/-! ### The bilinear form -/

section Form

variable {U : Type*} [Fintype U]

/-- The form on a combination of two vectors. -/
theorem gramForm_comb {G : Matrix U U ℝ} (h : ∀ a b, G a b = G b a) (s t : ℝ) (x y : U → ℝ) :
    gramForm G (s • x + t • y) (s • x + t • y) =
      s ^ 2 * gramForm G x x + 2 * s * t * gramForm G x y + t ^ 2 * gramForm G y y := by
  rw [gramForm_add_left, gramForm_add_right, gramForm_add_right]
  simp only [gramForm_smul_left, gramForm_smul_right]
  rw [gramForm_comm h y x]
  ring

theorem continuous_gramForm (G : Matrix U U ℝ) :
    Continuous fun p : (U → ℝ) × (U → ℝ) => gramForm G p.1 p.2 := by
  unfold gramForm
  fun_prop

theorem continuous_gramForm_self (G : Matrix U U ℝ) :
    Continuous fun c : U → ℝ => gramForm G c c :=
  (continuous_gramForm G).comp (continuous_id.prodMk continuous_id)

omit [Fintype U] in
theorem supp_comb {s : Finset U} {x y : U → ℝ} (hx : ∀ a, x a ≠ 0 → a ∈ s)
    (hy : ∀ a, y a ≠ 0 → a ∈ s) (p q : ℝ) : ∀ a, (p • x + q • y) a ≠ 0 → a ∈ s := by
  intro a ha
  by_contra hn
  have h1 : x a = 0 := by
    by_contra k
    exact hn (hx a k)
  have h2 : y a = 0 := by
    by_contra k
    exact hn (hy a k)
  refine ha ?_
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h1, h2, smul_zero, smul_zero, add_zero]

omit [Fintype U] in
theorem isClosed_supp (s : Finset U) : IsClosed {c : U → ℝ | ∀ a, c a ≠ 0 → a ∈ s} := by
  rw [Set.setOf_forall]
  refine isClosed_iInter fun a => ?_
  by_cases ha : a ∈ s
  · have e : {c : U → ℝ | c a ≠ 0 → a ∈ s} = Set.univ := Set.eq_univ_of_forall fun c _ => ha
    rw [e]
    exact isClosed_univ
  · have e : {c : U → ℝ | c a ≠ 0 → a ∈ s} = {c | c a = 0} := by
      ext c
      exact ⟨fun h => by_contra fun k => ha (h k), fun h k => absurd h k⟩
    rw [e]
    exact isClosed_eq (continuous_apply a) continuous_const

theorem exists_upper (G : Matrix U U ℝ) : ∃ M > 0, ∀ c : U → ℝ, gramForm G c c ≤ M * ‖c‖ ^ 2 := by
  have M0 : 0 ≤ ∑ a, ∑ b, |G a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  refine ⟨∑ a, ∑ b, |G a b| + 1, by linarith, fun c => ?_⟩
  have k : gramForm G c c ≤ (∑ a, ∑ b, |G a b|) * ‖c‖ ^ 2 := by
    unfold gramForm
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have ka : |c a| ≤ ‖c‖ := norm_le_pi_norm c a
    have kb : |c b| ≤ ‖c‖ := norm_le_pi_norm c b
    calc c a * G a b * c b ≤ |c a * G a b * c b| := le_abs_self _
      _ = |G a b| * (|c a| * |c b|) := by
        rw [abs_mul, abs_mul]
        ring
      _ ≤ |G a b| * (‖c‖ * ‖c‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ka kb (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = |G a b| * ‖c‖ ^ 2 := by ring
  linarith [sq_nonneg ‖c‖]

theorem isClosed_faces (L : Cx U) :
    IsClosed (⋃ s ∈ L.faces, {c : U → ℝ | ∀ a, c a ≠ 0 → a ∈ s}) :=
  (Set.toFinite L.faces).isClosed_biUnion fun s _ => isClosed_supp s

end Form

/-! ### Positive definite on each simplex -/

section Positive

variable {U : Type*} [Fintype U] {L : Cx U} {G : Matrix U U ℝ}

theorem IsGram.nonneg (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {c : U → ℝ}
    (hc : ∀ a, c a ≠ 0 → a ∈ s) : 0 ≤ gramForm G c c := by
  by_cases k : c = 0
  · rw [k, gramForm_zero_left]
  · exact (h.pos s hs c hc k).le

theorem IsGram.mem_Icc (h : IsGram L G) {s : Finset U} (hs : s ∈ L.faces) {x y : U → ℝ}
    (hx : ∀ a, x a ≠ 0 → a ∈ s) (hy : ∀ a, y a ≠ 0 → a ∈ s) (x1 : gramForm G x x = 1)
    (y1 : gramForm G y y = 1) : -1 ≤ gramForm G x y ∧ gramForm G x y ≤ 1 := by
  have k1 := h.nonneg hs (supp_comb hx hy 1 1)
  have k2 := h.nonneg hs (supp_comb hx hy 1 (-1))
  rw [gramForm_comb h.symm, x1, y1] at k1 k2
  constructor <;> linarith

theorem IsGram.exists_lower (h : IsGram L G) :
    ∃ κ > 0, ∀ s ∈ L.faces, ∀ c : U → ℝ, (∀ a, c a ≠ 0 → a ∈ s) →
      κ * ‖c‖ ^ 2 ≤ gramForm G c c := by
  have cp : IsCompact (Metric.sphere (0 : U → ℝ) 1 ∩
      ⋃ s ∈ L.faces, {c : U → ℝ | ∀ a, c a ≠ 0 → a ∈ s}) :=
    (isCompact_sphere _ _).inter_right (isClosed_faces L)
  obtain ⟨κ, κ0, hκ⟩ := cp.exists_forall_le' (continuous_gramForm_self G).continuousOn (a := 0)
    fun c hc => by
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨s, hs, k⟩ := Set.mem_iUnion₂.1 h2
      refine h.pos s hs c k fun h0 => ?_
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact zero_ne_one h1
  refine ⟨κ, κ0, fun s hs c hc => ?_⟩
  by_cases h0 : c = 0
  · rw [h0, gramForm_zero_left, norm_zero]
    simp
  have n0 : 0 < ‖c‖ := norm_pos_iff.2 h0
  have k : κ ≤ gramForm G (‖c‖⁻¹ • c) (‖c‖⁻¹ • c) := by
    refine hκ _ ⟨?_, Set.mem_iUnion₂.2 ⟨s, hs, fun a ha => hc a fun k => ha ?_⟩⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
    · rw [Pi.smul_apply, k, smul_zero]
  rw [gramForm_smul_left, gramForm_smul_right] at k
  calc κ * ‖c‖ ^ 2 ≤ ‖c‖⁻¹ * (‖c‖⁻¹ * gramForm G c c) * ‖c‖ ^ 2 :=
        mul_le_mul_of_nonneg_right k (sq_nonneg _)
    _ = gramForm G c c := by
        field_simp

end Positive

/-! ### The space -/

namespace Sph

variable {U : Type*} [Fintype U] {L : Cx U} {G : Matrix U U ℝ}

/-- The topology of `Sph L G` as a set of vectors. -/
@[reducible] def top : TopologicalSpace (Sph L G) := instTopologicalSpaceSubtype

/-- The metric of `Sph L G` as a set of vectors. -/
@[reducible] noncomputable def ambient : MetricSpace (Sph L G) :=
  MetricSpace.induced (fun c => c.1) (fun _ _ h => Subtype.ext h) inferInstance

theorem ambient_top :
    (ambient : MetricSpace (Sph L G)).toUniformSpace.toTopologicalSpace = Sph.top := rfl

section Top

attribute [local instance] Sph.top

theorem ne_zero (c : Sph L G) : c.1 ≠ 0 := fun h => by
  have k := c.2.2
  rw [h, gramForm_zero_left] at k
  exact zero_ne_one k

theorem exists_face (c : Sph L G) : ∃ s ∈ L.faces, ∀ a, c.1 a ≠ 0 → a ∈ s :=
  c.2.1.2.resolve_left c.ne_zero

theorem continuous_val : Continuous fun c : Sph L G => c.1 := continuous_subtype_val

theorem continuous_coord (a : U) : Continuous fun c : Sph L G => c.1 a :=
  (continuous_apply a).comp continuous_val

theorem compactSpace (h : IsGram L G) : CompactSpace (Sph L G) := by
  obtain ⟨κ, κ0, low⟩ := h.exists_lower
  have e : {c : U → ℝ | c ∈ L.cone ∧ gramForm G c c = 1} =
      ({c | ∀ a, 0 ≤ c a} ∩ ⋃ s ∈ L.faces, {c : U → ℝ | ∀ a, c a ≠ 0 → a ∈ s}) ∩
        {c | gramForm G c c = 1} := by
    ext c
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, k⟩ := exists_face (⟨c, h1, h2⟩ : Sph L G)
      exact ⟨⟨h1.1, Set.mem_iUnion₂.2 ⟨s, hs, k⟩⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨s, hs, k⟩ := Set.mem_iUnion₂.1 h2
      exact ⟨⟨h1, Or.inr ⟨s, hs, k⟩⟩, h3⟩
  have cl : IsClosed {c : U → ℝ | c ∈ L.cone ∧ gramForm G c c = 1} := by
    rw [e]
    refine (IsClosed.inter ?_ (isClosed_faces L)).inter ?_
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    · exact isClosed_eq (continuous_gramForm_self G) continuous_const
  have cp : IsCompact {c : U → ℝ | c ∈ L.cone ∧ gramForm G c c = 1} := by
    refine (isCompact_closedBall (0 : U → ℝ) (1 / κ + 1)).of_isClosed_subset cl fun c hc => ?_
    obtain ⟨s, hs, k⟩ := exists_face (⟨c, hc.1, hc.2⟩ : Sph L G)
    have k1 := low s hs c k
    rw [hc.2] at k1
    have k2 : ‖c‖ ^ 2 ≤ 1 / κ := by
      rw [le_div_iff₀ κ0]
      linarith
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖c‖ - 1), norm_nonneg c]
  exact isCompact_iff_compactSpace.1 cp

/-- The points near `x` lie in a common simplex with `x`. -/
theorem exists_nhds_cell (x : Sph L G) :
    ∃ W : Set (Sph L G), IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, cell x y := by
  refine ⟨⋂ a, {y | x.1 a ≠ 0 → y.1 a ≠ 0}, isOpen_iInter_of_finite fun a => ?_,
    Set.mem_iInter.2 fun _ ha => ha, fun y hy => ?_⟩
  · by_cases ha : x.1 a = 0
    · have e : {y : Sph L G | x.1 a ≠ 0 → y.1 a ≠ 0} = Set.univ :=
        Set.eq_univ_of_forall fun y k => absurd ha k
      rw [e]
      exact isOpen_univ
    · have e : {y : Sph L G | x.1 a ≠ 0 → y.1 a ≠ 0} = {y | y.1 a ≠ 0} :=
        Set.ext fun y => ⟨fun k => k ha, fun k _ => k⟩
      rw [e]
      exact isOpen_ne_fun (continuous_coord a) continuous_const
  · obtain ⟨s, hs, k⟩ := y.exists_face
    exact ⟨s, hs, fun a ha => k a (Set.mem_iInter.1 hy a ha), k⟩

theorem continuous_len (x : Sph L G) : Continuous fun y : Sph L G => len x y :=
  Real.continuous_arccos.comp ((continuous_gramForm G).comp
    (continuous_const.prodMk continuous_val))

end Top

theorem len_nonneg (x y : Sph L G) : 0 ≤ len x y := Real.arccos_nonneg _

theorem len_le_pi (x y : Sph L G) : len x y ≤ Real.pi := Real.arccos_le_pi _

theorem len_self (x : Sph L G) : len x x = 0 := by
  unfold len
  rw [x.2.2, Real.arccos_one]

theorem len_comm (h : IsGram L G) (x y : Sph L G) : len x y = len y x := by
  unfold len
  rw [gramForm_comm h.symm x.1 y.1]

theorem cell_symm {x y : Sph L G} (h : cell x y) : cell y x := by
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs, h2, h1⟩

theorem cell_refl (x : Sph L G) : cell x x := by
  obtain ⟨s, hs, k⟩ := x.exists_face
  exact ⟨s, hs, k, k⟩

theorem cos_len (h : IsGram L G) {x y : Sph L G} (hxy : cell x y) :
    Real.cos (len x y) = gramForm G x.1 y.1 := by
  obtain ⟨s, hs, h1, h2⟩ := hxy
  have k := h.mem_Icc hs h1 h2 x.2.2 y.2.2
  exact Real.cos_arccos k.1 k.2

/-- Two points of a simplex are not opposite to each other. -/
theorem len_lt_pi (h : IsGram L G) {x y : Sph L G} (hxy : cell x y) : len x y < Real.pi := by
  refine lt_of_le_of_ne (len_le_pi x y) fun e => ?_
  have k := cos_len h hxy
  rw [e, Real.cos_pi] at k
  obtain ⟨s, hs, h1, h2⟩ := hxy
  have k2 : gramForm G ((1 : ℝ) • x.1 + (1 : ℝ) • y.1) ((1 : ℝ) • x.1 + (1 : ℝ) • y.1) = 0 := by
    rw [gramForm_comb h.symm, x.2.2, y.2.2, ← k]
    ring
  have k3 : (1 : ℝ) • x.1 + (1 : ℝ) • y.1 = 0 := by
    by_contra hne
    exact absurd k2 (h.pos s hs _ (supp_comb h1 h2 1 1) hne).ne'
  refine x.ne_zero (funext fun a => ?_)
  have k4 := congrFun k3 a
  rw [Pi.add_apply, one_smul, one_smul, Pi.zero_apply] at k4
  have p1 := x.2.1.1 a
  have p2 := y.2.1.1 a
  rw [Pi.zero_apply]
  linarith

/-- **Arcs.** Two points of a simplex are joined by an arc in this simplex. -/
theorem exists_arc (h : IsGram L G) {x y : Sph L G} {s : Finset U} (hs : s ∈ L.faces)
    (hx : ∀ a, x.1 a ≠ 0 → a ∈ s) (hy : ∀ a, y.1 a ≠ 0 → a ∈ s) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ len x y) :
    ∃ p : Sph L G, (∀ a, p.1 a ≠ 0 → a ∈ s) ∧ len x p = t ∧ len p y = len x y - t := by
  have hxy : cell x y := ⟨s, hs, hx, hy⟩
  have hC := cos_len h hxy
  have lt := len_lt_pi h hxy
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = len x y := ⟨_, rfl⟩
  rw [← hθ] at hC lt t1 ⊢
  rcases eq_or_lt_of_le (t0.trans t1) with θ0 | θ0
  · have h0 : t = 0 := by linarith
    exact ⟨x, hx, by rw [len_self, h0], by rw [← hθ, h0, sub_zero]⟩
  have S0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ0 lt
  have q := Real.sin_sq_add_cos_sq θ
  have p := Real.sin_sq_add_cos_sq t
  obtain ⟨α, hα⟩ : ∃ α, α = Real.sin (θ - t) / Real.sin θ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.sin t / Real.sin θ := ⟨_, rfl⟩
  have e1 : α * Real.sin θ = Real.sin θ * Real.cos t - Real.cos θ * Real.sin t := by
    rw [hα, div_mul_cancel₀ _ S0.ne', Real.sin_sub]
  have e2 : β * Real.sin θ = Real.sin t := by
    rw [hβ, div_mul_cancel₀ _ S0.ne']
  have α0 : 0 ≤ α := by
    rw [hα]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) S0.le
  have β0 : 0 ≤ β := by
    rw [hβ]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith)) S0.le
  have unit : gramForm G (α • x.1 + β • y.1) (α • x.1 + β • y.1) = 1 := by
    rw [gramForm_comb h.symm, x.2.2, y.2.2, ← hC]
    have k : Real.sin θ ^ 2 * (α ^ 2 * 1 + 2 * α * β * Real.cos θ + β ^ 2 * 1 - 1) = 0 := by
      linear_combination (α * Real.sin θ + (Real.sin θ * Real.cos t - Real.cos θ * Real.sin t) +
        2 * Real.cos θ * β * Real.sin θ) * e1 + (β * Real.sin θ + Real.sin t +
        2 * Real.cos θ * (Real.sin θ * Real.cos t - Real.cos θ * Real.sin t)) * e2 +
        Real.sin θ ^ 2 * p - Real.sin t ^ 2 * q
    have k' := (mul_eq_zero.1 k).resolve_left (pow_ne_zero 2 S0.ne')
    linarith
  have supp := supp_comb hx hy α β
  obtain ⟨z, hz⟩ : ∃ z : Sph L G, z.1 = α • x.1 + β • y.1 := by
    refine ⟨⟨α • x.1 + β • y.1, ⟨fun a => ?_, Or.inr ⟨s, hs, supp⟩⟩, unit⟩, rfl⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg α0 (x.2.1.1 a)) (mul_nonneg β0 (y.2.1.1 a))
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hz]
    exact supp
  · have k : gramForm G x.1 z.1 = Real.cos t := by
      rw [hz, gramForm_add_right, gramForm_smul_right, gramForm_smul_right, x.2.2, ← hC]
      have k : Real.sin θ * (α * 1 + β * Real.cos θ - Real.cos t) = 0 := by
        linear_combination e1 + Real.cos θ * e2
      have k' := (mul_eq_zero.1 k).resolve_left S0.ne'
      linarith
    unfold len
    rw [k, Real.arccos_cos t0 (by linarith)]
  · have k : gramForm G z.1 y.1 = Real.cos (θ - t) := by
      rw [hz, gramForm_add_left, gramForm_smul_left, gramForm_smul_left, y.2.2, ← hC, Real.cos_sub]
      have k : Real.sin θ * (α * Real.cos θ + β * 1 -
          (Real.cos θ * Real.cos t + Real.sin θ * Real.sin t)) = 0 := by
        linear_combination Real.cos θ * e1 + e2 - Real.sin t * q
      have k' := (mul_eq_zero.1 k).resolve_left S0.ne'
      linarith
    unfold len
    rw [k, Real.arccos_cos (by linarith) (by linarith)]

/-- The norm of the difference is at most a constant times the length. -/
theorem exists_lower (h : IsGram L G) :
    ∃ κ > 0, ∀ x y : Sph L G, cell x y → κ * dist x.1 y.1 ≤ len x y := by
  obtain ⟨κ, κ0, low⟩ := h.exists_lower
  refine ⟨√κ, Real.sqrt_pos.2 κ0, fun x y hxy => ?_⟩
  have hC := cos_len h hxy
  obtain ⟨s, hs, h1, h2⟩ := hxy
  have e : x.1 - y.1 = (1 : ℝ) • x.1 + (-1 : ℝ) • y.1 := by
    rw [one_smul, neg_smul, one_smul, sub_eq_add_neg]
  have k1 := low s hs _ (supp_comb h1 h2 1 (-1))
  rw [gramForm_comb h.symm, x.2.2, y.2.2, ← hC, ← e] at k1
  have k2 : 1 - len x y ^ 2 / 2 ≤ Real.cos (len x y) := Real.one_sub_sq_div_two_le_cos
  refine (abs_le_of_sq_le_sq' ?_ (len_nonneg x y)).2
  rw [mul_pow, Real.sq_sqrt κ0.le, dist_eq_norm]
  linarith

/-- The length is at most a constant times the norm of the difference. -/
theorem exists_upper (h : IsGram L G) :
    ∃ κ > 0, ∀ x y : Sph L G, cell x y → len x y ≤ κ * dist x.1 y.1 := by
  obtain ⟨M, M0, up⟩ := SmoothCAT.exists_upper G
  refine ⟨Real.pi / 2 * √M, mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.2 M0),
    fun x y hxy => ?_⟩
  have hC := cos_len h hxy
  have e : x.1 - y.1 = (1 : ℝ) • x.1 + (-1 : ℝ) • y.1 := by
    rw [one_smul, neg_smul, one_smul, sub_eq_add_neg]
  have k1 := up (x.1 - y.1)
  rw [e, gramForm_comb h.symm, x.2.2, y.2.2, ← hC, ← e] at k1
  have k2 : Real.cos (len x y) ≤ 1 - 2 / Real.pi ^ 2 * len x y ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by
      rw [abs_of_nonneg (len_nonneg x y)]
      exact len_le_pi x y)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have k3 : 4 / Real.pi ^ 2 * len x y ^ 2 ≤ M * ‖x.1 - y.1‖ ^ 2 := by
    have : 4 / Real.pi ^ 2 * len x y ^ 2 = 2 * (2 / Real.pi ^ 2 * len x y ^ 2) := by ring
    linarith
  rw [mul_pow, mul_pow, Real.sq_sqrt M0.le, dist_eq_norm]
  have p2 : 0 < Real.pi ^ 2 / 4 := by positivity
  calc len x y ^ 2 = Real.pi ^ 2 / 4 * (4 / Real.pi ^ 2 * len x y ^ 2) := by
        have := Real.pi_pos.ne'
        field_simp
    _ ≤ Real.pi ^ 2 / 4 * (M * ‖x.1 - y.1‖ ^ 2) := mul_le_mul_of_nonneg_left k3 p2.le
    _ = (Real.pi / 2) ^ 2 * M * ‖x.1 - y.1‖ ^ 2 := by ring

/-- An arc in a simplex can be divided. -/
theorem exists_cell_arc (h : IsGram L G) (x y : Sph L G) (hxy : cell x y) :
    ∀ t ∈ Set.Icc 0 (len x y), ∃ p, cell x p ∧ cell p y ∧ len x p = t ∧
      len p y = len x y - t := by
  intro t ht
  obtain ⟨s, hs, h1, h2⟩ := hxy
  obtain ⟨p, p1, p2, p3⟩ := exists_arc h hs h1 h2 ht.1 ht.2
  exact ⟨p, ⟨s, hs, h1, p1⟩, ⟨s, hs, p1, h2⟩, p2, p3⟩

theorem isCellular (h : IsGram L G) : @IsCellular (Sph L G) ambient cell len :=
  letI : MetricSpace (Sph L G) := ambient
  { symm := fun _ _ hxy => cell_symm hxy
    len_symm := len_comm h
    near := fun x => by
      obtain ⟨W, oW, xW, k⟩ := exists_nhds_cell x
      rw [← ambient_top] at oW
      obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 oW x xW
      refine ⟨ε, ε0, fun y hy => k y (hε ?_)⟩
      rwa [Metric.mem_ball, dist_comm]
    lower := exists_lower h
    upper := exists_upper h }

end Sph

/-- The metric exists, it has the topology of a set of vectors, and points at distance less than `π`
are joined by a segment. -/
theorem linkMetricExists' {U : Type*} [Fintype U] {L : Cx U} {G : Matrix U U ℝ} (h : IsGram L G) :
    ∃ d : MetricSpace (Sph L G), IsLinkMetric L G d ∧
      d.toUniformSpace.toTopologicalSpace = Sph.top ∧
      ∀ x y, d.dist x y < Real.pi → ∀ s ∈ Set.Icc 0 (d.dist x y),
        ∃ p, d.dist x p = s ∧ d.dist p y = d.dist x y - s := by
  obtain ⟨d, d1, d2⟩ := @exists_cutChainMetric (Sph L G) Sph.ambient Sph.cell Sph.len
    (Sph.compactSpace h) (Sph.isCellular h)
  refine ⟨d, d1, d2, fun x y hxy => ?_⟩
  haveI : @CompactSpace (Sph L G) d.toUniformSpace.toTopologicalSpace := by
    rw [d2]
    exact Sph.compactSpace h
  exact d1.seg (Sph.exists_cell_arc h) hxy

/-- **PART M2.** The metric exists and is compact, and points at distance less than `π` are joined by
a segment. -/
theorem linkMetricExists : LinkMetricExists := by
  intro U _ L G h
  obtain ⟨d, d1, d2, d3⟩ := linkMetricExists' h
  refine ⟨d, d1, ?_, d3⟩
  rw [d2]
  exact Sph.compactSpace h

end SmoothCAT
