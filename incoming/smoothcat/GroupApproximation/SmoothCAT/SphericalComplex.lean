import GroupApproximation.SmoothCAT.ChainMetric
import GroupApproximation.SmoothCAT.Gram

/-!
# Complexes of spherical simplices: the metric

`linkMetricExists` proves `LinkMetricExists` (part M2 in `MetricParts.lean`): let `L` be a finite
complex with a matrix `G` that is positive definite on each simplex. The vectors of length `1` in
the cone over `L` form a compact space, on which the lengths of chains, cut off at `π`, give a
metric, and points at distance less than `π` are joined by a segment.

The work is done in one simplex. There the distance of two vectors `c, c'` is `arccos G(c, c')`, and

* `IsGram.exists_lower`: `G(c, c) ≥ m |c|²` with one constant `m > 0` for all simplices;
* `sph_lower`, `sph_upper`: the distance is comparable with `|c - c'|`, because
  `G(c - c', c - c') = 2 - 2 G(c, c')`;
* `sphere_division`, `sph_divide`: a segment can be divided at each length.
-/

open scoped Topology

namespace SmoothCAT

/-! ### The bilinear form -/

section Form

variable {U : Type*} [Fintype U] {G : Matrix U U ℝ}

theorem gramForm_zero (c : U → ℝ) : gramForm G 0 c = 0 := by
  unfold gramForm
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [Pi.zero_apply, zero_mul, zero_mul]

/-- The vector `x c + y d`. -/
def comb (x y : ℝ) (c d : U → ℝ) : U → ℝ := fun a => x * c a + y * d a

theorem gramForm_comb_left (x y : ℝ) (c d e : U → ℝ) :
    gramForm G (comb x y c d) e = x * gramForm G c e + y * gramForm G d e := by
  unfold gramForm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  show (x * c a + y * d a) * G a b * e b = _
  ring

theorem gramForm_comb_right (h : ∀ a b, G a b = G b a) (x y : ℝ) (c d e : U → ℝ) :
    gramForm G e (comb x y c d) = x * gramForm G e c + y * gramForm G e d := by
  rw [gramForm_comm h e (comb x y c d), gramForm_comb_left, gramForm_comm h c e,
    gramForm_comm h d e]

theorem gramForm_comb_self (h : ∀ a b, G a b = G b a) (x y : ℝ) (c d : U → ℝ) :
    gramForm G (comb x y c d) (comb x y c d) =
      x ^ 2 * gramForm G c c + 2 * x * y * gramForm G c d + y ^ 2 * gramForm G d d := by
  rw [gramForm_comb_left, gramForm_comb_right h, gramForm_comb_right h, gramForm_comm h d c]
  ring

theorem gramForm_smul_self (r : ℝ) (c : U → ℝ) :
    gramForm G (r • c) (r • c) = r ^ 2 * gramForm G c c := by
  unfold gramForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  show r * c a * G a b * (r * c b) = _
  ring

theorem gramForm_self_le (c : U → ℝ) : gramForm G c c ≤ (∑ a, ∑ b, |G a b|) * ‖c‖ ^ 2 := by
  unfold gramForm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 : |c a| ≤ ‖c‖ := norm_le_pi_norm c a
  have h2 : |c b| ≤ ‖c‖ := norm_le_pi_norm c b
  calc c a * G a b * c b ≤ |c a * G a b * c b| := le_abs_self _
    _ = |G a b| * (|c a| * |c b|) := by
      rw [abs_mul, abs_mul]
      ring
    _ ≤ |G a b| * (‖c‖ * ‖c‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = |G a b| * ‖c‖ ^ 2 := by rw [sq]

theorem continuous_gramForm_self : Continuous fun c : U → ℝ => gramForm G c c := by
  unfold gramForm
  fun_prop

/-- The vectors that are supported on a simplex form a closed set. -/
theorem isClosed_faces (L : Cx U) : IsClosed {c : U → ℝ | ∃ s ∈ L.faces, ∀ a, a ∉ s → c a = 0} := by
  have cl : ∀ s : Finset U, IsClosed {c : U → ℝ | ∀ a, a ∉ s → c a = 0} := by
    intro s
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const
  have e : {c : U → ℝ | ∃ s ∈ L.faces, ∀ a, a ∉ s → c a = 0} =
      ⋃ s ∈ L.faces, {c : U → ℝ | ∀ a, a ∉ s → c a = 0} := by
    ext c
    constructor
    · rintro ⟨s, hs, h⟩
      exact Set.mem_biUnion hs h
    · intro h
      obtain ⟨s, hs, h'⟩ := Set.mem_iUnion₂.1 h
      exact ⟨s, hs, h'⟩
  rw [e]
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun s _ => cl s

/-- `G` is positive definite on all simplices, with one constant. -/
theorem IsGram.exists_lower {L : Cx U} (h : IsGram L G) : ∃ m > 0, ∀ s ∈ L.faces, ∀ c : U → ℝ,
    (∀ a, c a ≠ 0 → a ∈ s) → m * ‖c‖ ^ 2 ≤ gramForm G c c := by
  have cS : IsCompact (Metric.sphere (0 : U → ℝ) 1 ∩
      {c : U → ℝ | ∃ s ∈ L.faces, ∀ a, a ∉ s → c a = 0}) :=
    (isCompact_sphere (0 : U → ℝ) 1).inter_right (isClosed_faces L)
  have norm1 : ∀ c ∈ Metric.sphere (0 : U → ℝ) 1, ‖c‖ = 1 := fun c hc => by
    rw [Metric.mem_sphere, dist_zero_right] at hc
    exact hc
  obtain ⟨m, hm, k⟩ : ∃ m > 0, ∀ c ∈ Metric.sphere (0 : U → ℝ) 1 ∩
      {c : U → ℝ | ∃ s ∈ L.faces, ∀ a, a ∉ s → c a = 0}, m ≤ gramForm G c c := by
    rcases Set.eq_empty_or_nonempty (Metric.sphere (0 : U → ℝ) 1 ∩
      {c : U → ℝ | ∃ s ∈ L.faces, ∀ a, a ∉ s → c a = 0}) with e | ne
    · refine ⟨1, one_pos, fun c hc => ?_⟩
      rw [e] at hc
      exact absurd hc (Set.notMem_empty c)
    · obtain ⟨c₀, ⟨h0, s, hs, h2⟩, hmin⟩ :=
        cS.exists_isMinOn ne continuous_gramForm_self.continuousOn
      refine ⟨gramForm G c₀ c₀, h.pos s hs c₀ (fun a ha => not_not.1 fun k => ha (h2 a k))
        (fun e => ?_), fun c hc => isMinOn_iff.1 hmin c hc⟩
      have h1 := norm1 c₀ h0
      rw [e, norm_zero] at h1
      exact zero_ne_one h1
  refine ⟨m, hm, fun s hs c hc => ?_⟩
  by_cases h0 : c = 0
  · rw [h0, gramForm_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
  · have n : 0 < ‖c‖ := norm_pos_iff.2 h0
    have k1 := k (‖c‖⁻¹ • c) ⟨by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ n.ne'], s, hs, fun a ha => by
      have e : c a = 0 := not_not.1 fun k => ha (hc a k)
      rw [Pi.smul_apply, e, smul_zero]⟩
    rw [gramForm_smul_self] at k1
    calc m * ‖c‖ ^ 2 ≤ ‖c‖⁻¹ ^ 2 * gramForm G c c * ‖c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
      _ = (‖c‖⁻¹ * ‖c‖) ^ 2 * gramForm G c c := by ring
      _ = gramForm G c c := by rw [inv_mul_cancel₀ n.ne', one_pow, one_mul]

end Form

/-! ### The points -/

section Points

variable {U : Type*} [Fintype U] {L : Cx U} {G : Matrix U U ℝ}

/-- The Euclidean metric, or rather that of the largest difference of two coordinates. It is only
used to have a topology. -/
noncomputable abbrev sphMetric (L : Cx U) (G : Matrix U U ℝ) : MetricSpace (Sph L G) :=
  inferInstanceAs (MetricSpace {c : U → ℝ // c ∈ L.cone ∧ gramForm G c c = 1})

attribute [local instance] sphMetric

theorem sph_dist (c c' : Sph L G) : dist c c' = ‖c.1 - c'.1‖ := dist_eq_norm c.1 c'.1

theorem sph_nonneg (c : Sph L G) (a : U) : 0 ≤ c.1 a := c.2.1.1 a

theorem sph_form (c : Sph L G) : gramForm G c.1 c.1 = 1 := c.2.2

theorem sph_face (c : Sph L G) : ∃ s ∈ L.faces, ∀ a, c.1 a ≠ 0 → a ∈ s := by
  rcases c.2.1.2 with h | h
  · have k := sph_form c
    rw [h, gramForm_zero] at k
    exact absurd k zero_ne_one
  · exact h

/-- The points form a compact space. -/
theorem compactSpace_sph (h : IsGram L G) : CompactSpace (Sph L G) := by
  obtain ⟨m, hm, k⟩ := h.exists_lower
  have e : {c : U → ℝ | c ∈ L.cone ∧ gramForm G c c = 1} = {c : U → ℝ | ∀ a, 0 ≤ c a} ∩
      {c : U → ℝ | ∃ s ∈ L.faces, ∀ a, a ∉ s → c a = 0} ∩ {c : U → ℝ | gramForm G c c = 1} := by
    ext c
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨s, hs, h4⟩ := sph_face (⟨c, ⟨h1, h2⟩, h3⟩ : Sph L G)
      exact ⟨⟨h1, s, hs, fun a ha => not_not.1 fun k => ha (h4 a k)⟩, h3⟩
    · rintro ⟨⟨h1, s, hs, h2⟩, h3⟩
      exact ⟨⟨h1, Or.inr ⟨s, hs, fun a ha => not_not.1 fun k => ha (h2 a k)⟩⟩, h3⟩
  have c1 : IsClosed {c : U → ℝ | ∀ a, 0 ≤ c a} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have cl : IsClosed {c : U → ℝ | c ∈ L.cone ∧ gramForm G c c = 1} := by
    rw [e]
    exact (c1.inter (isClosed_faces L)).inter
      (isClosed_eq continuous_gramForm_self continuous_const)
  have bd : Bornology.IsBounded {c : U → ℝ | c ∈ L.cone ∧ gramForm G c c = 1} := by
    refine (Metric.isBounded_closedBall (x := (0 : U → ℝ)) (r := √(1 / m))).subset ?_
    rintro c ⟨h1, h2⟩
    obtain ⟨s, hs, h3⟩ := sph_face (⟨c, h1, h2⟩ : Sph L G)
    have h4 := k s hs c h3
    rw [h2] at h4
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀ hm).2 ?_))
    rw [mul_comm]
    exact h4
  exact isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded cl bd)

omit [Fintype U] in
theorem sub_eq_comb (c c' : U → ℝ) : c - c' = comb 1 (-1) c c' := by
  funext a
  show c a - c' a = 1 * c a + -1 * c' a
  ring

theorem form_sub (h : IsGram L G) (c c' : Sph L G) :
    gramForm G (c.1 - c'.1) (c.1 - c'.1) = 2 - 2 * gramForm G c.1 c'.1 := by
  rw [sub_eq_comb, gramForm_comb_self h.symm, sph_form, sph_form]
  ring

omit [Fintype U] in
/-- A combination of two vectors of a cell is supported on the common simplex. -/
theorem comb_support {s : Finset U} {c c' : U → ℝ} (h : ∀ a, c a ≠ 0 → a ∈ s)
    (h' : ∀ a, c' a ≠ 0 → a ∈ s) (x y : ℝ) : ∀ a, comb x y c c' a ≠ 0 → a ∈ s := by
  intro a ha
  by_contra hn
  apply ha
  have e1 : c a = 0 := not_not.1 fun k => hn (h a k)
  have e2 : c' a = 0 := not_not.1 fun k => hn (h' a k)
  show x * c a + y * c' a = 0
  rw [e1, e2, mul_zero, mul_zero, add_zero]

/-- In a cell the inner product is larger than `-1` and at most `1`. -/
theorem form_bounds (h : IsGram L G) {c c' : Sph L G} (hc : Sph.cell c c') :
    -1 < gramForm G c.1 c'.1 ∧ gramForm G c.1 c'.1 ≤ 1 := by
  obtain ⟨m, hm, k⟩ := h.exists_lower
  obtain ⟨s, hs, h1, h2⟩ := hc
  constructor
  · have ne : comb 1 1 c.1 c'.1 ≠ 0 := by
      intro e
      have z : c.1 = 0 := by
        funext a
        have k : 1 * c.1 a + 1 * c'.1 a = 0 := congrFun e a
        have k1 := sph_nonneg c a
        have k2 := sph_nonneg c' a
        show c.1 a = 0
        linarith
      have k := sph_form c
      rw [z, gramForm_zero] at k
      exact zero_ne_one k
    have p := h.pos s hs _ (comb_support h1 h2 1 1) ne
    rw [gramForm_comb_self h.symm, sph_form, sph_form] at p
    linarith
  · have p := k s hs (c.1 - c'.1) (by
      rw [sub_eq_comb]
      exact comb_support h1 h2 1 (-1))
    rw [form_sub h] at p
    have q := mul_nonneg hm.le (sq_nonneg ‖c.1 - c'.1‖)
    linarith

theorem cos_len (h : IsGram L G) {c c' : Sph L G} (hc : Sph.cell c c') :
    Real.cos (Sph.len c c') = gramForm G c.1 c'.1 :=
  Real.cos_arccos (form_bounds h hc).1.le (form_bounds h hc).2

/-! ### Comparison with the Euclidean distance -/

theorem sph_lower (h : IsGram L G) :
    ∃ r > 0, ∀ c c' : Sph L G, Sph.cell c c' → r * dist c c' ≤ Sph.len c c' := by
  obtain ⟨m, hm, k⟩ := h.exists_lower
  refine ⟨√m, Real.sqrt_pos.2 hm, fun c c' hc => ?_⟩
  have e := cos_len h hc
  obtain ⟨s, hs, h1, h2⟩ := hc
  have p := k s hs (c.1 - c'.1) (by
    rw [sub_eq_comb]
    exact comb_support h1 h2 1 (-1))
  rw [form_sub h, ← e, ← sph_dist] at p
  have q := Real.one_sub_sq_div_two_le_cos (x := Sph.len c c')
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (Real.arccos_nonneg _))
  rw [mul_pow, Real.sq_sqrt hm.le]
  linarith

theorem sph_upper (h : IsGram L G) :
    ∃ r > 0, ∀ c c' : Sph L G, Sph.cell c c' → Sph.len c c' ≤ r * dist c c' := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ a, ∑ b, |G a b| := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have r0 : 0 < Real.pi / 2 * √(M + 1) :=
    mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.2 (by linarith))
  refine ⟨Real.pi / 2 * √(M + 1), r0, fun c c' hc => ?_⟩
  have e := cos_len h hc
  have p := gramForm_self_le (G := G) (c.1 - c'.1)
  rw [form_sub h, ← e, ← sph_dist, ← hM] at p
  have l0 : 0 ≤ Sph.len c c' := Real.arccos_nonneg _
  have l1 : Sph.len c c' ≤ Real.pi := Real.arccos_le_pi _
  have q := Real.cos_le_one_sub_mul_cos_sq (x := Sph.len c c') ((abs_of_nonneg l0).trans_le l1)
  have pi0 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have q' : 2 / Real.pi ^ 2 * Sph.len c c' ^ 2 ≤ M * dist c c' ^ 2 / 2 := by linarith
  have q'' := mul_le_mul_of_nonneg_left q' (half_pos pi0).le
  have e1 : Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * Sph.len c c' ^ 2) = Sph.len c c' ^ 2 := by
    field_simp
  rw [e1] at q''
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg r0.le dist_nonneg))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have t := mul_nonneg pi0.le (sq_nonneg (dist c c'))
  linarith

/-- Points near `c` lie in a common cell with `c`. -/
theorem sph_near (c : Sph L G) : ∃ ε > 0, ∀ c' : Sph L G, dist c c' < ε → Sph.cell c c' := by
  have cont : ∀ a, Continuous fun c' : Sph L G => c'.1 a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  have ev : ∀ᶠ c' in 𝓝 c, ∀ a, c.1 a ≠ 0 → c'.1 a ≠ 0 := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases h : c.1 a = 0
    · exact Filter.Eventually.of_forall fun c' k => absurd h k
    · exact ((cont a).continuousAt.eventually_ne h).mono fun c' k _ => k
  obtain ⟨ε, hε, k⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨ε, hε, fun c' hc => ?_⟩
  rw [dist_comm] at hc
  obtain ⟨s, hs, h⟩ := sph_face c'
  exact ⟨s, hs, fun a ha => h a (k hc a ha), h⟩

/-! ### Division of segments -/

/-- The point at the distance `s` from the start on an arc of length `θ`. -/
theorem sphere_division {θ s : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (hs : s ∈ Set.Icc 0 θ) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y * Real.cos θ = Real.cos s ∧
      x * Real.cos θ + y = Real.cos (θ - s) ∧ x ^ 2 + 2 * x * y * Real.cos θ + y ^ 2 = 1 := by
  have S : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hx : Real.sin (θ - s) / Real.sin θ * Real.sin θ =
      Real.sin θ * Real.cos s - Real.cos θ * Real.sin s := by
    rw [div_mul_cancel₀ _ S.ne', Real.sin_sub]
  have hy : Real.sin s / Real.sin θ * Real.sin θ = Real.sin s := div_mul_cancel₀ _ S.ne'
  have x0 : 0 ≤ Real.sin (θ - s) / Real.sin θ := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hs.2) (by linarith [hs.1])) S.le
  have y0 : 0 ≤ Real.sin s / Real.sin θ := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans h1.le)) S.le
  obtain ⟨x, ex⟩ : ∃ x, x = Real.sin (θ - s) / Real.sin θ := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = Real.sin s / Real.sin θ := ⟨_, rfl⟩
  rw [← ex] at hx x0
  rw [← ey] at hy y0
  have P1 := Real.sin_sq_add_cos_sq θ
  have P2 := Real.sin_sq_add_cos_sq s
  have i1 : x + y * Real.cos θ = Real.cos s := by
    refine mul_right_cancel₀ S.ne' ?_
    linear_combination hx + Real.cos θ * hy
  have i2 : x * Real.cos θ + y = Real.cos (θ - s) := by
    refine mul_right_cancel₀ S.ne' ?_
    rw [Real.cos_sub]
    linear_combination Real.cos θ * hx + hy - Real.sin s * P1
  have i3 : x * Real.cos s + y * Real.cos (θ - s) = 1 := by
    refine mul_right_cancel₀ S.ne' ?_
    rw [Real.cos_sub]
    linear_combination Real.cos s * hx +
      (Real.cos θ * Real.cos s + Real.sin θ * Real.sin s) * hy + Real.sin θ * P2
  refine ⟨x, y, x0, y0, i1, i2, ?_⟩
  linear_combination x * i1 + y * i2 + i3

/-- A segment in a cell can be divided. -/
theorem sph_divide (h : IsGram L G) (c c' : Sph L G) (hc : Sph.cell c c') :
    ∀ s ∈ Set.Icc 0 (Sph.len c c'), ∃ p, Sph.cell c p ∧ Sph.cell p c' ∧ Sph.len c p = s ∧
      Sph.len p c' = Sph.len c c' - s := by
  intro s hs
  have e := cos_len h hc
  have lt : Sph.len c c' < Real.pi := Real.arccos_lt_pi.2 (form_bounds h hc).1
  obtain ⟨t, ht, h1, h2⟩ := id hc
  rcases (Real.arccos_nonneg _ : 0 ≤ Sph.len c c').eq_or_lt with h0 | h0
  · have s0 : s = 0 := le_antisymm (hs.2.trans_eq h0.symm) hs.1
    refine ⟨c, ⟨t, ht, h1, h1⟩, hc, ?_, by rw [s0, sub_zero]⟩
    show Real.arccos (gramForm G c.1 c.1) = s
    rw [sph_form, Real.arccos_one, s0]
  · obtain ⟨x, y, x0, y0, i1, i2, i3⟩ := sphere_division (θ := Sph.len c c') h0 lt hs
    rw [e] at i1 i2 i3
    have sup := comb_support h1 h2 x y
    have mem : comb x y c.1 c'.1 ∈ L.cone ∧
        gramForm G (comb x y c.1 c'.1) (comb x y c.1 c'.1) = 1 := by
      refine ⟨⟨fun a => add_nonneg (mul_nonneg x0 (sph_nonneg c a))
        (mul_nonneg y0 (sph_nonneg c' a)), Or.inr ⟨t, ht, sup⟩⟩, ?_⟩
      rw [gramForm_comb_self h.symm, sph_form, sph_form]
      linarith
    refine ⟨⟨comb x y c.1 c'.1, mem⟩, ⟨t, ht, h1, sup⟩, ⟨t, ht, sup, h2⟩, ?_, ?_⟩
    · show Real.arccos (gramForm G c.1 (comb x y c.1 c'.1)) = s
      rw [gramForm_comb_right h.symm, sph_form, mul_one, i1,
        Real.arccos_cos hs.1 (hs.2.trans lt.le)]
    · show Real.arccos (gramForm G (comb x y c.1 c'.1) c'.1) = Sph.len c c' - s
      rw [gramForm_comb_left, sph_form, mul_one, i2,
        Real.arccos_cos (sub_nonneg.2 hs.2) (by linarith [hs.1])]

/-- The realization is a space with cells in the sense of `IsCellular`. -/
theorem isCellular_sph (h : IsGram L G) : IsCellular (Sph.cell (L := L) (G := G)) Sph.len where
  symm := by
    rintro c c' ⟨s, hs, h1, h2⟩
    exact ⟨s, hs, h2, h1⟩
  len_symm c c' := congrArg Real.arccos (gramForm_comm h.symm c.1 c'.1)
  near := sph_near
  lower := sph_lower h
  upper := sph_upper h

end Points

attribute [local instance] sphMetric

/-- **Part M2.** The realization of a finite complex of spherical simplices has a metric of lengths,
cut off at `π`. It is compact, and points at distance less than `π` are joined by a segment. -/
theorem linkMetricExists : LinkMetricExists := by
  intro U _ L G h
  haveI := compactSpace_sph h
  obtain ⟨d, d1, d2⟩ := exists_cutChainMetric (isCellular_sph h)
  have c : @CompactSpace _ d.toUniformSpace.toTopologicalSpace := by
    rw [d2]
    exact compactSpace_sph h
  exact ⟨d, d1, c, fun x y hxy =>
    @IsCutChainMetric.seg _ d c _ _ d1 (sph_divide h) x y hxy⟩

end SmoothCAT
