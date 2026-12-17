import GroupApproximation.SmoothCAT.ChainMetric

/-!
# The metric of the closed manifold

`bodyMetricExists`: for each `z > 0` the space `body K X` has a geodesic metric with the old topology in
which every cell is a hyperbolic polytope (`BodyMetricExists`, part M7).

The points of a cell are vectors in Minkowski space, up to a positive factor. For two points let
`a, b, c` be minus the inner products `⟨p, p⟩, ⟨p, q⟩, ⟨q, q⟩`. Their distance in the cell is
`arcosh (b / √(a c))`. Everything follows from facts about these three numbers:

* `arcosh_segment`: the length is additive along the segment from `p` to `q`;
* `le_arcosh_sq` and `arcosh_le`: the length is comparable with the Euclidean distance, because
  `2b - a - c` is a positive definite quadratic form in `p - q` (`bodyForm_quad`).
-/

open scoped Topology

namespace SmoothCAT

set_option linter.unusedSectionVars false

/-! ### Hyperbolic lengths -/

section Lengths

theorem arcosh_div_sqrt {x w e : ℝ} (hx : 0 < x) (hw : 0 < w) (he : 0 ≤ e) (h : w ^ 2 = x + e ^ 2) :
    1 ≤ w / √x ∧ Real.sinh (Real.arcosh (w / √x)) = e / √x := by
  have s : 0 < √x := Real.sqrt_pos.2 hx
  have k : 1 ≤ w / √x := by
    rw [le_div_iff₀ s, one_mul]
    exact Real.sqrt_le_iff.2 ⟨hw.le, by rw [h]; linarith [sq_nonneg e]⟩
  refine ⟨k, ?_⟩
  have e1 : (w / √x) ^ 2 - 1 = (e / √x) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hx.le, h, div_sub_one hx.ne', add_sub_cancel_left]
  rw [Real.sinh_arcosh k, e1, Real.sqrt_sq (div_nonneg he s.le)]

/-- The length is additive along a segment. -/
theorem arcosh_segment {a b c τ n u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : a * c ≤ b ^ 2) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hn : n = (1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c) (hu : u = (1 - τ) * a + τ * b)
    (hv : v = (1 - τ) * b + τ * c) :
    0 < n ∧ 1 ≤ u / √(a * n) ∧
      Real.arcosh (u / √(a * n)) + Real.arcosh (v / √(n * c)) = Real.arcosh (b / √(a * c)) := by
  have s0 : 0 ≤ 1 - τ := sub_nonneg.2 h1
  have n0 : 0 < n := by
    rw [hn]
    have t1 := mul_nonneg (sq_nonneg (1 - τ)) ha.le
    have t2 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h0) s0) hb.le
    have t3 := mul_nonneg (sq_nonneg τ) hc.le
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [mul_pos (pow_pos h 2) hc]
  have u0 : 0 < u := by
    rw [hu]
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [mul_nonneg s0 ha.le, mul_pos h hb]
  have v0 : 0 < v := by
    rw [hv]
    rcases s0.eq_or_lt with h | h
    · have h' : τ = 1 := by linarith
      rw [h']
      linarith
    · linarith [mul_pos h hb, mul_nonneg h0 hc.le]
  have sq : √(b ^ 2 - a * c) ^ 2 = b ^ 2 - a * c := Real.sq_sqrt (sub_nonneg.2 hD)
  have r0 : 0 ≤ √(b ^ 2 - a * c) := Real.sqrt_nonneg _
  obtain ⟨A1, A2⟩ := arcosh_div_sqrt (mul_pos ha n0) u0 (mul_nonneg h0 r0) (by
    rw [mul_pow, sq, hu, hn]
    ring)
  obtain ⟨B1, B2⟩ := arcosh_div_sqrt (mul_pos n0 hc) v0 (mul_nonneg s0 r0) (by
    rw [mul_pow, sq, hv, hn]
    ring)
  obtain ⟨C1, -⟩ := arcosh_div_sqrt (mul_pos ha hc) hb r0 (by
    rw [sq]
    ring)
  refine ⟨n0, A1, Real.cosh_injOn (add_nonneg (Real.arcosh_nonneg A1) (Real.arcosh_nonneg B1))
    (Real.arcosh_nonneg C1) ?_⟩
  rw [Real.cosh_add, Real.cosh_arcosh A1, Real.cosh_arcosh B1, A2, B2, Real.cosh_arcosh C1]
  have r : √(a * n) * √(n * c) = n * √(a * c) := by
    rw [← Real.sqrt_mul (mul_pos ha n0).le, show a * n * (n * c) = n ^ 2 * (a * c) by ring,
      Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq n0.le]
  have i : u * v + τ * √(b ^ 2 - a * c) * ((1 - τ) * √(b ^ 2 - a * c)) = b * n := by
    have j : τ * √(b ^ 2 - a * c) * ((1 - τ) * √(b ^ 2 - a * c)) =
        τ * (1 - τ) * √(b ^ 2 - a * c) ^ 2 := by ring
    rw [j, sq, hu, hv, hn]
    ring
  have q0 : √(a * c) ≠ 0 := (Real.sqrt_pos.2 (mul_pos ha hc)).ne'
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div, r, i,
    div_eq_div_iff (mul_ne_zero n0.ne' q0) q0]
  ring

/-- A segment can be divided at each length. -/
theorem exists_division {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : a * c ≤ b ^ 2)
    (hs : s ∈ Set.Icc 0 (Real.arcosh (b / √(a * c)))) : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧
      Real.arcosh (((1 - τ) * a + τ * b) /
        √(a * ((1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c))) = s ∧
      Real.arcosh (((1 - τ) * b + τ * c) /
        √(((1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c) * c)) =
          Real.arcosh (b / √(a * c)) - s := by
  have key := fun τ (h0 : 0 ≤ τ) (h1 : τ ≤ 1) =>
    arcosh_segment (τ := τ) ha hb hc hD h0 h1 rfl rfl rfl
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ τ, f τ = Real.arcosh (((1 - τ) * a + τ * b) /
      √(a * ((1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c))) := ⟨_, fun _ => rfl⟩
  have cf : ContinuousOn f (Set.Icc 0 1) := by
    have c1 : Continuous fun τ : ℝ => (1 - τ) * a + τ * b := by fun_prop
    have c2 : Continuous fun τ : ℝ =>
        √(a * ((1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c)) :=
      Real.continuous_sqrt.comp (by fun_prop : Continuous fun τ : ℝ =>
        a * ((1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c))
    have c3 : ContinuousOn (fun τ : ℝ => ((1 - τ) * a + τ * b) /
        √(a * ((1 - τ) ^ 2 * a + 2 * τ * (1 - τ) * b + τ ^ 2 * c))) (Set.Icc 0 1) :=
      c1.continuousOn.div c2.continuousOn fun τ hτ =>
        (Real.sqrt_pos.2 (mul_pos ha (key τ hτ.1 hτ.2).1)).ne'
    exact (Real.continuousOn_arcosh.comp c3 fun τ hτ => (key τ hτ.1 hτ.2).2.1).congr
      fun τ _ => hf τ
  have f0 : f 0 = 0 := by
    have e : ((1 - (0 : ℝ)) * a + 0 * b) /
        √(a * ((1 - 0) ^ 2 * a + 2 * 0 * (1 - 0) * b + 0 ^ 2 * c)) = 1 := by
      have e1 : (1 - (0 : ℝ)) * a + 0 * b = a := by ring
      have e2 : a * ((1 - (0 : ℝ)) ^ 2 * a + 2 * 0 * (1 - 0) * b + 0 ^ 2 * c) = a * a := by ring
      rw [e1, e2, Real.sqrt_mul_self ha.le, div_self ha.ne']
    rw [hf, e]
    exact (Real.arcosh_eq_zero_iff le_rfl).2 rfl
  have f1 : f 1 = Real.arcosh (b / √(a * c)) := by
    have e1 : (1 - (1 : ℝ)) * a + 1 * b = b := by ring
    have e2 : a * ((1 - (1 : ℝ)) ^ 2 * a + 2 * 1 * (1 - 1) * b + 1 ^ 2 * c) = a * c := by ring
    rw [hf, e1, e2]
  rw [← f0, ← f1] at hs
  obtain ⟨τ, ⟨h0, h1⟩, h⟩ := intermediate_value_Icc zero_le_one cf hs
  rw [hf] at h
  refine ⟨τ, h0, h1, h, ?_⟩
  have k := (key τ h0 h1).2.2
  rw [h] at k
  linarith

theorem le_arcosh_sq {a b c A : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (h : a + c ≤ 2 * b) (hA : b ≤ A) :
    (2 * b - a - c) / A ≤ Real.arcosh (b / √(a * c)) ^ 2 := by
  have b1 : 1 ≤ b := by linarith
  have ac : 0 < a * c := mul_pos (by linarith) (by linarith)
  have k0 : (a + c) ^ 2 ≤ (2 * b) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
  have k1 : a * c ≤ b ^ 2 := by nlinarith [sq_nonneg (a - c)]
  obtain ⟨r1, -⟩ := arcosh_div_sqrt ac (by linarith : 0 < b) (Real.sqrt_nonneg (b ^ 2 - a * c)) (by
    rw [Real.sq_sqrt (sub_nonneg.2 k1)]
    ring)
  have r0 : 0 < b / √(a * c) := by linarith
  have h1 := Real.cosh_le_exp_half_sq (Real.arcosh (b / √(a * c)))
  rw [Real.cosh_arcosh r1] at h1
  have h2 := (Real.one_sub_inv_le_log_of_pos r0).trans ((Real.log_le_iff_le_exp r0).2 h1)
  have h3 : (b / √(a * c))⁻¹ ≤ (a + c) / (2 * b) := by
    have m : √(a * c) ≤ (a + c) / 2 :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (a - c)]⟩
    rw [inv_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right m (by linarith : (0 : ℝ) ≤ b)]
  have e : (a + c) / (2 * b) * (2 * b) = a + c := div_mul_cancel₀ _ (by linarith)
  have h4 : 1 - (a + c) / (2 * b) ≤ Real.arcosh (b / √(a * c)) ^ 2 / 2 := by linarith
  have m1 := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ 2 * b)
  have m2 := mul_le_mul_of_nonneg_left hA (sq_nonneg (Real.arcosh (b / √(a * c))))
  rw [sub_mul, e, one_mul] at m1
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem arcosh_le {a b c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : 0 < b) (h : a * c ≤ b ^ 2) :
    Real.arcosh (b / √(a * c)) ≤ √(b ^ 2 - a * c) := by
  have ac : 1 ≤ a * c := by nlinarith
  obtain ⟨r1, r2⟩ := arcosh_div_sqrt (by linarith : 0 < a * c) hb
    (Real.sqrt_nonneg (b ^ 2 - a * c)) (by
      rw [Real.sq_sqrt (sub_nonneg.2 h)]
      ring)
  have k := Real.self_le_sinh_iff.2 (Real.arcosh_nonneg r1)
  rw [r2] at k
  have s : 1 ≤ √(a * c) := (Real.le_sqrt zero_le_one (by linarith)).2 (by rw [one_pow]; exact ac)
  exact k.trans (div_le_self (Real.sqrt_nonneg _) s)

end Lengths

/-! ### The form -/

section Form

variable {V W : Type*} [Fintype V] [Fintype W]

theorem bodyForm_comm (z : ℝ) (p q : (V → ℝ) × (W → ℝ)) : bodyForm z p q = bodyForm z q p := by
  have s1 : ∑ a, p.1 a * q.1 a = ∑ a, q.1 a * p.1 a :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  have s2 : ∑ j, (1 - (p.2 j - 1) * (q.2 j - 1)) = ∑ j, (1 - (q.2 j - 1) * (p.2 j - 1)) :=
    Finset.sum_congr rfl fun j _ => by ring
  unfold bodyForm
  rw [s1, s2]

/-- The point with the parameter `τ` on the segment from `p` to `q`. -/
def combo (τ : ℝ) (p q : (V → ℝ) × (W → ℝ)) : (V → ℝ) × (W → ℝ) :=
  (fun a => (1 - τ) * p.1 a + τ * q.1 a, fun j => (1 - τ) * p.2 j + τ * q.2 j)

theorem bodyForm_combo (z τ : ℝ) (p q r : (V → ℝ) × (W → ℝ)) :
    bodyForm z (combo τ p q) r = (1 - τ) * bodyForm z p r + τ * bodyForm z q r := by
  have s1 : ∑ a, (combo τ p q).1 a * r.1 a =
      (1 - τ) * ∑ a, p.1 a * r.1 a + τ * ∑ a, q.1 a * r.1 a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    show ((1 - τ) * p.1 a + τ * q.1 a) * r.1 a = _
    ring
  have s2 : ∑ j, (1 - ((combo τ p q).2 j - 1) * (r.2 j - 1)) =
      (1 - τ) * ∑ j, (1 - (p.2 j - 1) * (r.2 j - 1)) +
        τ * ∑ j, (1 - (q.2 j - 1) * (r.2 j - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show 1 - ((1 - τ) * p.2 j + τ * q.2 j - 1) * (r.2 j - 1) = _
    ring
  unfold bodyForm
  rw [s1, s2]
  ring

theorem bodyForm_combo_self (z τ : ℝ) (p q : (V → ℝ) × (W → ℝ)) :
    bodyForm z (combo τ p q) (combo τ p q) = (1 - τ) ^ 2 * bodyForm z p p +
      2 * τ * (1 - τ) * bodyForm z p q + τ ^ 2 * bodyForm z q q := by
  rw [bodyForm_combo, bodyForm_comm z p (combo τ p q), bodyForm_comm z q (combo τ p q),
    bodyForm_combo, bodyForm_combo, bodyForm_comm z q p]
  ring

/-- `2b - a - c` is a positive definite quadratic form in `p - q`. -/
theorem bodyForm_quad (z : ℝ) (p q : (V → ℝ) × (W → ℝ)) :
    2 * bodyForm z p q - bodyForm z p p - bodyForm z q q =
      (Real.cosh z - 1) * ∑ a, (p.1 a - q.1 a) ^ 2 + Real.sinh z ^ 2 * ∑ j, (p.2 j - q.2 j) ^ 2 := by
  have s1 : ∑ a, (p.1 a - q.1 a) ^ 2 =
      ∑ a, p.1 a * p.1 a + ∑ a, q.1 a * q.1 a - 2 * ∑ a, p.1 a * q.1 a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have s2 : ∑ j, (p.2 j - q.2 j) ^ 2 = 2 * ∑ j, (1 - (p.2 j - 1) * (q.2 j - 1)) -
      (∑ j, (1 - (p.2 j - 1) * (p.2 j - 1)) + ∑ j, (1 - (q.2 j - 1) * (q.2 j - 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold bodyForm
  rw [s1, s2]
  ring

theorem sum_le_card_mul {ι : Type*} [Fintype ι] {f : ι → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) :
    ∑ i, f i ≤ Fintype.card ι * r :=
  (Finset.sum_le_card_nsmul _ _ r fun i _ => h i).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])

end Form

/-! ### The points of `body K X` -/

section Points

variable {V W : Type*} [Fintype V] [Fintype W] {K : Cx V} {X : V → Cx W}

omit [Fintype W] in
theorem body_coords (p : body K X) : (∀ a, 0 ≤ p.1.1 a ∧ p.1.1 a ≤ 1) ∧ ∑ a, p.1.1 a = 1 ∧
    ∀ j, 0 ≤ p.1.2 j ∧ p.1.2 j ≤ 2 := by
  obtain ⟨⟨h1, h2, -⟩, h3, -⟩ := p.2
  refine ⟨fun a => ⟨h1 a, ?_⟩, h2, h3⟩
  rw [← h2]
  exact Finset.single_le_sum (f := p.1.1) (fun b _ => h1 b) (Finset.mem_univ a)

theorem one_le_bodyForm (z : ℝ) (p : body K X) : 1 ≤ bodyForm z p.1 p.1 := by
  obtain ⟨h1, h2, h3⟩ := body_coords p
  have s1 : ∑ a, p.1.1 a * p.1.1 a ≤ 1 := by
    rw [← h2]
    exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (h1 a).1 (h1 a).2
  have s2 : 0 ≤ ∑ j, (1 - (p.1.2 j - 1) * (p.1.2 j - 1)) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have k := mul_nonneg (h3 j).1 (sub_nonneg.2 (h3 j).2)
    linarith
  have c := Real.one_le_cosh z
  have m1 := mul_le_mul_of_nonneg_left s1 (sub_nonneg.2 c)
  have m2 := mul_nonneg (sq_nonneg (Real.sinh z)) s2
  unfold bodyForm
  linarith

theorem bodyForm_le (z : ℝ) (p q : body K X) :
    bodyForm z p.1 q.1 ≤ Real.cosh z + Real.sinh z ^ 2 * (Fintype.card W * 2) := by
  obtain ⟨h1, -, h3⟩ := body_coords p
  obtain ⟨k1, -, k3⟩ := body_coords q
  have s1 : 0 ≤ ∑ a, p.1.1 a * q.1.1 a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (h1 a).1 (k1 a).1
  have s2 : ∑ j, (1 - (p.1.2 j - 1) * (q.1.2 j - 1)) ≤ Fintype.card W * 2 :=
    sum_le_card_mul fun j => by
      nlinarith [mul_nonneg (h3 j).1 (k3 j).1,
        mul_nonneg (sub_nonneg.2 (h3 j).2) (sub_nonneg.2 (k3 j).2)]
  have c := Real.one_le_cosh z
  have m1 := mul_nonneg (sub_nonneg.2 c) s1
  have m2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg (Real.sinh z))
  unfold bodyForm
  linarith

theorem abs_coord_le (p q : body K X) : (∀ a, |p.1.1 a - q.1.1 a| ≤ dist p q) ∧
    ∀ j, |p.1.2 j - q.1.2 j| ≤ dist p q := by
  have e : dist p q = max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) := by
    rw [Subtype.dist_eq, Prod.dist_eq]
  rw [e]
  refine ⟨fun a => ?_, fun j => ?_⟩
  · rw [← Real.dist_eq]
    exact (dist_le_pi_dist p.1.1 q.1.1 a).trans (le_max_left _ _)
  · rw [← Real.dist_eq]
    exact (dist_le_pi_dist p.1.2 q.1.2 j).trans (le_max_right _ _)

theorem dist_sq_le (p q : body K X) :
    dist p q ^ 2 ≤ ∑ a, (p.1.1 a - q.1.1 a) ^ 2 + ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := by
  have n1 : 0 ≤ ∑ a, (p.1.1 a - q.1.1 a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have n2 : 0 ≤ ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have e : dist p q = max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) := by
    rw [Subtype.dist_eq, Prod.dist_eq]
  have k : dist p q ≤ √(∑ a, (p.1.1 a - q.1.1 a) ^ 2 + ∑ j, (p.1.2 j - q.1.2 j) ^ 2) := by
    rw [e]
    refine max_le ((dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun a => ?_)
      ((dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun j => ?_)
    · rw [Real.dist_eq]
      refine Real.abs_le_sqrt ?_
      have m := Finset.single_le_sum (f := fun a => (p.1.1 a - q.1.1 a) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ a)
      have m' : (p.1.1 a - q.1.1 a) ^ 2 ≤ ∑ a, (p.1.1 a - q.1.1 a) ^ 2 := m
      linarith
    · rw [Real.dist_eq]
      refine Real.abs_le_sqrt ?_
      have m := Finset.single_le_sum (f := fun j => (p.1.2 j - q.1.2 j) ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ j)
      have m' : (p.1.2 j - q.1.2 j) ^ 2 ≤ ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := m
      linarith
  exact (Real.le_sqrt dist_nonneg (add_nonneg n1 n2)).1 k

/-- The constant in the upper bounds. -/
noncomputable def bodyConst (V W : Type*) [Fintype V] [Fintype W] (z : ℝ) : ℝ :=
  (Real.cosh z - 1) * Fintype.card V + Real.sinh z ^ 2 * Fintype.card W

theorem bodyConst_nonneg (z : ℝ) : 0 ≤ bodyConst V W z :=
  add_nonneg (mul_nonneg (sub_nonneg.2 (Real.one_le_cosh z)) (Nat.cast_nonneg _))
    (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem bodyForm_quad_le (z : ℝ) (p q : body K X) :
    2 * bodyForm z p.1 q.1 - bodyForm z p.1 p.1 - bodyForm z q.1 q.1 ≤
      bodyConst V W z * dist p q ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_coord_le p q
  have t : ∀ r : ℝ, |r| ≤ dist p q → r ^ 2 ≤ dist p q ^ 2 := fun r h => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg r) h 2
  have s1 : ∑ a, (p.1.1 a - q.1.1 a) ^ 2 ≤ Fintype.card V * dist p q ^ 2 :=
    sum_le_card_mul fun a => t _ (h1 a)
  have s2 : ∑ j, (p.1.2 j - q.1.2 j) ^ 2 ≤ Fintype.card W * dist p q ^ 2 :=
    sum_le_card_mul fun j => t _ (h2 j)
  have m1 := mul_le_mul_of_nonneg_left s1 (sub_nonneg.2 (Real.one_le_cosh z))
  have m2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg (Real.sinh z))
  rw [bodyForm_quad]
  refine (add_le_add m1 m2).trans_eq ?_
  unfold bodyConst
  ring

theorem bodyForm_sub_le (z : ℝ) (p q : body K X) :
    bodyForm z p.1 p.1 - bodyForm z q.1 q.1 ≤ 2 * bodyConst V W z * dist p q := by
  obtain ⟨h1, h2⟩ := abs_coord_le p q
  obtain ⟨p1, -, p3⟩ := body_coords p
  obtain ⟨q1, -, q3⟩ := body_coords q
  have d0 : 0 ≤ dist p q := dist_nonneg
  have s1 : ∑ a, (q.1.1 a * q.1.1 a - p.1.1 a * p.1.1 a) ≤ Fintype.card V * (2 * dist p q) :=
    sum_le_card_mul fun a => by
      have e : q.1.1 a * q.1.1 a - p.1.1 a * p.1.1 a =
          -(p.1.1 a - q.1.1 a) * (p.1.1 a + q.1.1 a) := by ring
      have b1 := (abs_le.1 (h1 a)).1
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : -(p.1.1 a - q.1.1 a) ≤ dist p q)
        (add_nonneg (p1 a).1 (q1 a).1), mul_le_mul_of_nonneg_left
          (by linarith [(p1 a).2, (q1 a).2] : p.1.1 a + q.1.1 a ≤ 2) d0]
  have s2 : ∑ j, ((1 - (p.1.2 j - 1) * (p.1.2 j - 1)) - (1 - (q.1.2 j - 1) * (q.1.2 j - 1))) ≤
      Fintype.card W * (2 * dist p q) :=
    sum_le_card_mul fun j => by
      have e : (1 - (p.1.2 j - 1) * (p.1.2 j - 1)) - (1 - (q.1.2 j - 1) * (q.1.2 j - 1)) =
          (p.1.2 j - q.1.2 j) * (2 - p.1.2 j - q.1.2 j) := by ring
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul (h2 j) (abs_le.2 ⟨by linarith [(p3 j).2, (q3 j).2],
        by linarith [(p3 j).1, (q3 j).1]⟩) (abs_nonneg _) d0
  rw [Finset.sum_sub_distrib] at s1 s2
  have m1 := mul_le_mul_of_nonneg_left s1 (sub_nonneg.2 (Real.one_le_cosh z))
  have m2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg (Real.sinh z))
  have e : bodyForm z p.1 p.1 - bodyForm z q.1 q.1 =
      (Real.cosh z - 1) * (∑ a, q.1.1 a * q.1.1 a - ∑ a, p.1.1 a * p.1.1 a) +
        Real.sinh z ^ 2 * (∑ j, (1 - (p.1.2 j - 1) * (p.1.2 j - 1)) -
          ∑ j, (1 - (q.1.2 j - 1) * (q.1.2 j - 1))) := by
    unfold bodyForm
    ring
  rw [e]
  refine (add_le_add m1 m2).trans_eq ?_
  unfold bodyConst
  ring

theorem bodyForm_add_le (z : ℝ) (p q : body K X) :
    bodyForm z p.1 p.1 + bodyForm z q.1 q.1 ≤ 2 * bodyForm z p.1 q.1 := by
  have n1 : 0 ≤ ∑ a, (p.1.1 a - q.1.1 a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have n2 : 0 ≤ ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have e := bodyForm_quad z p.1 q.1
  have m1 := mul_nonneg (sub_nonneg.2 (Real.one_le_cosh z)) n1
  have m2 := mul_nonneg (sq_nonneg (Real.sinh z)) n2
  linarith

theorem bodyForm_mul_le (z : ℝ) (p q : body K X) :
    bodyForm z p.1 p.1 * bodyForm z q.1 q.1 ≤ bodyForm z p.1 q.1 ^ 2 := by
  have a1 := one_le_bodyForm z p
  have c1 := one_le_bodyForm z q
  have h := pow_le_pow_left₀ (by linarith) (bodyForm_add_le z p q) 2
  nlinarith [sq_nonneg (bodyForm z p.1 p.1 - bodyForm z q.1 q.1)]

/-- The point with the parameter `τ` between two points of a cell lies in the same cell. -/
theorem combo_mem {p q : body K X} (h : bodyCell p q) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ∃ m : body K X, m.1 = combo τ p.1 q.1 ∧ bodyCell p m ∧ bodyCell m q := by
  obtain ⟨s, hs, t, ht, hp, hq, hi⟩ := h
  obtain ⟨p1, p2, p3⟩ := body_coords p
  obtain ⟨q1, q2, q3⟩ := body_coords q
  have s0 : 0 ≤ 1 - τ := sub_nonneg.2 h1
  have sup : ∀ a, (combo τ p.1 q.1).1 a ≠ 0 → a ∈ s := by
    intro a ha
    by_contra hn
    apply ha
    have e1 : p.1.1 a = 0 := not_not.1 fun k => hn (hp a k)
    have e2 : q.1.1 a = 0 := not_not.1 fun k => hn (hq a k)
    show (1 - τ) * p.1.1 a + τ * q.1.1 a = 0
    rw [e1, e2, mul_zero, mul_zero, add_zero]
  have fix : ∀ i, i ∉ t → (combo τ p.1 q.1).2 i = p.1.2 i := by
    intro i hit
    show (1 - τ) * p.1.2 i + τ * q.1.2 i = p.1.2 i
    rw [← (hi i hit).1]
    ring
  have mem : combo τ p.1 q.1 ∈ body K X := by
    refine ⟨⟨fun a => ?_, ?_, s, hs, sup⟩, fun i => ⟨?_, ?_⟩, fun t' hne h' v hv => ?_⟩
    · exact add_nonneg (mul_nonneg s0 (p1 a).1) (mul_nonneg h0 (q1 a).1)
    · show ∑ a, ((1 - τ) * p.1.1 a + τ * q.1.1 a) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p2, q2]
      ring
    · exact add_nonneg (mul_nonneg s0 (p3 i).1) (mul_nonneg h0 (q3 i).1)
    · show (1 - τ) * p.1.2 i + τ * q.1.2 i ≤ 2
      nlinarith [mul_le_mul_of_nonneg_left (p3 i).2 s0, mul_le_mul_of_nonneg_left (q3 i).2 h0]
    · have hsub : t' ⊆ t := by
        intro i hit'
        by_contra hit
        obtain ⟨k1, k2⟩ := (h' i).1 hit'
        rw [fix i hit] at k1 k2
        rcases (hi i hit).2 with e | e
        · rw [e] at k1
          exact lt_irrefl _ k1
        · rw [e] at k2
          exact lt_irrefl _ k2
      have k := ht (hne.mono hsub) v (sup v hv)
      exact ((X v).isRelLowerSet_faces k).2 hsub hne
  refine ⟨⟨_, mem⟩, rfl, ⟨s, hs, t, ht, hp, sup, fun i hit => ⟨(fix i hit).symm, (hi i hit).2⟩⟩,
    ⟨s, hs, t, ht, sup, hq, fun i hit => ⟨(fix i hit).trans (hi i hit).1, ?_⟩⟩⟩
  have k := (hi i hit).2
  rw [← fix i hit] at k
  exact k

/-- A segment in a cell can be divided. -/
theorem body_divide (z : ℝ) (p q : body K X) (h : bodyCell p q) :
    ∀ s ∈ Set.Icc 0 (bodyLen z p q), ∃ m, bodyCell p m ∧ bodyCell m q ∧ bodyLen z p m = s ∧
      bodyLen z m q = bodyLen z p q - s := by
  intro s hs
  have a1 := one_le_bodyForm z p
  have c1 := one_le_bodyForm z q
  have b1 := bodyForm_add_le z p q
  obtain ⟨τ, h0, h1, e1, e2⟩ := exists_division (by linarith) (by linarith) (by linarith)
    (bodyForm_mul_le z p q) hs
  obtain ⟨m, hm, m1, m2⟩ := combo_mem h h0 h1
  refine ⟨m, m1, m2, ?_, ?_⟩
  · unfold bodyLen
    rw [hm, bodyForm_combo_self, bodyForm_comm z p.1 (combo τ p.1 q.1), bodyForm_combo,
      bodyForm_comm z q.1 p.1]
    exact e1
  · unfold bodyLen
    rw [hm, bodyForm_combo_self, bodyForm_combo]
    exact e2

/-- Points near `p` lie in a common cell with `p`. -/
theorem body_near (p : body K X) : ∃ ε > 0, ∀ q, dist p q < ε → bodyCell p q := by
  classical
  obtain ⟨-, p2, p3⟩ := body_coords p
  have cV : ∀ a, Continuous fun q : body K X => q.1.1 a := fun a =>
    (continuous_apply a).comp (continuous_fst.comp continuous_subtype_val)
  have cW : ∀ i, Continuous fun q : body K X => q.1.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
  have e1 : ∀ᶠ q in 𝓝 p, ∀ a, p.1.1 a ≠ 0 → q.1.1 a ≠ 0 := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases h : p.1.1 a = 0
    · exact Filter.Eventually.of_forall fun q k => absurd h k
    · exact ((cV a).continuousAt.eventually_ne h).mono fun q k _ => k
  have e2 : ∀ᶠ q in 𝓝 p, ∀ i, (p.1.2 i = 0 ∧ q.1.2 i < 2) ∨ (p.1.2 i = 2 ∧ 0 < q.1.2 i) ∨
      (0 < q.1.2 i ∧ q.1.2 i < 2) := by
    refine Filter.eventually_all.2 fun i => ?_
    rcases (p3 i).1.eq_or_lt with h | h
    · have k : p.1.2 i < 2 := by
        rw [← h]
        exact zero_lt_two
      exact ((cW i).continuousAt.eventually_lt_const k).mono fun q k => Or.inl ⟨h.symm, k⟩
    · have g1 := (cW i).continuousAt.eventually_const_lt h
      rcases (p3 i).2.eq_or_lt with h' | h'
      · exact g1.mono fun q k => Or.inr (Or.inl ⟨h', k⟩)
      · exact (g1.and ((cW i).continuousAt.eventually_lt_const h')).mono fun q k =>
          Or.inr (Or.inr k)
  obtain ⟨ε, hε, k⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨ε, hε, fun q hq => ?_⟩
  rw [dist_comm] at hq
  obtain ⟨k1, k2⟩ := k hq
  obtain ⟨-, q2, q3⟩ := body_coords q
  obtain ⟨⟨-, -, f, hf, q4⟩, -, q5⟩ := q.2
  obtain ⟨a₀, ha₀⟩ : ∃ a, q.1.1 a ≠ 0 := by
    by_contra h
    push Not at h
    have e : ∑ a, q.1.1 a = 0 := Finset.sum_eq_zero fun a _ => h a
    exact zero_ne_one (e.symm.trans q2)
  have mS : ∀ a, a ∈ Finset.univ.filter (fun a => q.1.1 a ≠ 0) ↔ q.1.1 a ≠ 0 := fun a => by simp
  have mT : ∀ i, i ∈ Finset.univ.filter (fun i => 0 < q.1.2 i ∧ q.1.2 i < 2) ↔
      0 < q.1.2 i ∧ q.1.2 i < 2 := fun i => by simp
  refine ⟨Finset.univ.filter (fun a => q.1.1 a ≠ 0), ?_,
    Finset.univ.filter (fun i => 0 < q.1.2 i ∧ q.1.2 i < 2), fun hne v hv => ?_,
    fun a ha => (mS a).2 (k1 a ha), fun a ha => (mS a).2 ha, fun i hi => ?_⟩
  · have hsub : Finset.univ.filter (fun a => q.1.1 a ≠ 0) ⊆ f := fun a ha => q4 a ((mS a).1 ha)
    exact (K.isRelLowerSet_faces hf).2 hsub ⟨a₀, (mS a₀).2 ha₀⟩
  · exact q5 _ hne mT v ((mS v).1 hv)
  · have hi' : ¬ (0 < q.1.2 i ∧ q.1.2 i < 2) := fun k => hi ((mT i).2 k)
    rcases k2 i with ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · have e : q.1.2 i = 0 := by
        rcases (q3 i).1.eq_or_lt with g | g
        · exact g.symm
        · exact absurd ⟨g, h'⟩ hi'
      exact ⟨h.trans e.symm, Or.inl h⟩
    · have e : q.1.2 i = 2 := by
        rcases (q3 i).2.eq_or_lt with g | g
        · exact g
        · exact absurd ⟨h', g⟩ hi'
      exact ⟨h.trans e.symm, Or.inr h⟩
    · exact absurd h hi'

/-- `body K X` is a space with cells in the sense of `IsCellular`. -/
theorem isCellular_body {z : ℝ} (hz : 0 < z) :
    IsCellular (bodyCell (K := K) (X := X)) (bodyLen z) := by
  have C1 : 0 < Real.cosh z - 1 := sub_pos.2 (Real.one_lt_cosh.2 hz.ne')
  have H1 : 0 < Real.sinh z ^ 2 := pow_pos (Real.sinh_pos_iff.2 hz) 2
  obtain ⟨A, hA⟩ : ∃ A, A = Real.cosh z + Real.sinh z ^ 2 * (Fintype.card W * 2) := ⟨_, rfl⟩
  have A0 : 0 < A := by
    rw [hA]
    exact add_pos_of_pos_of_nonneg (Real.cosh_pos z)
      (mul_nonneg H1.le (mul_nonneg (Nat.cast_nonneg _) zero_le_two))
  have le_A : ∀ p q : body K X, bodyForm z p.1 q.1 ≤ A := fun p q => by
    rw [hA]
    exact bodyForm_le z p q
  refine ⟨?_, ?_, body_near, ?_, ?_⟩
  · rintro p q ⟨s, hs, t, ht, h1, h2, h3⟩
    refine ⟨s, hs, t, ht, h2, h1, fun i hi => ⟨(h3 i hi).1.symm, ?_⟩⟩
    rw [← (h3 i hi).1]
    exact (h3 i hi).2
  · intro p q
    unfold bodyLen
    rw [bodyForm_comm z p.1 q.1, mul_comm (bodyForm z p.1 p.1)]
  · -- the lower bound
    obtain ⟨m, hm⟩ : ∃ m, m = min (Real.cosh z - 1) (Real.sinh z ^ 2) := ⟨_, rfl⟩
    have m0 : 0 < m := by
      rw [hm]
      exact lt_min C1 H1
    refine ⟨√(m / A), Real.sqrt_pos.2 (div_pos m0 A0), fun p q _ => ?_⟩
    have n1 : 0 ≤ ∑ a, (p.1.1 a - q.1.1 a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have n2 : 0 ≤ ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have k1 : m * dist p q ^ 2 ≤
        2 * bodyForm z p.1 q.1 - bodyForm z p.1 p.1 - bodyForm z q.1 q.1 := by
      rw [bodyForm_quad]
      have g1 : m ≤ Real.cosh z - 1 := by
        rw [hm]
        exact min_le_left _ _
      have g2 : m ≤ Real.sinh z ^ 2 := by
        rw [hm]
        exact min_le_right _ _
      calc m * dist p q ^ 2
          ≤ m * (∑ a, (p.1.1 a - q.1.1 a) ^ 2 + ∑ j, (p.1.2 j - q.1.2 j) ^ 2) :=
            mul_le_mul_of_nonneg_left (dist_sq_le p q) m0.le
        _ = m * ∑ a, (p.1.1 a - q.1.1 a) ^ 2 + m * ∑ j, (p.1.2 j - q.1.2 j) ^ 2 := mul_add _ _ _
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right g1 n1) (mul_le_mul_of_nonneg_right g2 n2)
    have k2 := le_arcosh_sq (one_le_bodyForm z p) (one_le_bodyForm z q) (bodyForm_add_le z p q)
      (le_A p q)
    have k3 : (√(m / A) * dist p q) ^ 2 ≤ bodyLen z p q ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos m0 A0).le, div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right k1 A0.le).trans k2
    have l0 : 0 ≤ bodyLen z p q := by
      have a1 := one_le_bodyForm z p
      have c1 := one_le_bodyForm z q
      have b1 := bodyForm_add_le z p q
      have a0 : 0 < bodyForm z p.1 p.1 := by linarith
      have c0 : 0 < bodyForm z q.1 q.1 := by linarith
      have b0 : 0 < bodyForm z p.1 q.1 := by linarith
      have r := arcosh_div_sqrt (mul_pos a0 c0) b0
        (Real.sqrt_nonneg (bodyForm z p.1 q.1 ^ 2 - bodyForm z p.1 p.1 * bodyForm z q.1 q.1)) (by
          rw [Real.sq_sqrt (sub_nonneg.2 (bodyForm_mul_le z p q))]
          ring)
      exact Real.arcosh_nonneg r.1
    by_contra hn
    push Not at hn
    exact absurd (pow_lt_pow_left₀ hn l0 two_ne_zero) (not_lt.2 k3)
  · -- the upper bound
    obtain ⟨M, hM⟩ : ∃ M, M = bodyConst V W z := ⟨_, rfl⟩
    have M0 : 0 ≤ M := by
      rw [hM]
      exact bodyConst_nonneg z
    have c0 : 0 ≤ M ^ 2 + 2 * A * M := by positivity
    refine ⟨M ^ 2 + 2 * A * M + 1, by linarith, fun p q _ => ?_⟩
    have a1 := one_le_bodyForm z p
    have c1 := one_le_bodyForm z q
    have b1 := bodyForm_add_le z p q
    have d0 : 0 ≤ dist p q := dist_nonneg
    have q1 := bodyForm_quad_le z p q
    have s1 := bodyForm_sub_le z p q
    have s2 := bodyForm_sub_le z q p
    rw [dist_comm q p] at s2
    rw [← hM] at q1 s1 s2
    have k := arcosh_le a1 c1 (by linarith : 0 < bodyForm z p.1 q.1) (bodyForm_mul_le z p q)
    refine k.trans (Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) d0, ?_⟩)
    have a2 := le_A p p
    have c2 := le_A q q
    have b2 := le_A p q
    obtain ⟨a, ha⟩ : ∃ a, a = bodyForm z p.1 p.1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = bodyForm z p.1 q.1 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = bodyForm z q.1 q.1 := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist p q := ⟨_, rfl⟩
    rw [← ha] at a1 a2 b1 q1 s1 s2
    rw [← hc] at c1 c2 b1 q1 s1 s2
    rw [← hb] at b1 b2 q1
    rw [← hδ] at d0 q1 s1 s2
    rw [← ha, ← hb, ← hc, ← hδ]
    -- `b² - ac = ((a - c) / 2)² + (2b - a - c) (2b + a + c) / 4`
    have e : b ^ 2 - a * c = ((a - c) / 2) ^ 2 + (2 * b - a - c) * ((2 * b + a + c) / 4) := by ring
    have t1 : ((a - c) / 2) ^ 2 ≤ (M * δ) ^ 2 := by
      rw [← sq_abs ((a - c) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
    have t2 : (2 * b - a - c) * ((2 * b + a + c) / 4) ≤ M * δ ^ 2 * A :=
      mul_le_mul q1 (by linarith) (by linarith) (mul_nonneg M0 (sq_nonneg δ))
    have t3 : (M ^ 2 + 2 * A * M) * δ ^ 2 ≤ ((M ^ 2 + 2 * A * M + 1) * δ) ^ 2 := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
      nlinarith [sq_nonneg (M ^ 2 + 2 * A * M)]
    have t4 : 0 ≤ M * δ ^ 2 * A := mul_nonneg (mul_nonneg M0 (sq_nonneg δ)) A0.le
    rw [e]
    refine le_trans ?_ t3
    calc ((a - c) / 2) ^ 2 + (2 * b - a - c) * ((2 * b + a + c) / 4)
        ≤ (M * δ) ^ 2 + M * δ ^ 2 * A := add_le_add t1 t2
      _ ≤ (M * δ) ^ 2 + M * δ ^ 2 * A + M * δ ^ 2 * A := le_add_of_nonneg_right t4
      _ = (M ^ 2 + 2 * A * M) * δ ^ 2 := by ring

end Points

/-- PART M7. The input is that `body K X` is compact. -/
theorem bodyMetricExists (hc : ∀ (V W : Type) [Fintype V] [Fintype W] (K : Cx V) (X : V → Cx W),
    CompactSpace (body K X)) : BodyMetricExists := by
  intro V W _ _ K X conn z hz
  haveI := hc V W K X
  obtain ⟨d, d1, d2⟩ := exists_chainMetric (isCellular_body (K := K) (X := X) hz)
  have c : @CompactSpace _ d.toUniformSpace.toTopologicalSpace := by
    rw [d2]
    exact hc V W K X
  exact ⟨d, d1, d2, @IsChainMetric.isGeodesicSpace _ d c _ _ d1 (body_divide z)⟩

end SmoothCAT
