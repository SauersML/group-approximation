import GroupApproximation.SmoothCAT.GramForm
import GroupApproximation.SmoothCAT.ChainMetric

/-!
# Limits of isometric circles

Let `G` be a Gram matrix on the complex `L`. If there are matrices `G'` arbitrarily near `G` for which
`L` contains an isometric circle with a length in `[r, 2π]`, then `L` with the matrix `G` contains one
too (`exists_circle_of_frequently`).

The circle is the limit of the circles, point by point, along an ultrafilter. It is not longer than it
should be, because a short chain for `G'` gives a chain for `G` that is almost as short
(`chain_normal`). It is not shorter, because a fixed chain for `G` gives chains for the matrices `G'`
whose lengths converge (`chain_nearby`).

`IsCircleOf L G l f` says that `f`, with period `1`, is an isometric circle of length `l`. It speaks only
of the lengths of chains, so no metric is needed for the matrices `G'`.
-/

open Filter Real
open scoped Topology

namespace SmoothCAT

/-! ### Circles in spherical spaces -/

/-- If the balls of radius `r` are CAT(1), then there is no isometric circle of length less than
`2 r`. -/
theorem not_hasCircle_of_ball {X : Type*} [MetricSpace X] {r l : ℝ}
    (h : ∀ x : X, IsSpherical (Metric.ball x r)) (l0 : 0 < l) (l1 : l < 2 * π) (hr : l / 2 < r) :
    ¬ HasCircle X l := by
  rintro ⟨c, per, iso⟩
  have d : ∀ s t, s ≤ t → t - s ≤ l / 2 → dist (c s) (c t) = t - s := by
    intro s t h1 h2
    have e : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
    rw [iso s t (by rw [e]; exact h2), e]
  have per' : c (3 * l / 4) = c (-(l / 4)) := by
    rw [← per (-(l / 4))]
    congr 1
    ring
  have q1 : dist (c 0) (c (l / 2)) = l / 2 := by
    rw [d 0 (l / 2) (by linarith) (by linarith)]
    ring
  have q2 : dist (c 0) (c (l / 4)) = l / 4 := by
    rw [d 0 (l / 4) (by linarith) (by linarith)]
    ring
  have q3 : dist (c (l / 4)) (c (l / 2)) = l / 4 := by
    rw [d (l / 4) (l / 2) (by linarith) (by linarith)]
    ring
  have q4 : dist (c 0) (c (-(l / 4))) = l / 4 := by
    rw [dist_comm, d (-(l / 4)) 0 (by linarith) (by linarith)]
    ring
  have q5 : dist (c (l / 2)) (c (-(l / 4))) = l / 4 := by
    rw [← per', d (l / 2) (3 * l / 4) (by linarith) (by linarith)]
    ring
  have q6 : dist (c (l / 4)) (c (-(l / 4))) = l / 2 := by
    rw [dist_comm, d (-(l / 4)) (l / 4) (by linarith) (by linarith)]
    ring
  have m0 : c 0 ∈ Metric.ball (c 0) r := Metric.mem_ball_self (by linarith)
  have m1 : c (l / 2) ∈ Metric.ball (c 0) r := Metric.mem_ball'.2 (by rw [q1]; exact hr)
  have m2 : c (l / 4) ∈ Metric.ball (c 0) r := Metric.mem_ball'.2 (by rw [q2]; linarith)
  have m3 : c (-(l / 4)) ∈ Metric.ball (c 0) r := Metric.mem_ball'.2 (by rw [q4]; linarith)
  have k1 : dist (c 0) (c (l / 2)) < π := by
    rw [q1]
    linarith
  have k2 : dist (c 0) (c (l / 4)) + dist (c (l / 4)) (c (l / 2)) = dist (c 0) (c (l / 2)) := by
    rw [q1, q2, q3]
    ring
  have k : sin (dist (c (l / 4)) (c (l / 2))) * cos (dist (c 0) (c (-(l / 4)))) +
      sin (dist (c 0) (c (l / 4))) * cos (dist (c (l / 2)) (c (-(l / 4)))) ≤
        sin (dist (c 0) (c (l / 2))) * cos (dist (c (l / 4)) (c (-(l / 4)))) :=
    (h (c 0)).stewart ⟨c 0, m0⟩ ⟨c (l / 2), m1⟩ ⟨c (l / 4), m2⟩ k1 k2 ⟨c (-(l / 4)), m3⟩
  rw [q1, q2, q3, q4, q5, q6] at k
  have e : sin (l / 2) = 2 * sin (l / 4) * cos (l / 4) := by
    rw [← sin_two_mul]
    congr 1
    ring
  have S0 : 0 < sin (l / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have C1 : cos (l / 2) < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : l / 2 ≤ π) (by linarith)
    rwa [cos_zero] at this
  have := mul_lt_mul_of_pos_left C1 S0
  linarith

/-! ### Vectors of length one -/

section Unit

variable {U : Type*} [Fintype U] {L : Cx U} {κ M : ℝ} {G G' : Matrix U U ℝ}

omit [Fintype U] in
theorem carries_of_cone {x : U → ℝ} (hx : x ∈ L.cone) (h0 : x ≠ 0) : Carries L x :=
  hx.2.resolve_left h0

theorem ne_zero_of_form {x : U → ℝ} (h : gramForm G x x = 1) : x ≠ 0 := by
  rintro rfl
  rw [gramForm_zero_left] at h
  exact zero_ne_one h

/-- `x`, divided by its length for the matrix `G`. -/
noncomputable def gramUnit (G : Matrix U U ℝ) (x : U → ℝ) : U → ℝ := (√(gramForm G x x))⁻¹ • x

theorem gramUnit_supp {x : U → ℝ} {a : U} (h : gramUnit G x a ≠ 0) : x a ≠ 0 := by
  have h' : (√(gramForm G x x))⁻¹ * x a ≠ 0 := h
  exact right_ne_zero_of_mul h'

theorem gramForm_gramUnit (x y : U → ℝ) : gramForm G (gramUnit G x) (gramUnit G y) =
    (√(gramForm G x x))⁻¹ * ((√(gramForm G y y))⁻¹ * gramForm G x y) := by
  unfold gramUnit
  rw [gramForm_smul_left, gramForm_smul_right]

theorem gramUnit_of_one {x : U → ℝ} (h : gramForm G x x = 1) : gramUnit G x = x := by
  unfold gramUnit
  rw [h, sqrt_one, inv_one, one_smul]

theorem Good.form_pos (H : Good L κ M G) (hκ : 0 < κ) {x : U → ℝ} (hx : Carries L x)
    (h0 : x ≠ 0) : 0 < gramForm G x x := by
  obtain ⟨s, hs, k⟩ := hx
  exact (H.isGram hκ).pos s hs x k h0

/-- The unit vectors in the cone lie in a box that depends on `κ` only. -/
theorem Good.mem_box (H : Good L κ M G) (hκ : 0 < κ) {x : U → ℝ} (hx : x ∈ L.cone)
    (h1 : gramForm G x x = 1) :
    x ∈ Set.univ.pi fun _ : U => Set.Icc (-(1 / κ + 1)) (1 / κ + 1) := by
  have κ1 : 0 < 1 / κ := one_div_pos.2 hκ
  refine Set.mem_univ_pi.2 fun a => abs_le.1 (abs_le_of_sq_le_sq ?_ (by linarith only [κ1]))
  have k1 := H.low _ (carries_of_cone hx (ne_zero_of_form h1))
  rw [h1] at k1
  have k2 : x a ^ 2 ≤ ∑ b, x b ^ 2 :=
    Finset.single_le_sum (f := fun b => x b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have k3 : ∑ b, x b ^ 2 ≤ 1 / κ := by
    rw [le_div_iff₀ hκ, mul_comm]
    exact k1
  have k4 : 1 / κ ≤ (1 / κ + 1) ^ 2 := by nlinarith only [sq_nonneg (1 / κ), κ1]
  exact k2.trans (k3.trans k4)

theorem gramUnit_mem (H : Good L κ M G) (hκ : 0 < κ) {x : U → ℝ} (hx : x ∈ L.cone) (h0 : x ≠ 0) :
    gramUnit G x ∈ L.cone ∧ gramForm G (gramUnit G x) (gramUnit G x) = 1 := by
  have p := H.form_pos hκ (carries_of_cone hx h0) h0
  have r : 0 < √(gramForm G x x) := sqrt_pos.2 p
  refine ⟨⟨fun a => mul_nonneg (inv_nonneg.2 r.le) (hx.1 a),
    Or.inr ((carries_of_cone hx h0).smul _)⟩, ?_⟩
  rw [gramForm_gramUnit, ← mul_assoc, ← mul_inv, mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']

/-- The point of `L` for the matrix `G` in the direction of a point for another matrix. -/
noncomputable def normal (H : Good L κ M G) (hκ : 0 < κ) (x : Sph L G') : Sph L G :=
  ⟨gramUnit G x.1, gramUnit_mem H hκ x.2.1 (ne_zero_of_form x.2.2)⟩

theorem cell_normal (H : Good L κ M G) (hκ : 0 < κ) {x y : Sph L G'} (h : Sph.cell x y) :
    Sph.cell (normal H hκ x) (normal H hκ y) := by
  obtain ⟨s, hs, k1, k2⟩ := h
  exact ⟨s, hs, fun a ha => k1 a (gramUnit_supp ha), fun a ha => k2 a (gramUnit_supp ha)⟩

/-! ### Comparison of the lengths for two matrices -/

/-- If the forms of `G` and `G'` differ by a factor of at most `1 + ε`, then an arc of length at most
`ε` for `G'` is at most `q` times longer for `G`. -/
theorem arccos_normal_le (H : Good L κ M G) (H' : Good L κ M G') (hκ : 0 < κ) {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (e : (1 + ε) ^ 2 ≤ q ^ 2 * (1 - (1 + ε) ^ 2 * ε ^ 2 / 4))
    (n1 : ∀ v, Carries L v → gramForm G v v ≤ (1 + ε) * gramForm G' v v)
    (n2 : ∀ v, Carries L v → gramForm G' v v ≤ (1 + ε) * gramForm G v v) {x y : Sph L G'}
    (hc : Sph.cell x y) (hl : Sph.len x y ≤ ε) :
    Sph.len (normal H hκ x) (normal H hκ y) ≤ q * Sph.len x y := by
  have x0 := ne_zero_of_form x.2.2
  have y0 := ne_zero_of_form y.2.2
  have cx := carries_of_cone x.2.1 x0
  have cy := carries_of_cone y.2.1 y0
  obtain ⟨a, ha⟩ : ∃ a, a = √(gramForm G x.1 x.1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(gramForm G y.1 y.1) := ⟨_, rfl⟩
  have gx := H.form_pos hκ cx x0
  have gy := H.form_pos hκ cy y0
  have a0 : 0 < a := by
    rw [ha]
    exact sqrt_pos.2 gx
  have b0 : 0 < b := by
    rw [hb]
    exact sqrt_pos.2 gy
  have a2 : gramForm G x.1 x.1 = a ^ 2 := by rw [ha, sq_sqrt gx.le]
  have b2 : gramForm G y.1 y.1 = b ^ 2 := by rw [hb, sq_sqrt gy.le]
  obtain ⟨K, hK⟩ : ∃ K, K = gramForm G (normal H hκ x).1 (normal H hκ y).1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = gramForm G' x.1 y.1 := ⟨_, rfl⟩
  have Kab : gramForm G x.1 y.1 = a * b * K := by
    have e1 : K = a⁻¹ * (b⁻¹ * gramForm G x.1 y.1) := by
      rw [hK, ha, hb]
      exact gramForm_gramUnit x.1 y.1
    have e2 : a * b * (a⁻¹ * (b⁻¹ * gramForm G x.1 y.1)) =
        a * a⁻¹ * (b * b⁻¹) * gramForm G x.1 y.1 := by ring
    rw [e1, e2, mul_inv_cancel₀ a0.ne', mul_inv_cancel₀ b0.ne', one_mul, one_mul]
  have mK := H.form_mem hκ (cell_normal H hκ hc) (normal H hκ x).2.2 (normal H hκ y).2.2
  have mk := H'.form_mem hκ hc x.2.2 y.2.2
  rw [← hK] at mK
  rw [← hk] at mk
  have w : 1 ≤ (1 + ε) * (a * b) := by
    have w1 := n2 _ cx
    have w2 := n2 _ cy
    rw [x.2.2, a2] at w1
    rw [y.2.2, b2] at w2
    refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 ?_
    calc (1 : ℝ) ^ 2 = 1 * 1 := by norm_num
      _ ≤ (1 + ε) * a ^ 2 * ((1 + ε) * b ^ 2) := mul_le_mul w1 w2 zero_le_one (by positivity)
      _ = ((1 + ε) * (a * b)) ^ 2 := by ring
  have f1 : a * b * (2 - 2 * K) ≤ (1 + ε) * (2 - 2 * k) := by
    have w1 := n1 _ (carries_sub hc)
    rw [gramForm_sub_self H.symm, gramForm_sub_self H'.symm, x.2.2, y.2.2, a2, b2, Kab, ← hk] at w1
    nlinarith only [w1, sq_nonneg (a - b)]
  have f2 : 2 - 2 * K ≤ (1 + ε) ^ 2 * (2 - 2 * k) := by
    have w1 := mul_le_mul_of_nonneg_right w (by linarith only [mK.2] : 0 ≤ 2 - 2 * K)
    have w2 := mul_le_mul_of_nonneg_left f1 (by linarith only [hε] : 0 ≤ 1 + ε)
    calc 2 - 2 * K = 1 * (2 - 2 * K) := (one_mul _).symm
      _ ≤ (1 + ε) * (a * b) * (2 - 2 * K) := w1
      _ = (1 + ε) * (a * b * (2 - 2 * K)) := by ring
      _ ≤ (1 + ε) * ((1 + ε) * (2 - 2 * k)) := w2
      _ = (1 + ε) ^ 2 * (2 - 2 * k) := by ring
  obtain ⟨A, hA⟩ : ∃ A, A = arccos K := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = arccos k := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    exact arccos_nonneg _
  have B0 : 0 ≤ B := by
    rw [hB]
    exact arccos_nonneg _
  have B1 : B ≤ ε := by
    rw [hB, hk]
    exact hl
  have g1 : 2 - 2 * k ≤ B ^ 2 := by
    rw [hB]
    exact two_sub_le_arccos_sq mk.1 mk.2
  have g2 : A ^ 2 * ((1 + K) / 2) ≤ 2 - 2 * K := by
    rw [hA]
    exact arccos_sq_mul_le mK.1 mK.2
  have sq0 : (0 : ℝ) < (1 + ε) ^ 2 := by positivity
  have f3 : 2 - 2 * K ≤ (1 + ε) ^ 2 * B ^ 2 := f2.trans (mul_le_mul_of_nonneg_left g1 sq0.le)
  have f4 : (1 + ε) ^ 2 * B ^ 2 ≤ (1 + ε) ^ 2 * ε ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B0 B1 2) sq0.le
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - (1 + ε) ^ 2 * ε ^ 2 / 4 := ⟨_, rfl⟩
  rw [← hz] at e
  have z0 : 0 < z := by
    by_contra n
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) (not_lt.1 n)
    linarith only [this, e, sq0]
  have g3 : A ^ 2 * z ≤ (q * B) ^ 2 * z := by
    have z1 : z ≤ (1 + K) / 2 := by linarith only [hz, f3, f4]
    calc A ^ 2 * z ≤ A ^ 2 * ((1 + K) / 2) := mul_le_mul_of_nonneg_left z1 (sq_nonneg A)
      _ ≤ (1 + ε) ^ 2 * B ^ 2 := g2.trans f3
      _ ≤ q ^ 2 * z * B ^ 2 := mul_le_mul_of_nonneg_right e (sq_nonneg B)
      _ = (q * B) ^ 2 * z := by ring
  have g4 : A ≤ q * B :=
    (pow_le_pow_iff_left₀ A0 (mul_nonneg hq B0) two_ne_zero).1 (le_of_mul_le_mul_right g3 z0)
  rw [hA, hB, hK, hk] at g4
  exact g4

/-- A short chain for `G'` gives a chain for `G` that is at most `q` times longer. -/
theorem chain_normal (H : Good L κ M G) (H' : Good L κ M G') (hκ : 0 < κ) {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (e : (1 + ε) ^ 2 ≤ q ^ 2 * (1 - (1 + ε) ^ 2 * ε ^ 2 / 4))
    (n1 : ∀ v, Carries L v → gramForm G v v ≤ (1 + ε) * gramForm G' v v)
    (n2 : ∀ v, Carries L v → gramForm G' v v ≤ (1 + ε) * gramForm G v v) {x y : Sph L G'} {a : ℝ}
    (k : Chain Sph.cell Sph.len x y a) :
    0 ≤ a ∧ (a ≤ ε → ∃ b ≤ q * a, Chain Sph.cell Sph.len (normal H hκ x) (normal H hκ y) b) := by
  induction k with
  | nil _ => exact ⟨le_rfl, fun _ => ⟨0, (mul_zero q).ge, Chain.nil _⟩⟩
  | @cons x y _ _ h1 _ ih =>
    obtain ⟨a0, ih⟩ := ih
    have l0 : 0 ≤ Sph.len x y := arccos_nonneg _
    refine ⟨add_nonneg l0 a0, fun h => ?_⟩
    obtain ⟨_, hb, c⟩ := ih (by linarith)
    refine ⟨_, ?_, Chain.cons (cell_normal H hκ h1) c⟩
    rw [mul_add]
    exact add_le_add (arccos_normal_le H H' hκ hε hq e n1 n2 h1 (by linarith)) hb

theorem abs_gramForm_sub_le {θ : ℝ} (h : ∀ a b, |G' a b - G a b| ≤ θ) (v : U → ℝ) :
    |gramForm G' v v - gramForm G v v| ≤ θ * (Fintype.card U * ∑ a, v a ^ 2) := by
  have e : gramForm G' v v - gramForm G v v = ∑ a, ∑ b, v a * (G' a b - G a b) * v b := by
    unfold gramForm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ a, ∑ b, |v a| * θ * |v b| = θ * (∑ a, |v a|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have θ0 : ∀ _ : U, 0 ≤ θ := fun a => (abs_nonneg _).trans (h a a)
  have e3 : (∑ a, |v a|) ^ 2 ≤ Fintype.card U * ∑ a, v a ^ 2 := by
    have k := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset U)) (f := fun a => |v a|)
    simp only [sq_abs, Finset.card_univ] at k
    exact k
  have e4 : |∑ a, ∑ b, v a * (G' a b - G a b) * v b| ≤ ∑ a, ∑ b, |v a| * θ * |v b| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h a b) (abs_nonneg _))
      (abs_nonneg _)
  rw [e]
  refine e4.trans ?_
  rw [e2]
  rcases isEmpty_or_nonempty U with _ | ⟨⟨u⟩⟩
  · simp
  · exact mul_le_mul_of_nonneg_left e3 (θ0 u)

/-- The forms of matrices near `G` differ from the form of `G` by a factor near `1`. -/
theorem Good.eventually_near (H : Good L κ M G) (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G' in 𝓝 G, Good L κ M G' →
      (∀ v, Carries L v → gramForm G v v ≤ (1 + ε) * gramForm G' v v) ∧
        ∀ v, Carries L v → gramForm G' v v ≤ (1 + ε) * gramForm G v v := by
  have N : (0 : ℝ) < Fintype.card U + 1 := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ε * κ / (Fintype.card U + 1) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by
    rw [hθ]
    exact div_pos (mul_pos hε hκ) N
  have θ1 : θ * Fintype.card U ≤ ε * κ := by
    have k : θ * (Fintype.card U + 1) = ε * κ := by rw [hθ, div_mul_cancel₀ _ N.ne']
    rw [← k]
    exact mul_le_mul_of_nonneg_left (by linarith) θ0.le
  have ev : ∀ᶠ G' in 𝓝 G, ∀ a b, |G' a b - G a b| ≤ θ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have c : Continuous fun G' : Matrix U U ℝ => G' a b := continuous_id.matrix_elem a b
    exact (c.tendsto G) (Metric.closedBall_mem_nhds (G a b) θ0)
  refine ev.mono fun G' h H' => ?_
  have k : ∀ v : U → ℝ, |gramForm G' v v - gramForm G v v| ≤ ε * (κ * ∑ a, v a ^ 2) := by
    intro v
    refine (abs_gramForm_sub_le h v).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right θ1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro v hv
    have k1 := (abs_le.1 (k v)).1
    have k2 := mul_le_mul_of_nonneg_left (H'.low v hv) hε.le
    linarith
  · intro v hv
    have k1 := (abs_le.1 (k v)).2
    have k2 := mul_le_mul_of_nonneg_left (H.low v hv) hε.le
    linarith

/-- A factor `q > 1` is enough for all short arcs and all matrices near `G`. -/
theorem exists_eps {q : ℝ} (hq : 1 < q) :
    ∃ ε > 0, ε ≤ 1 ∧ (1 + ε) ^ 2 ≤ q ^ 2 * (1 - (1 + ε) ^ 2 * ε ^ 2 / 4) := by
  have c1 : Continuous fun ε : ℝ => (1 + ε) ^ 2 := by fun_prop
  have c2 : Continuous fun ε : ℝ => q ^ 2 * (1 - (1 + ε) ^ 2 * ε ^ 2 / 4) := by
    fun_prop
  have z : ((1 : ℝ) + 0) ^ 2 < q ^ 2 * (1 - (1 + 0) ^ 2 * 0 ^ 2 / 4) := by
    calc ((1 : ℝ) + 0) ^ 2 = 1 := by norm_num
      _ < q ^ 2 := one_lt_pow₀ hq two_ne_zero
      _ = q ^ 2 * (1 - (1 + 0) ^ 2 * 0 ^ 2 / 4) := by ring
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), (1 + ε) ^ 2 < q ^ 2 * (1 - (1 + ε) ^ 2 * ε ^ 2 / 4) :=
    (isOpen_lt c1 c2).mem_nhds z
  obtain ⟨δ, hδ, k⟩ := Metric.eventually_nhds_iff.1 ev
  have p : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  refine ⟨min (δ / 2) 1, p, min_le_right _ _, (k ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos p]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-! ### Convergence -/

section Limits

variable {ι : Type*} {l : Filter ι} {Γ : ι → Matrix U U ℝ} {ξ η : ι → U → ℝ} {x y : U → ℝ}

theorem tendsto_gramForm (hΓ : Tendsto Γ l (𝓝 G)) (hξ : Tendsto ξ l (𝓝 x))
    (hη : Tendsto η l (𝓝 y)) :
    Tendsto (fun i => gramForm (Γ i) (ξ i) (η i)) l (𝓝 (gramForm G x y)) := by
  unfold gramForm
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  have c : Continuous fun G' : Matrix U U ℝ => G' a b := continuous_id.matrix_elem a b
  have k : Tendsto (fun i => Γ i a b) l (𝓝 (G a b)) := (c.tendsto G).comp hΓ
  exact ((tendsto_pi_nhds.1 hξ a).mul k).mul (tendsto_pi_nhds.1 hη b)

theorem tendsto_arccos (hΓ : Tendsto Γ l (𝓝 G)) (hξ : Tendsto ξ l (𝓝 x))
    (hη : Tendsto η l (𝓝 y)) :
    Tendsto (fun i => arccos (gramForm (Γ i) (ξ i) (η i))) l (𝓝 (arccos (gramForm G x y))) :=
  (continuous_arccos.tendsto _).comp (tendsto_gramForm hΓ hξ hη)

theorem tendsto_gramUnit (hΓ : Tendsto Γ l (𝓝 G)) (hξ : Tendsto ξ l (𝓝 x))
    (hx : gramForm G x x = 1) : Tendsto (fun i => gramUnit (Γ i) (ξ i)) l (𝓝 x) := by
  have k := (tendsto_gramForm hΓ hξ hξ).sqrt
  rw [hx, sqrt_one] at k
  have k2 := (k.inv₀ one_ne_zero).smul hξ
  rw [inv_one, one_smul] at k2
  exact k2

theorem eventually_supp (hξ : Tendsto ξ l (𝓝 x)) : ∀ᶠ i in l, ∀ a, x a ≠ 0 → ξ i a ≠ 0 := by
  refine eventually_all.2 fun a => ?_
  by_cases h : x a = 0
  · exact Eventually.of_forall fun _ h' => absurd h h'
  · exact ((tendsto_pi_nhds.1 hξ a).eventually_ne h).mono fun _ hi _ => hi

end Limits

/-- A fixed chain for `G` gives chains for the matrices near `G` that are not much longer. -/
theorem chain_nearby (hκ : 0 < κ) {x y : Sph L G} {a : ℝ} (k : Chain Sph.cell Sph.len x y a) :
    ∀ ε > 0, ∀ᶠ G' in 𝓝 G, ∀ H' : Good L κ M G',
      ∃ b < a + ε, Chain Sph.cell Sph.len (normal H' hκ x) (normal H' hκ y) b := by
  induction k with
  | nil _ =>
    intro ε hε
    exact Eventually.of_forall fun _ _ => ⟨0, by linarith, Chain.nil _⟩
  | @cons x y _ _ h1 _ ih =>
    intro ε hε
    have t : Tendsto (fun G' : Matrix U U ℝ => arccos (gramForm G' (gramUnit G' x.1) (gramUnit G' y.1)))
        (𝓝 G) (𝓝 (arccos (gramForm G x.1 y.1))) :=
      tendsto_arccos tendsto_id (tendsto_gramUnit tendsto_id tendsto_const_nhds x.2.2)
        (tendsto_gramUnit tendsto_id tendsto_const_nhds y.2.2)
    have ev : ∀ᶠ G' in 𝓝 G, arccos (gramForm G' (gramUnit G' x.1) (gramUnit G' y.1)) <
        arccos (gramForm G x.1 y.1) + ε / 2 := t (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
    filter_upwards [ev, ih (ε / 2) (half_pos hε)] with _ g1 g2 H'
    obtain ⟨_, hb, c⟩ := g2 H'
    refine ⟨_, ?_, Chain.cons (cell_normal H' hκ h1) c⟩
    have g3 : Sph.len (normal H' hκ x) (normal H' hκ y) < Sph.len x y + ε / 2 := g1
    linarith

/-! ### Circles -/

/-- `f` is an isometric circle of length `l` in `L` with the matrix `G`, with the period `1`: the
distance of `f s` and `f t` is `l |s - t|` for `|s - t| ≤ 1 / 2`. -/
structure IsCircleOf (L : Cx U) (G : Matrix U U ℝ) (l : ℝ) (f : ℝ → U → ℝ) : Prop where
  mem : ∀ s, f s ∈ L.cone ∧ gramForm G (f s) (f s) = 1
  per : ∀ s, f (s + 1) = f s
  short : ∀ s t, |s - t| ≤ 1 / 2 → l * |s - t| < π → ∀ a > l * |s - t|,
    ∃ b < a, Chain Sph.cell Sph.len (⟨f s, mem s⟩ : Sph L G) ⟨f t, mem t⟩ b
  long : ∀ s t, |s - t| ≤ 1 / 2 → ∀ b,
    Chain Sph.cell Sph.len (⟨f s, mem s⟩ : Sph L G) ⟨f t, mem t⟩ b → l * |s - t| ≤ b

theorem cut_dist_le {P : Type*} {d : MetricSpace P} {cell : P → P → Prop} {len : P → P → ℝ}
    (h : IsCutChainMetric d cell len) {x y : P} {a : ℝ} (k : Chain cell len x y a) :
    dist x y ≤ a := by
  induction k with
  | nil x => exact (dist_self x).le
  | cons h1 _ ih => exact (dist_triangle _ _ _).trans (add_le_add (h.le _ _ h1) ih)

theorem isCircleOf_of_hasCircle {d : MetricSpace (Sph L G)} (hd : IsLinkMetric L G d) {l : ℝ}
    (l0 : 0 < l) (h : HasCircle (Sph L G) l) : ∃ f, IsCircleOf L G l f := by
  obtain ⟨c, per, iso⟩ := h
  have key : ∀ s t, |s - t| ≤ 1 / 2 → dist (c (l * s)) (c (l * t)) = l * |s - t| := by
    intro s t hst
    have e : |l * s - l * t| = l * |s - t| := by rw [← mul_sub, abs_mul, abs_of_pos l0]
    have h : |l * s - l * t| ≤ l / 2 := by
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hst l0.le]
    rw [iso _ _ h, e]
  refine ⟨fun s => (c (l * s)).1, fun s => (c (l * s)).2, fun s => ?_, fun s t hst hπ a ha => ?_,
    fun s t hst _ k => ?_⟩
  · show (c (l * (s + 1))).1 = (c (l * s)).1
    rw [mul_add, mul_one, per]
  · rw [← key s t hst] at hπ ha
    exact hd.chain _ _ hπ a ha
  · rw [← key s t hst]
    exact cut_dist_le hd k

/-- A map that does not increase short distances by more than the factor `K` has this property for all
distances. -/
theorem dist_le_of_local {X : Type*} [MetricSpace X] {D : ℝ → X} {K δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s t, |s - t| < δ → dist (D s) (D t) ≤ K * |s - t|) (s t : ℝ) :
    dist (D s) (D t) ≤ K * |s - t| := by
  have k : ∀ n : ℕ, ∀ s t, |s - t| < 2 ^ n * δ → dist (D s) (D t) ≤ K * |s - t| := by
    intro n
    induction n with
    | zero =>
      intro s t hst
      rw [pow_zero, one_mul] at hst
      exact h s t hst
    | succ n ih =>
      intro s t hst
      have e1 : |s - (s + t) / 2| = |s - t| / 2 := by
        have : s - (s + t) / 2 = (s - t) / 2 := by ring
        rw [this, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have e2 : |(s + t) / 2 - t| = |s - t| / 2 := by
        have : (s + t) / 2 - t = (s - t) / 2 := by ring
        rw [this, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hst' : |s - t| / 2 < 2 ^ n * δ := by
        rw [pow_succ] at hst
        linarith
      have k1 := ih s ((s + t) / 2) (by rw [e1]; exact hst')
      have k2 := ih ((s + t) / 2) t (by rw [e2]; exact hst')
      rw [e1] at k1
      rw [e2] at k2
      have k3 := dist_triangle (D s) (D ((s + t) / 2)) (D t)
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|s - t| / δ) one_lt_two
  exact k n s t ((div_lt_iff₀ hδ).1 hn)

/-- If on short distances `D` increases lengths by at most the factor `q l`, for every `q > 1`, then it
increases all lengths by at most the factor `l`. -/
theorem dist_le_of_factor {X : Type*} [MetricSpace X] {D : ℝ → X} {l : ℝ} (l0 : 0 ≤ l)
    (h : ∀ q > 1, ∃ δ > 0, ∀ s t, |s - t| < δ → dist (D s) (D t) ≤ q * l * |s - t|) (s t : ℝ) :
    dist (D s) (D t) ≤ l * |s - t| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ : ∃ m, m = l * |s - t| := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by
    rw [hm]
    exact mul_nonneg l0 (abs_nonneg _)
  have m1 : 0 < m + 1 := by linarith only [m0]
  obtain ⟨w, hw⟩ : ∃ w, w = ε / (m + 1) := ⟨_, rfl⟩
  have e0 : 0 < w := by
    rw [hw]
    exact div_pos hε m1
  have e1 : w * (m + 1) = ε := by rw [hw, div_mul_cancel₀ _ m1.ne']
  obtain ⟨_, hδ, k⟩ := h (1 + w) (by linarith only [e0])
  have k1 := dist_le_of_local hδ k s t
  rw [mul_assoc, ← hm] at k1
  rw [← hm]
  linarith only [k1, e1, e0]

/-- A circle with the period `1`, scaled to the period `l`. -/
theorem hasCircle_of_unit {X : Type*} [MetricSpace X] {l : ℝ} (l0 : 0 < l) {D : ℝ → X}
    (per : ∀ s, D (s + 1) = D s)
    (h : ∀ s t, |s - t| ≤ 1 / 2 → dist (D s) (D t) = l * |s - t|) : HasCircle X l := by
  refine ⟨fun s => D (s / l), fun s => ?_, fun s t hst => ?_⟩
  · show D ((s + l) / l) = D (s / l)
    rw [add_div, div_self l0.ne', per]
  · show dist (D (s / l)) (D (t / l)) = |s - t|
    have e : |s / l - t / l| = |s - t| / l := by rw [← sub_div, abs_div, abs_of_pos l0]
    have k : |s / l - t / l| ≤ 1 / 2 := by
      rw [e, div_le_iff₀ l0]
      linarith only [hst]
    rw [h _ _ k, e, mul_comm, div_mul_cancel₀ _ l0.ne']

/-- **Limits of isometric circles.** If there are matrices arbitrarily near `G` with an isometric circle
whose length lies in `[r, 2π]`, then there is one for `G`. -/
theorem exists_circle_of_frequently (hκ : 0 < κ) (H : Good L κ M G) {r : ℝ} (r0 : 0 < r)
    (fr : ∃ᶠ G' in 𝓝 G, Good L κ M G' ∧ ∃ l ∈ Set.Icc r (2 * π), ∃ f, IsCircleOf L G' l f)
    (d : MetricSpace (Sph L G)) (hd : IsLinkMetric L G d) :
    ∃ l ∈ Set.Icc r (2 * π), HasCircle (Sph L G) l := by
  classical
  -- the circles, as functions of the matrix
  have ch : ∀ G' : Matrix U U ℝ, ∃ (l : ℝ) (f : ℝ → U → ℝ),
      (Good L κ M G' ∧ ∃ l ∈ Set.Icc r (2 * π), ∃ f, IsCircleOf L G' l f) →
        l ∈ Set.Icc r (2 * π) ∧ IsCircleOf L G' l f := by
    intro G'
    by_cases h : Good L κ M G' ∧ ∃ l ∈ Set.Icc r (2 * π), ∃ f, IsCircleOf L G' l f
    · obtain ⟨-, l, hl, f, hf⟩ := h
      exact ⟨l, f, fun _ => ⟨hl, hf⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose l f hlf using ch
  obtain ⟨P, hP⟩ : ∃ P : Set (Matrix U U ℝ),
      P = {G' | Good L κ M G' ∧ ∃ l ∈ Set.Icc r (2 * π), ∃ f, IsCircleOf L G' l f} := ⟨_, rfl⟩
  have fr' : ∃ᶠ G' in 𝓝 G, G' ∈ P := by
    rw [hP]
    exact fr
  haveI : NeBot (𝓝 G ⊓ 𝓟 P) := frequently_mem_iff_neBot.1 fr'
  obtain ⟨F, hF⟩ : ∃ F : Ultrafilter (Matrix U U ℝ), (F : Filter (Matrix U U ℝ)) ≤ 𝓝 G ⊓ 𝓟 P :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have F1 : (F : Filter (Matrix U U ℝ)) ≤ 𝓝 G := hF.trans inf_le_left
  have u1 : Tendsto (fun G' : Matrix U U ℝ => G') F (𝓝 G) := tendsto_id.mono_left F1
  have u2 : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), G' ∈ P :=
    (hF.trans inf_le_right) (mem_principal_self P)
  rw [hP] at u2
  have good : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), Good L κ M G' := u2.mono fun _ h => h.1
  have circ : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), l G' ∈ Set.Icc r (2 * π) ∧
      IsCircleOf L G' (l G') (f G') := u2.mono fun G' h => hlf G' h
  -- the limits
  have ml : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), l G' ∈ Set.Icc r (2 * π) :=
    circ.mono fun _ h => h.1
  obtain ⟨l₀, hl₀, tl'⟩ := isCompact_iff_ultrafilter_le_nhds'.1
    (isCompact_Icc : IsCompact (Set.Icc r (2 * π))) (F.map l) (Ultrafilter.mem_map.2 ml)
  have tl : Tendsto l F (𝓝 l₀) := tl'
  have lim : ∀ s, ∃ x, Tendsto (fun G' => f G' s) F (𝓝 x) := by
    intro s
    have cR : IsCompact (Set.univ.pi fun _ : U => Set.Icc (-(1 / κ + 1)) (1 / κ + 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have mR : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), f G' s ∈ Set.univ.pi fun _ : U =>
        Set.Icc (-(1 / κ + 1)) (1 / κ + 1) := by
      filter_upwards [good, circ] with _ g1 g2
      exact g1.mem_box hκ (g2.2.mem s).1 (g2.2.mem s).2
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.1 cR (F.map fun G' => f G' s)
      (Ultrafilter.mem_map.2 mR)
    exact ⟨x, hx⟩
  choose C hC using lim
  have mem : ∀ s, C s ∈ L.cone ∧ gramForm G (C s) (C s) = 1 := by
    intro s
    have c1 : gramForm G (C s) (C s) = 1 := by
      refine tendsto_nhds_unique (tendsto_gramForm u1 (hC s) (hC s)) ?_
      exact tendsto_const_nhds.congr' (circ.mono fun _ h => (h.2.mem s).2.symm)
    have c2 : Carries L (C s) := (isClosed_carries L).mem_of_tendsto (hC s)
      (circ.mono fun _ h => carries_of_cone (h.2.mem s).1 (ne_zero_of_form (h.2.mem s).2))
    have c3 : ∀ a, 0 ≤ C s a := fun a => ge_of_tendsto (tendsto_pi_nhds.1 (hC s) a)
      (circ.mono fun _ h => (h.2.mem s).1.1 a)
    exact ⟨⟨c3, Or.inr c2⟩, c1⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → Sph L G, ∀ s, (D s).1 = C s := ⟨fun s => ⟨C s, mem s⟩, fun _ => rfl⟩
  have hC' : ∀ s, Tendsto (fun G' => f G' s) F (𝓝 (D s).1) := by
    intro s
    rw [hD]
    exact hC s
  have supp : ∀ s, ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), ∀ a, (D s).1 a ≠ 0 → f G' s a ≠ 0 :=
    fun s => eventually_supp (hC' s)
  have one : ∀ s, arccos (gramForm G (D s).1 (D s).1) = 0 := by
    intro s
    rw [(D s).2.2, arccos_one]
  have near : ∀ s, Tendsto (fun G' => arccos (gramForm G (D s).1 (gramUnit G (f G' s)))) F (𝓝 0) := by
    intro s
    rw [← one s]
    exact tendsto_arccos tendsto_const_nhds tendsto_const_nhds
      (tendsto_gramUnit tendsto_const_nhds (hC' s) (D s).2.2)
  have near1 : ∀ s, Tendsto (fun G' => arccos (gramForm G' (f G' s) (gramUnit G' (D s).1))) F
      (𝓝 0) := by
    intro s
    rw [← one s]
    exact tendsto_arccos u1 (hC' s) (tendsto_gramUnit u1 tendsto_const_nhds (D s).2.2)
  have near2 : ∀ s, Tendsto (fun G' => arccos (gramForm G' (gramUnit G' (D s).1) (f G' s))) F
      (𝓝 0) := by
    intro s
    rw [← one s]
    exact tendsto_arccos u1 (tendsto_gramUnit u1 tendsto_const_nhds (D s).2.2) (hC' s)
  have l₀0 : 0 < l₀ := r0.trans_le hl₀.1
  -- the limit is not longer
  have up1 : ∀ q > 1, ∃ δ > 0, ∀ s t, |s - t| < δ → dist (D s) (D t) ≤ q * l₀ * |s - t| := by
    intro q hq
    have q0 : 0 < q := one_pos.trans hq
    obtain ⟨ε, ε0, ε1, hε⟩ := exists_eps hq
    have π2 : 0 < 2 * π := mul_pos two_pos pi_pos
    refine ⟨min (1 / 2) (ε / (2 * π)), lt_min (by norm_num) (div_pos ε0 π2), fun s t hst => ?_⟩
    have h1 : |s - t| ≤ 1 / 2 := (hst.trans_le (min_le_left _ _)).le
    have h2 : 2 * π * |s - t| < ε := by
      have k := (lt_div_iff₀ π2).1 (hst.trans_le (min_le_right _ _))
      rwa [mul_comm] at k
    refine le_of_forall_pos_le_add fun ρ hρ => ?_
    have key : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), dist (D s) (D t) ≤
        arccos (gramForm G (D s).1 (gramUnit G (f G' s))) + q * (l G' * |s - t| + ρ / q) +
          arccos (gramForm G (D t).1 (gramUnit G (f G' t))) := by
      filter_upwards [good, circ, (H.eventually_near hκ ε0).filter_mono F1, supp s, supp t] with
        G' g1 g2 g3 cs ct
      obtain ⟨n1, n2⟩ := g3 g1
      obtain ⟨⟨-, l2⟩, hc⟩ := g2
      have lst : l G' * |s - t| < ε :=
        (mul_le_mul_of_nonneg_right l2 (abs_nonneg _)).trans_lt h2
      obtain ⟨a, ha, k⟩ := hc.short s t h1 (by linarith only [lst, ε1, pi_gt_three])
        (min ε (l G' * |s - t| + ρ / q)) (lt_min lst (lt_add_of_pos_right _ (div_pos hρ q0)))
      obtain ⟨b, hb, k'⟩ := (chain_normal H g1 hκ ε0.le q0.le hε n1 n2 k).2
        (ha.le.trans (min_le_left _ _))
      have cell : ∀ s, (∀ a, (D s).1 a ≠ 0 → f G' s a ≠ 0) →
          Sph.cell (D s) (normal H hκ (⟨f G' s, hc.mem s⟩ : Sph L G')) := by
        intro s cs
        obtain ⟨σ, hσ, k⟩ := carries_of_cone (hc.mem s).1 (ne_zero_of_form (hc.mem s).2)
        exact ⟨σ, hσ, fun a ha => k a (cs a ha), fun a ha => k a (gramUnit_supp ha)⟩
      have d1 : dist (D s) (normal H hκ (⟨f G' s, hc.mem s⟩ : Sph L G')) ≤
          arccos (gramForm G (D s).1 (gramUnit G (f G' s))) := hd.le _ _ (cell s cs)
      have d3 : dist (normal H hκ (⟨f G' t, hc.mem t⟩ : Sph L G')) (D t) ≤
          arccos (gramForm G (D t).1 (gramUnit G (f G' t))) := by
        rw [dist_comm]
        exact hd.le _ _ (cell t ct)
      have d2 := cut_dist_le hd k'
      have d4 := mul_le_mul_of_nonneg_left (ha.le.trans (min_le_right _ _)) q0.le
      have d5 := dist_triangle4 (D s) (normal H hκ (⟨f G' s, hc.mem s⟩ : Sph L G'))
        (normal H hκ (⟨f G' t, hc.mem t⟩ : Sph L G')) (D t)
      linarith only [d1, d2, d3, d4, d5, hb]
    have tq : Tendsto (fun G' => q * (l G' * |s - t| + ρ / q)) F
        (𝓝 (q * (l₀ * |s - t| + ρ / q))) :=
      ((tl.mul_const |s - t|).add tendsto_const_nhds).const_mul q
    have k := ge_of_tendsto (((near s).add tq).add (near t)) key
    have e : 0 + q * (l₀ * |s - t| + ρ / q) + 0 = q * l₀ * |s - t| + ρ := by
      have e' : q * (ρ / q) = ρ := by rw [mul_comm, div_mul_cancel₀ _ q0.ne']
      rw [zero_add, add_zero, mul_add, e', mul_assoc]
    rwa [e] at k
  have up : ∀ s t, dist (D s) (D t) ≤ l₀ * |s - t| := dist_le_of_factor l₀0.le up1
  -- the limit is not shorter
  have low : ∀ s t, |s - t| ≤ 1 / 2 → l₀ * |s - t| ≤ dist (D s) (D t) := by
    intro s t hst
    by_contra n
    push Not at n
    have lπ : l₀ * |s - t| ≤ π := by
      have k := mul_le_mul hl₀.2 hst (abs_nonneg _) (mul_pos two_pos pi_pos).le
      linarith only [k]
    obtain ⟨a, ha, k⟩ := hd.chain _ _ (n.trans_le lπ) _ n
    obtain ⟨g, hg⟩ : ∃ g, g = (l₀ * |s - t| - a) / 4 := ⟨_, rfl⟩
    have g0 : 0 < g := by
      rw [hg]
      linarith only [ha]
    have e1 : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), ∀ H' : Good L κ M G', ∃ b < a + g,
        Chain Sph.cell Sph.len (normal H' hκ (D s)) (normal H' hκ (D t)) b :=
      (chain_nearby hκ k g g0).filter_mono F1
    have e2 : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)),
        arccos (gramForm G' (f G' s) (gramUnit G' (D s).1)) < g := near1 s (Iio_mem_nhds g0)
    have e3 : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)),
        arccos (gramForm G' (gramUnit G' (D t).1) (f G' t)) < g := near2 t (Iio_mem_nhds g0)
    have e4 : ∀ᶠ G' in (F : Filter (Matrix U U ℝ)), l₀ * |s - t| - g < l G' * |s - t| :=
      (tl.mul_const |s - t|) (Ioi_mem_nhds (sub_lt_self _ g0))
    obtain ⟨G', g1, g2, h1, h2, h3, h4, cs, ct⟩ := (good.and (circ.and (e1.and (e2.and (e3.and
      (e4.and ((supp s).and (supp t)))))))).exists
    obtain ⟨-, hc⟩ := g2
    obtain ⟨_, hb, k'⟩ := h1 g1
    have c1 : Sph.cell (⟨f G' s, hc.mem s⟩ : Sph L G') (normal g1 hκ (D s)) := by
      obtain ⟨σ, hσ, k⟩ := carries_of_cone (hc.mem s).1 (ne_zero_of_form (hc.mem s).2)
      exact ⟨σ, hσ, k, fun a ha => k a (cs a (gramUnit_supp ha))⟩
    have c2 : Sph.cell (normal g1 hκ (D t)) (⟨f G' t, hc.mem t⟩ : Sph L G') := by
      obtain ⟨σ, hσ, k⟩ := carries_of_cone (hc.mem t).1 (ne_zero_of_form (hc.mem t).2)
      exact ⟨σ, hσ, fun a ha => k a (ct a (gramUnit_supp ha)), k⟩
    have full := hc.long s t hst _ (Chain.cons (len := Sph.len) c1 (k'.append (Chain.single c2)))
    have h2' : Sph.len (⟨f G' s, hc.mem s⟩ : Sph L G') (normal g1 hκ (D s)) < g := h2
    have h3' : Sph.len (normal g1 hκ (D t)) (⟨f G' t, hc.mem t⟩ : Sph L G') < g := h3
    linarith only [full, h2', h3', hb, h4, hg]
  -- the circle
  have per : ∀ s, D (s + 1) = D s := by
    intro s
    refine Subtype.ext ?_
    rw [hD, hD]
    exact tendsto_nhds_unique (hC (s + 1)) ((hC s).congr' (circ.mono fun _ h => (h.2.per s).symm))
  exact ⟨l₀, hl₀, hasCircle_of_unit l₀0 per fun s t h => le_antisymm (up s t) (low s t h)⟩

end Unit

end SmoothCAT
