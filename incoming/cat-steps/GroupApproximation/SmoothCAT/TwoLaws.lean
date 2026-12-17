import GroupApproximation.SmoothCAT.ConicParts

/-!
# Curvature at most `-1` and curvature at most `1` at the same time

The sine and the cosine with the sign `e = 1`, and the hyperbolic sine and cosine with the sign
`e = -1`, satisfy the same formulas (`IsTrig`):

`K (a + b) = K a * K b - e * S a * S b`, `K a ^ 2 + e * S a ^ 2 = 1`.

`HasLaw e S K D Y` says that `Y` satisfies the inequality of Stewart for these functions, and that
`D` is their law of cosines. Each space as in `IsCurved` has such a law
(`IsCurved.exists_model`). So
estimates for both curvatures have one proof.

* `HasLaw.dist_lt`: small balls are convex.
* `HasLaw.angle_le`, `HasLaw.le_angle`: the third side of a triangle, compared with the angle.
* `HasLaw.angle_add`: on a segment the angles at a point add up.
* `HasLaw.even_le`: the angular speed on a segment is constant up to a factor.
-/

open Set Metric Filter Topology

namespace SmoothCAT

/-! ### Estimates for the sine -/

theorem half_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi / 2) : t / 2 ≤ Real.sin t := by
  have k := Real.mul_le_sin h0 h1
  have p : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]
    linarith [Real.pi_le_four]
  have q := mul_le_mul_of_nonneg_right p h0
  linarith

theorem cos_eq_sub_sin_half (θ : ℝ) : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have k := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at k
  linear_combination k + 2 * Real.sin_sq_add_cos_sq (θ / 2)

theorem sinh_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.sinh t ≤ 2 * t := by
  have k1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, h1⟩))).2
  have k2 := Real.add_one_le_exp (-t)
  have k3 : t ^ 2 ≤ t := by
    rw [sq]
    exact mul_le_of_le_one_right h0 h1
  rw [Real.sinh_eq]
  linarith

/-! ### The functions of both geometries -/

/-- `S` and `K` are the sine and the cosine, and `e = 1`, or they are the hyperbolic sine and
cosine, and `e = -1`. -/
def IsTrig (e : ℝ) (S K : ℝ → ℝ) : Prop :=
  (e = 1 ∧ S = Real.sin ∧ K = Real.cos) ∨ (e = -1 ∧ S = Real.sinh ∧ K = Real.cosh)

section

variable {e : ℝ} {S K : ℝ → ℝ} {a b t u v w : ℝ}

theorem isTrig_sin : IsTrig 1 Real.sin Real.cos := Or.inl ⟨rfl, rfl, rfl⟩

theorem IsTrig.sq (T : IsTrig e S K) : e * e = 1 := by
  rcases T with ⟨h, -, -⟩ | ⟨h, -, -⟩
  · rw [h, one_mul]
  · rw [h]
    norm_num

theorem IsTrig.le_one (T : IsTrig e S K) : e ≤ 1 := by
  rcases T with ⟨h, -, -⟩ | ⟨h, -, -⟩
  · exact h.le
  · rw [h]
    norm_num

theorem IsTrig.S_add (T : IsTrig e S K) (a b : ℝ) : S (a + b) = S a * K b + K a * S b := by
  rcases T with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact Real.sin_add a b
  · exact Real.sinh_add a b

theorem IsTrig.S_sub (T : IsTrig e S K) (a b : ℝ) : S (a - b) = S a * K b - K a * S b := by
  rcases T with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact Real.sin_sub a b
  · exact Real.sinh_sub a b

theorem IsTrig.K_add (T : IsTrig e S K) (a b : ℝ) : K (a + b) = K a * K b - e * (S a * S b) := by
  rcases T with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · rw [h, one_mul]
    exact Real.cos_add a b
  · rw [h, Real.cosh_add]
    ring

theorem IsTrig.K_sub (T : IsTrig e S K) (a b : ℝ) : K (a - b) = K a * K b + e * (S a * S b) := by
  rcases T with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · rw [h, one_mul]
    exact Real.cos_sub a b
  · rw [h, Real.cosh_sub]
    ring

theorem IsTrig.K_sq (T : IsTrig e S K) (a : ℝ) : K a ^ 2 + e * S a ^ 2 = 1 := by
  rcases T with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · rw [h, one_mul]
    exact Real.cos_sq_add_sin_sq a
  · rw [h]
    linear_combination Real.cosh_sq a

theorem IsTrig.S_zero (T : IsTrig e S K) : S 0 = 0 := by
  rcases T with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact Real.sin_zero
  · exact Real.sinh_zero

theorem IsTrig.K_zero (T : IsTrig e S K) : K 0 = 1 := by
  rcases T with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Real.cos_zero
  · exact Real.cosh_zero

theorem IsTrig.K_abs (T : IsTrig e S K) (a : ℝ) : K |a| = K a := by
  rcases T with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Real.cos_abs a
  · exact Real.cosh_abs a

theorem IsTrig.continuous_S (T : IsTrig e S K) : Continuous S := by
  rcases T with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact Real.continuous_sin
  · exact Real.continuous_sinh

theorem IsTrig.continuous_K (T : IsTrig e S K) : Continuous K := by
  rcases T with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Real.continuous_cos
  · exact Real.continuous_cosh

theorem IsTrig.half (T : IsTrig e S K) (t : ℝ) : e * (1 - K t) = 2 * S (t / 2) ^ 2 := by
  have k1 := T.K_add (t / 2) (t / 2)
  rw [add_halves] at k1
  have k2 := T.K_sq (t / 2)
  linear_combination (-e) * k1 - e * k2 + 2 * S (t / 2) ^ 2 * T.sq

theorem IsTrig.diff (T : IsTrig e S K) (u v : ℝ) :
    e * K v - e * K u = 2 * (S ((u + v) / 2) * S ((u - v) / 2)) := by
  have k1 := T.K_add ((u + v) / 2) ((u - v) / 2)
  have k2 := T.K_sub ((u + v) / 2) ((u - v) / 2)
  rw [show (u + v) / 2 + (u - v) / 2 = u by ring] at k1
  rw [show (u + v) / 2 - (u - v) / 2 = v by ring] at k2
  linear_combination e * k2 - e * k1 + 2 * (S ((u + v) / 2) * S ((u - v) / 2)) * T.sq

theorem IsTrig.excess (T : IsTrig e S K) (a b : ℝ) :
    e * (S a + S b - S (a + b)) = 2 * (S a * S (b / 2) ^ 2) + 2 * (S b * S (a / 2) ^ 2) := by
  rw [T.S_add]
  linear_combination S a * T.half b + S b * T.half a

theorem IsTrig.S_le (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : t ≤ 1) : S t ≤ 2 * t := by
  rcases T with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact (Real.sin_le t0).trans (by linarith)
  · exact sinh_le_two_mul t0 t1

theorem IsTrig.le_S (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : e = 1 → t ≤ Real.pi / 2) :
    t / 2 ≤ S t := by
  rcases T with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact half_le_sin t0 (t1 h)
  · have k := Real.self_le_sinh_iff.2 t0
    linarith

theorem IsTrig.S_pos (T : IsTrig e S K) (t0 : 0 < t) (t1 : e = 1 → t < Real.pi) : 0 < S t := by
  rcases T with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact Real.sin_pos_of_pos_of_lt_pi t0 (t1 h)
  · exact Real.sinh_pos_iff.2 t0

theorem IsTrig.S_nonneg (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : e = 1 → t ≤ Real.pi) :
    0 ≤ S t := by
  rcases T with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi t0 (t1 h)
  · exact Real.sinh_nonneg_iff.2 t0

theorem IsTrig.K_nonneg (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : e = 1 → t ≤ Real.pi / 2) :
    0 ≤ K t := by
  rcases T with ⟨h, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], t1 h⟩
  · exact (Real.cosh_pos t).le

theorem IsTrig.K_pos (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : e = 1 → t < Real.pi / 2) :
    0 < K t := by
  rcases T with ⟨h, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], t1 h⟩
  · exact Real.cosh_pos t

theorem IsTrig.anti (T : IsTrig e S K) (u0 : 0 ≤ u) (uv : u ≤ v) (v1 : e = 1 → v ≤ Real.pi) :
    e * K v ≤ e * K u := by
  rcases T with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
  · rw [h, one_mul, one_mul]
    exact Real.cos_le_cos_of_nonneg_of_le_pi u0 (v1 h) uv
  · have k : Real.cosh u ≤ Real.cosh v :=
      Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg u0, abs_of_nonneg (u0.trans uv)])
    rw [h]
    linarith

theorem IsTrig.le_of (T : IsTrig e S K) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (u1 : e = 1 → u ≤ Real.pi)
    (h : e * K v ≤ e * K u) : u ≤ v := by
  rcases T with ⟨he, -, rfl⟩ | ⟨he, -, rfl⟩
  · by_contra hn
    have k := Real.cos_lt_cos_of_nonneg_of_le_pi v0 (u1 he) (not_le.1 hn)
    rw [he, one_mul, one_mul] at h
    linarith
  · rw [he] at h
    exact le_of_cosh_le u0 v0 (by linarith)

theorem IsTrig.anti_lt (T : IsTrig e S K) (u0 : 0 ≤ u) (uv : u < v) (v1 : e = 1 → v ≤ Real.pi) :
    e * K v < e * K u :=
  not_le.1 fun h => absurd (T.le_of (u0.trans uv.le) u0 v1 h) (not_le.2 uv)

/-- The square of `S (t / 2)`, for `t` at most `1`. -/
theorem IsTrig.S_half_sq (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : t ≤ 1) : S (t / 2) ^ 2 ≤ t ^ 2 := by
  have k1 := T.S_le (t := t / 2) (by linarith) (by linarith)
  have k2 := T.S_nonneg (t := t / 2) (by linarith) fun _ => by linarith [Real.pi_gt_three]
  exact pow_le_pow_left₀ k2 (by linarith) 2

theorem IsTrig.half_le_K (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 1 / 2 ≤ K t := by
  rcases T with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · have k : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
    have k' : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
    linarith
  · linarith [Real.one_le_cosh t]

theorem IsTrig.K_le (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : t ≤ 1) : K t ≤ 3 := by
  have k1 := T.S_half_sq t0 t1
  have k2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  have k3 := T.half t
  rcases T with ⟨-, -, rfl⟩ | ⟨h, -, rfl⟩
  · linarith [Real.cos_le_one t]
  · rw [h] at k3
    linarith

/-- `S` grows between `x / 2` and `x`. -/
theorem IsTrig.S_gap (T : IsTrig e S K) (t0 : 0 ≤ t) (t1 : t ≤ 1) : t / 8 ≤ S t - S (t / 2) := by
  have k1 := T.S_add (t / 2) (t / 2)
  rw [add_halves] at k1
  have k2 := T.le_S (t := t / 2) (by linarith) fun _ => by linarith [Real.pi_gt_three]
  have k3 : 3 / 4 ≤ K (t / 2) := by
    rcases T with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · have k : 1 - (t / 2) ^ 2 / 2 ≤ Real.cos (t / 2) := Real.one_sub_sq_div_two_le_cos
      have k' : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
      linarith
    · linarith [Real.one_le_cosh (t / 2)]
  have k4 : t / 4 * (1 / 2) ≤ S (t / 2) * (2 * K (t / 2) - 1) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-- An estimate of the difference of two lengths by the difference of the values of `K`. -/
theorem IsTrig.gap (T : IsTrig e S K) (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (w0 : 0 ≤ w)
    (h : e * K u + w ≤ e * K v) (v1 : v ≤ 1) : v ≤ u - w / 4 := by
  have p3 := Real.pi_gt_three
  have vu : v ≤ u := T.le_of v0 u0 (fun _ => by linarith) (by linarith)
  have d := T.diff u v
  have k1 := T.S_le (t := (u + v) / 2) (by linarith) (by linarith)
  have k2 := T.S_le (t := (u - v) / 2) (by linarith) (by linarith)
  have k3 := T.S_nonneg (t := (u - v) / 2) (by linarith) fun _ => by linarith
  have k4 : S ((u + v) / 2) * S ((u - v) / 2) ≤ 2 * (u - v) :=
    mul_le_mul (by linarith) (by linarith) k3 zero_le_two
  linarith

/-- The values of `S` between two bounds. -/
theorem IsTrig.bounds (T : IsTrig e S K) (a0 : 0 < a) (ab : a ≤ b) (b1 : e = 1 → b < Real.pi) :
    ∃ σ τ, 0 < σ ∧ ∀ t, a ≤ t → t ≤ b → σ ≤ S t ∧ S t ≤ τ := by
  have ne : (Icc a b).Nonempty := nonempty_Icc.2 ab
  obtain ⟨u, hu, h1⟩ := isCompact_Icc.exists_isMinOn ne T.continuous_S.continuousOn
  obtain ⟨v, _, h2⟩ := isCompact_Icc.exists_isMaxOn ne T.continuous_S.continuousOn
  exact ⟨S u, S v, T.S_pos (a0.trans_le hu.1) fun h => hu.2.trans_lt (b1 h),
    fun t t0 t1 => ⟨isMinOn_iff.1 h1 t ⟨t0, t1⟩, isMaxOn_iff.1 h2 t ⟨t0, t1⟩⟩⟩

end

/-! ### The law of sines -/

theorem cos_eq_of_add (α β : ℝ) :
    Real.cos β = Real.cos (α + β) * Real.cos α + Real.sin (α + β) * Real.sin α := by
  rw [← Real.cos_sub, add_sub_cancel_left]

/-- On a segment that is seen from the apex under the angle `α + β`. -/
theorem hypLaw_sine {a b c α β : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (h : hypLaw a b α + hypLaw b c β = hypLaw a c (α + β)) :
    Real.sinh (hypLaw a b α) * (Real.sinh c * Real.sin (α + β)) =
      Real.sinh (hypLaw a c (α + β)) * (Real.sinh b * Real.sin α) := by
  have A0 : 0 < Real.cosh b + Real.sinh b * Real.cos α := by
    have k1 := Real.cosh_sub_sinh b
    have k2 := Real.exp_pos (-b)
    have k3 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos α) (Real.sinh_nonneg_iff.2 b0)
    linarith
  obtain ⟨-, k, -⟩ := lorentz_aux (a := hypLaw a b α) (b := hypLaw b c β)
    (A₁ := Real.cosh a + Real.sinh a) (B₁ := 0) (C₁ := Real.cosh a - Real.sinh a)
    (A₂ := Real.cosh c + Real.sinh c * Real.cos (α + β)) (B₂ := Real.sinh c * Real.sin (α + β))
    (C₂ := Real.cosh c - Real.sinh c * Real.cos (α + β))
    (A := Real.cosh b + Real.sinh b * Real.cos α) (B := Real.sinh b * Real.sin α)
    (C := Real.cosh b - Real.sinh b * Real.cos α)
    (by linear_combination Real.cosh_sq a)
    (by linear_combination Real.cosh_sq c -
      Real.sinh c ^ 2 * Real.sin_sq_add_cos_sq (α + β))
    (by linear_combination Real.cosh_sq b - Real.sinh b ^ 2 * Real.sin_sq_add_cos_sq α) A0
    (by
      rw [cosh_hypLaw a0 b0]
      unfold hypCos
      ring)
    (by
      rw [cosh_hypLaw b0 c0]
      unfold hypCos
      rw [cos_eq_of_add α β]
      ring)
    (by
      rw [h, cosh_hypLaw a0 c0]
      unfold hypCos
      ring)
  rw [h, mul_zero, zero_add] at k
  exact k

theorem sphLaw_triangle (a b c α β : ℝ) :
    sphLaw a c (α + β) ≤ sphLaw a b α + sphLaw b c β := by
  have k := InnerProductGeometry.angle_le_angle_add_angle (sphVec a 0) (sphVec b α)
    (sphVec c (α + β))
  rwa [angle_sphVec, angle_sphVec, angle_sphVec, sub_zero, sub_zero, add_sub_cancel_left] at k

/-- Three points of the unit sphere on a segment, in coordinates. -/
theorem sine_aux {a b c α γ s t : ℝ}
    (e1 : Real.cos s = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos α)
    (e2 : Real.cos t = Real.cos b * Real.cos c +
      Real.sin b * Real.sin c * (Real.cos γ * Real.cos α + Real.sin γ * Real.sin α))
    (e3 : Real.cos (s + t) = Real.cos a * Real.cos c + Real.sin a * Real.sin c * Real.cos γ) :
    Real.sin s * (Real.sin c * Real.sin γ) = Real.sin (s + t) * (Real.sin b * Real.sin α) := by
  have T : Real.sin t ^ 2 + Real.sin s ^ 2 + Real.sin (s + t) ^ 2 +
      2 * Real.sin s * Real.sin t * Real.cos (s + t) -
      2 * Real.sin t * Real.sin (s + t) * Real.cos s -
      2 * Real.sin s * Real.sin (s + t) * Real.cos t = 0 := by
    rw [Real.sin_add, Real.cos_add]
    linear_combination (-Real.sin t ^ 2) * Real.sin_sq_add_cos_sq s +
      (-Real.sin s ^ 2) * Real.sin_sq_add_cos_sq t
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sin (s + t) := ⟨_, rfl⟩
  rw [← hσ] at T ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = Real.sin t * Real.cos a + Real.sin s * Real.cos c -
    σ * Real.cos b := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Real.sin t * Real.sin a + Real.sin s * (Real.sin c * Real.cos γ) -
    σ * (Real.sin b * Real.cos α) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.sin s * (Real.sin c * Real.sin γ) -
    σ * (Real.sin b * Real.sin α) := ⟨_, rfl⟩
  have q : U ^ 2 + V ^ 2 + W ^ 2 = 0 := by
    rw [hU, hV, hW]
    linear_combination T + Real.sin t ^ 2 * Real.sin_sq_add_cos_sq a +
      Real.sin s ^ 2 * Real.sin_sq_add_cos_sq c +
      Real.sin s ^ 2 * Real.sin c ^ 2 * Real.sin_sq_add_cos_sq γ +
      σ ^ 2 * Real.sin_sq_add_cos_sq b + σ ^ 2 * Real.sin b ^ 2 * Real.sin_sq_add_cos_sq α -
      2 * Real.sin s * Real.sin t * e3 + 2 * Real.sin t * σ * e1 + 2 * Real.sin s * σ * e2
  have w : W ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg U, sq_nonneg V]) (sq_nonneg W)
  have w0 : W = 0 := pow_eq_zero_iff two_ne_zero |>.1 w
  rw [hW] at w0
  exact sub_eq_zero.1 w0

theorem sphLaw_sine {a b c α β : ℝ} (h : sphLaw a b α + sphLaw b c β = sphLaw a c (α + β)) :
    Real.sin (sphLaw a b α) * (Real.sin c * Real.sin (α + β)) =
      Real.sin (sphLaw a c (α + β)) * (Real.sin b * Real.sin α) := by
  have k := sine_aux (a := a) (b := b) (c := c) (α := α) (γ := α + β) (s := sphLaw a b α)
    (t := sphLaw b c β) (cos_sphLaw a b α) (by rw [cos_sphLaw, ← cos_eq_of_add])
    (by rw [h, cos_sphLaw])
  rwa [h] at k

/-! ### Spaces with their law of cosines -/

/-- `Y` satisfies the inequality of Stewart for `S` and `K`, and `D` is the law of cosines. -/
structure HasLaw (e : ℝ) (S K : ℝ → ℝ) (D : ℝ → ℝ → ℝ → ℝ) (Y : Type*) [MetricSpace Y] :
    Prop where
  trig : IsTrig e S K
  dist_le : e = 1 → ∀ x y : Y, dist x y ≤ Real.pi
  seg : ∀ x y : Y, (e = 1 → dist x y < Real.pi) → ∀ s, 0 ≤ s → s ≤ dist x y →
    ∃ p, dist x p = s ∧ dist p y = dist x y - s
  stewart : ∀ x y p z : Y, (e = 1 → dist x y < Real.pi) → Between x p y →
    e * (S (dist p y) * K (dist x z) + S (dist x p) * K (dist y z)) ≤
      e * (S (dist x y) * K (dist p z))
  nonneg : ∀ a b θ, 0 ≤ a → 0 ≤ b → 0 ≤ D a b θ
  le_pi : e = 1 → ∀ a b θ, D a b θ ≤ Real.pi
  law : ∀ a b θ, 0 ≤ a → 0 ≤ b → K (D a b θ) = K a * K b + e * (S a * S b * Real.cos θ)
  tri : ∀ a b c α β, 0 ≤ a → 0 ≤ b → 0 ≤ c → D a c (α + β) ≤ D a b α + D b c β
  sine : ∀ a b c α β, 0 ≤ a → 0 ≤ b → 0 ≤ c → D a b α + D b c β = D a c (α + β) →
    S (D a b α) * (S c * Real.sin (α + β)) = S (D a c (α + β)) * (S b * Real.sin α)

theorem IsHyperbolic.hasLaw {Y : Type*} [MetricSpace Y] (H : IsHyperbolic Y) :
    HasLaw (-1) Real.sinh Real.cosh hypLaw Y := by
  have ne : ∀ {p : Prop}, (-1 : ℝ) = 1 → p := fun h => absurd h (by norm_num)
  refine
    { trig := Or.inr ⟨rfl, rfl, rfl⟩
      dist_le := fun h => ne h
      seg := fun x y _ s s0 s1 => ?_
      stewart := fun x y p z _ hp => ?_
      nonneg := fun a b θ a0 b0 => hypLaw_nonneg a0 b0 θ
      le_pi := fun h => ne h
      law := fun a b θ a0 b0 => ?_
      tri := fun a b c α β a0 b0 c0 => hypLaw_add a0 b0 c0
      sine := fun a b c α β a0 b0 c0 h => hypLaw_sine a0 b0 c0 h }
  · obtain ⟨γ, g0, g1, g2⟩ := H.geodesic x y
    have d0 : 0 ≤ dist x y := dist_nonneg
    have e1 := g2 0 ⟨le_rfl, d0⟩ s ⟨s0, s1⟩
    have e2 := g2 s ⟨s0, s1⟩ _ ⟨d0, le_rfl⟩
    rw [g0, zero_sub, abs_neg, abs_of_nonneg s0] at e1
    rw [g1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 s1)] at e2
    exact ⟨γ s, e1, e2⟩
  · have k := H.stewart x y p z hp
    linarith
  · rw [cosh_hypLaw a0 b0]
    unfold hypCos
    ring

theorem IsSpherical.hasLaw {Y : Type*} [MetricSpace Y] (H : IsSpherical Y) :
    HasLaw 1 Real.sin Real.cos sphLaw Y where
  trig := isTrig_sin
  dist_le _ := H.le_pi
  seg x y h s s0 s1 := H.seg x y (h rfl) s ⟨s0, s1⟩
  stewart x y p z h hp := by
    have k := H.stewart x y p (h rfl) hp z
    linarith
  nonneg _ _ _ _ _ := Real.arccos_nonneg _
  le_pi _ _ _ _ := Real.arccos_le_pi _
  law a b θ _ _ := by
    rw [one_mul]
    exact cos_sphLaw a b θ
  tri a b c α β _ _ _ := sphLaw_triangle a b c α β
  sine _ _ _ _ _ _ _ _ h := sphLaw_sine h

theorem IsCurved.exists_model {D : ℝ → ℝ → ℝ → ℝ} {Y : Type} [MetricSpace Y] (h : IsCurved D Y) :
    ∃ e S K, HasLaw e S K D Y ∧ (e = 1 → D = sphLaw) := by
  rcases h with ⟨hD, H⟩ | ⟨hD, H⟩
  · rw [hD]
    exact ⟨-1, Real.sinh, Real.cosh, H.hasLaw, fun h => absurd h (by norm_num)⟩
  · rw [hD]
    exact ⟨1, Real.sin, Real.cos, H.hasLaw, fun _ => rfl⟩

section

variable {e : ℝ} {S K : ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ} {Y : Type*} [MetricSpace Y]
  {a b c α β γ θ σ τ : ℝ}

theorem HasLaw.law' (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (θ : ℝ) :
    e * K (D a b θ) = e * (K a * K b) + S a * S b * Real.cos θ := by
  rw [M.law a b θ a0 b0]
  linear_combination S a * S b * Real.cos θ * M.trig.sq

theorem HasLaw.law_zero (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (h : e = 1 → a ≤ Real.pi ∧ b ≤ Real.pi) : D a b 0 = |a - b| := by
  have k : K (D a b 0) = K |a - b| := by
    rw [M.law a b 0 a0 b0, Real.cos_zero, mul_one, M.trig.K_abs, M.trig.K_sub]
  have h1 : e = 1 → |a - b| ≤ Real.pi := fun he =>
    abs_le.2 ⟨by linarith [(h he).2], by linarith [(h he).1]⟩
  exact le_antisymm
    (M.trig.le_of (M.nonneg a b 0 a0 b0) (abs_nonneg _) (fun he => M.le_pi he a b 0)
      (le_of_eq (by rw [k])))
    (M.trig.le_of (abs_nonneg _) (M.nonneg a b 0 a0 b0) h1 (le_of_eq (by rw [k])))

theorem HasLaw.half_sq (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (θ : ℝ) :
    S (D a b θ / 2) ^ 2 = S ((a - b) / 2) ^ 2 + S a * S b * Real.sin (θ / 2) ^ 2 := by
  have k1 := M.trig.half (D a b θ)
  have k2 := M.trig.half (a - b)
  have k3 := M.trig.K_sub a b
  have k4 := M.law' a0 b0 θ
  have k5 := cos_eq_sub_sin_half θ
  linear_combination (-k1 + k2 - k4 + e * k3 + S a * S b * M.trig.sq - S a * S b * k5) / 2

/-- The angle is at most a multiple of the third side. -/
theorem HasLaw.angle_le (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (σ0 : 0 < σ)
    (ha : σ ≤ S a) (hb : σ ≤ S b) (θ0 : 0 ≤ θ) (θ1 : θ ≤ Real.pi) :
    θ ≤ (4 / σ + 4) * D a b θ := by
  have p3 := Real.pi_gt_three
  have k1 := M.half_sq a0 b0 θ
  have d0 := M.nonneg a b θ a0 b0
  obtain ⟨d, hd⟩ : ∃ d, d = D a b θ := ⟨_, rfl⟩
  rw [← hd] at k1 d0 ⊢
  have q0 : 0 ≤ 4 / σ := div_nonneg (by norm_num) σ0.le
  have q1 : 0 ≤ 4 / σ * d := mul_nonneg q0 d0
  rcases le_total d 2 with h | h
  · have s1 := M.trig.S_le (t := d / 2) (by linarith) (by linarith)
    have s2 := M.trig.le_S (t := d / 2) (by linarith) fun _ => by linarith
    have k2 : σ * σ ≤ S a * S b := mul_le_mul ha hb σ0.le (σ0.le.trans ha)
    have k3 := mul_le_mul_of_nonneg_right k2 (sq_nonneg (Real.sin (θ / 2)))
    have k4 : (σ * Real.sin (θ / 2)) ^ 2 ≤ S (d / 2) ^ 2 := by
      rw [k1]
      linarith [sq_nonneg (S ((a - b) / 2))]
    have k5 := (abs_le_of_sq_le_sq' k4 (by linarith)).2
    have k6 := mul_le_mul_of_nonneg_left
      (half_le_sin (t := θ / 2) (by linarith) (by linarith)) σ0.le
    have k7 : 4 / σ * (σ * (θ / 2 / 2)) = θ := by
      rw [← mul_assoc, div_mul_cancel₀ _ σ0.ne']
      ring
    have k8 : 4 / σ * (σ * (θ / 2 / 2)) ≤ 4 / σ * d :=
      mul_le_mul_of_nonneg_left (by linarith) q0
    linarith
  · linarith [Real.pi_le_four]

/-- The base of an isosceles triangle. -/
theorem HasLaw.diag_le (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (ha : 0 ≤ S a) (θ0 : 0 ≤ θ)
    (θ1 : θ ≤ Real.pi) : D a a θ ≤ 2 * (S a * θ) := by
  have k1 := M.half_sq a0 a0 θ
  rw [sub_self, zero_div, M.trig.S_zero] at k1
  have d0 := M.nonneg a a θ a0 a0
  have k2 := M.trig.le_S (t := D a a θ / 2) (by linarith) fun he => by
    linarith [M.le_pi he a a θ]
  have s0 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have k3 : S (D a a θ / 2) ^ 2 ≤ (S a * Real.sin (θ / 2)) ^ 2 := by
    rw [k1]
    exact le_of_eq (by ring)
  have k4 := (abs_le_of_sq_le_sq' k3 (mul_nonneg ha s0)).2
  have k5 := mul_le_mul_of_nonneg_left (Real.sin_le (by linarith : 0 ≤ θ / 2)) ha
  linarith

/-- The third side is at most a multiple of the difference of the other sides and the angle. -/
theorem HasLaw.le_angle (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : 0 ≤ S a)
    (h : e = 1 → a ≤ Real.pi ∧ b ≤ Real.pi) (θ0 : 0 ≤ θ) (θ1 : θ ≤ Real.pi) :
    D a b θ ≤ |a - b| + 2 * (S a * θ) := by
  have k1 := M.tri a a b θ 0 a0 a0 b0
  rw [add_zero, M.law_zero a0 b0 h] at k1
  linarith [M.diag_le a0 ha θ0 θ1]

/-- On a segment the angles add up. -/
theorem HasLaw.angle_add (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (ha : 0 < S a) (hc : 0 < S c) (γ0 : 0 ≤ γ) (h1 : γ ≤ α + β) (h2 : α + β ≤ Real.pi)
    (h : D a b α + D b c β = D a c γ) : α + β = γ := by
  refine le_antisymm ?_ h1
  by_contra hn
  have k1 := Real.cos_lt_cos_of_nonneg_of_le_pi γ0 h2 (not_le.1 hn)
  have k2 := (M.tri a b c α β a0 b0 c0).trans_eq h
  have k3 := M.trig.anti (M.nonneg a c _ a0 c0) k2 fun he => M.le_pi he a c γ
  rw [M.law' a0 c0, M.law' a0 c0] at k3
  have k4 := mul_lt_mul_of_pos_left k1 (mul_pos ha hc)
  linarith

/-- On a segment the angular speed is constant up to a factor. -/
theorem HasLaw.even_le (M : HasLaw e S K D Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (σ0 : 0 < σ) (hc : σ ≤ S c) (hb : 0 ≤ S b) (hb' : S b ≤ τ) (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (hγ : α + β = γ) (γ1 : γ ≤ Real.pi / 2) (h : D a b α + D b c β = D a c γ)
    (h1 : D a c γ ≤ 1) : D a b α * γ ≤ 8 * τ / σ * (α * D a c γ) := by
  have p3 := Real.pi_gt_three
  have s0 := M.nonneg a b α a0 b0
  have s1 := M.nonneg b c β b0 c0
  have k := M.sine a b c α β a0 b0 c0 (by rw [hγ]; exact h)
  rw [hγ] at k
  have d1 := M.trig.le_S s0 fun _ => by linarith
  have d2 := M.trig.S_le (t := D a c γ) (by linarith) h1
  have sγ := half_le_sin (t := γ) (by linarith) γ1
  have sα := Real.sin_nonneg_of_nonneg_of_le_pi α0 (by linarith)
  have τ0 := hb.trans hb'
  have L : D a b α / 2 * (σ * (γ / 2)) ≤ S (D a b α) * (S c * Real.sin γ) :=
    mul_le_mul d1 (mul_le_mul hc sγ (by linarith) (σ0.le.trans hc))
      (mul_nonneg σ0.le (by linarith)) (by linarith)
  have Q : S (D a c γ) * (S b * Real.sin α) ≤ 2 * D a c γ * (τ * α) :=
    mul_le_mul d2 (mul_le_mul hb' (Real.sin_le α0) sα τ0) (mul_nonneg hb sα) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ σ0]
  linarith

/-- Small balls are convex. -/
theorem HasLaw.dist_lt (M : HasLaw e S K D Y) {o x y p : Y} {r : ℝ}
    (r1 : e = 1 → r ≤ Real.pi / 2) (hx : dist x o < r) (hy : dist y o < r)
    (hp : Between x p y) : dist p o < r := by
  have T := M.trig
  have p0 := Real.pi_pos
  have r0 : 0 < r := dist_nonneg.trans_lt hx
  have l1 : e = 1 → dist x y < Real.pi := fun he => by
    linarith [dist_triangle_right x y o, r1 he]
  have k := M.stewart x y p o l1 hp
  have hl : dist x p + dist p y = dist x y := hp
  rw [← hl] at k l1
  have a0 : 0 ≤ dist x p := dist_nonneg
  have b0 : 0 ≤ dist p y := dist_nonneg
  by_contra hn
  have a1 : e = 1 → dist x p < Real.pi := fun he => by linarith [l1 he]
  have b1 : e = 1 → dist p y < Real.pi := fun he => by linarith [l1 he]
  have sa := T.S_nonneg a0 fun he => (a1 he).le
  have sb := T.S_nonneg b0 fun he => (b1 he).le
  have sl := T.S_nonneg (add_nonneg a0 b0) fun he => (l1 he).le
  have rπ : e = 1 → r ≤ Real.pi := fun he => by linarith [r1 he]
  have c1 := T.anti_lt dist_nonneg hx rπ
  have c2 := T.anti_lt dist_nonneg hy rπ
  have c3 := T.anti r0.le (not_lt.1 hn) fun he => M.dist_le he p o
  have x1 := T.excess (dist x p) (dist p y)
  have x2 : 0 ≤ e * (S (dist x p) + S (dist p y) - S (dist x p + dist p y)) * K r := by
    refine mul_nonneg ?_ (T.K_nonneg r0.le r1)
    rw [x1]
    have y1 := mul_nonneg sa (sq_nonneg (S (dist p y / 2)))
    have y2 := mul_nonneg sb (sq_nonneg (S (dist x p / 2)))
    linarith
  have m3 := mul_le_mul_of_nonneg_left c3 sl
  have m2 := mul_nonneg sa (sub_pos.2 c2).le
  have z1 : S (dist p y) * (e * K (dist x o) - e * K r) ≤ 0 := by linarith
  have y1 : dist p y = 0 := by
    by_contra h
    have s := T.S_pos (lt_of_le_of_ne b0 (Ne.symm h)) b1
    linarith [mul_pos s (sub_pos.2 c1)]
  have y2 : p = y := dist_eq_zero.1 y1
  rw [y2] at hn
  exact hn hy

/-- The radius of a cone is at most `π` if the curvature is positive. -/
theorem IsConeAt.radius_le {L : Type*} [MetricSpace L] {z : Y} {R : ℝ} {dir : Y → L}
    (hc : IsConeAt D z R dir) (M : HasLaw e S K D Y) (ξ : L) (he : e = 1) : R ≤ Real.pi := by
  by_contra hn
  have h := not_le.1 hn
  obtain ⟨u, hu, -⟩ := hc.point ξ ((Real.pi + R) / 2) (by linarith [Real.pi_pos]) (by linarith)
  linarith [M.dist_le he z u]

end

end SmoothCAT
