import GroupApproximation.SmoothCAT.BodyMetric
import GroupApproximation.SmoothCAT.ConeChart

/-!
# The hyperbolic law of cosines

`hypLaw a b θ` is the third side of a hyperbolic triangle with the sides `a, b` and the angle `θ`
between them. `isLaw_hypLaw`: it has the properties `IsLaw` of `ConeChart.lean`, for all lengths.
-/

namespace SmoothCAT

/-! ### The hyperbolic law of cosines -/

/-- `cosh` of the third side. -/
noncomputable def hypCos (a b θ : ℝ) : ℝ :=
  Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos θ

/-- The third side of a hyperbolic triangle. -/
noncomputable def hypLaw (a b θ : ℝ) : ℝ := Real.arcosh (hypCos a b θ)

theorem hypCos_mono {a b θ θ' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Real.cos θ' ≤ Real.cos θ) :
    hypCos a b θ ≤ hypCos a b θ' :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.sinh_nonneg_iff.2 ha) (Real.sinh_nonneg_iff.2 hb))) _

theorem one_le_hypCos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) : 1 ≤ hypCos a b θ := by
  have k := hypCos_mono (θ := 0) (θ' := θ) ha hb (by rw [Real.cos_zero]; exact Real.cos_le_one θ)
  have e : hypCos a b 0 = Real.cosh (a - b) := by
    unfold hypCos
    rw [Real.cos_zero, mul_one, Real.cosh_sub]
  rw [e] at k
  exact (Real.one_le_cosh _).trans k

theorem cosh_hypLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    Real.cosh (hypLaw a b θ) = hypCos a b θ := Real.cosh_arcosh (one_le_hypCos ha hb θ)

theorem hypLaw_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) : 0 ≤ hypLaw a b θ :=
  Real.arcosh_nonneg (one_le_hypCos ha hb θ)

theorem le_of_cosh_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : Real.cosh u ≤ Real.cosh v) :
    u ≤ v := by
  have k := Real.cosh_le_cosh.1 h
  rwa [abs_of_nonneg hu, abs_of_nonneg hv] at k

/-- The Gram determinant of three vectors in Minkowski space of dimension 3. -/
theorem gram_det (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) :
    (u0 * u0 - u1 * u1 - u2 * u2) * (v0 * v0 - v1 * v1 - v2 * v2) *
        (w0 * w0 - w1 * w1 - w2 * w2) +
      2 * (u0 * v0 - u1 * v1 - u2 * v2) * (v0 * w0 - v1 * w1 - v2 * w2) *
        (u0 * w0 - u1 * w1 - u2 * w2) -
      (u0 * u0 - u1 * u1 - u2 * u2) * (v0 * w0 - v1 * w1 - v2 * w2) ^ 2 -
      (v0 * v0 - v1 * v1 - v2 * v2) * (u0 * w0 - u1 * w1 - u2 * w2) ^ 2 -
      (w0 * w0 - w1 * w1 - w2 * w2) * (u0 * v0 - u1 * v1 - u2 * v2) ^ 2 =
    (u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0)) ^ 2 := by
  ring

theorem unit_vector (a θ : ℝ) : Real.cosh a * Real.cosh a -
    Real.sinh a * Real.cos θ * (Real.sinh a * Real.cos θ) -
      Real.sinh a * Real.sin θ * (Real.sinh a * Real.sin θ) = 1 := by
  linear_combination Real.cosh_sq a - Real.sinh a ^ 2 * Real.sin_sq_add_cos_sq θ

/-- The triangle inequality, when the two angles add up to at most `π`. -/
theorem hypLaw_add {a b c α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    hypLaw a c (α + β) ≤ hypLaw a b α + hypLaw b c β := by
  have x0 := hypLaw_nonneg ha hb α
  have y0 := hypLaw_nonneg hb hc β
  refine le_of_cosh_le (hypLaw_nonneg ha hc _) (add_nonneg x0 y0) ?_
  rw [cosh_hypLaw ha hc, Real.cosh_add, cosh_hypLaw ha hb, cosh_hypLaw hb hc]
  have d := gram_det (Real.cosh a) (Real.sinh a * Real.cos α) (Real.sinh a * Real.sin α)
    (Real.cosh b) (Real.sinh b) 0 (Real.cosh c) (Real.sinh c * Real.cos β)
    (-(Real.sinh c * Real.sin β))
  have u1 := unit_vector a α
  have w1 : Real.cosh c * Real.cosh c - Real.sinh c * Real.cos β * (Real.sinh c * Real.cos β) -
      -(Real.sinh c * Real.sin β) * -(Real.sinh c * Real.sin β) = 1 := by
    linear_combination unit_vector c β
  have v1 : Real.cosh b * Real.cosh b - Real.sinh b * Real.sinh b - 0 * 0 = 1 := by
    linear_combination Real.cosh_sq b
  have e1 : Real.cosh a * Real.cosh b - Real.sinh a * Real.cos α * Real.sinh b -
      Real.sinh a * Real.sin α * 0 = hypCos a b α := by
    unfold hypCos
    ring
  have e2 : Real.cosh b * Real.cosh c - Real.sinh b * (Real.sinh c * Real.cos β) -
      0 * -(Real.sinh c * Real.sin β) = hypCos b c β := by
    unfold hypCos
    ring
  have e3 : Real.cosh a * Real.cosh c - Real.sinh a * Real.cos α * (Real.sinh c * Real.cos β) -
      Real.sinh a * Real.sin α * -(Real.sinh c * Real.sin β) = hypCos a c (α + β) := by
    unfold hypCos
    rw [Real.cos_add]
    ring
  rw [u1, v1, w1, e1, e2, e3] at d
  have s1 := Real.sinh_sq (hypLaw a b α)
  have s2 := Real.sinh_sq (hypLaw b c β)
  rw [cosh_hypLaw ha hb] at s1
  rw [cosh_hypLaw hb hc] at s2
  have p : 0 ≤ Real.sinh (hypLaw a b α) * Real.sinh (hypLaw b c β) :=
    mul_nonneg (Real.sinh_nonneg_iff.2 x0) (Real.sinh_nonneg_iff.2 y0)
  have q : (hypCos a c (α + β) - hypCos a b α * hypCos b c β) ^ 2 ≤
      (Real.sinh (hypLaw a b α) * Real.sinh (hypLaw b c β)) ^ 2 := by
    rw [mul_pow, s1, s2]
    refine sub_nonneg.1 ((sq_nonneg _).trans_eq (d.symm.trans ?_))
    ring
  linarith [(abs_le_of_sq_le_sq' q p).2]

/-- The third side is cut by a ray between the two other sides. -/
theorem hypLaw_cut {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α + β < Real.pi) :
    ∃ t, 0 < t ∧ t ≤ max a b ∧ hypLaw a t α + hypLaw t b β = hypLaw a b (α + β) := by
  have diag : ∀ x, 0 ≤ x → hypLaw x x 0 = 0 := fun x hx => by
    have e : hypCos x x 0 = 1 := by
      unfold hypCos
      rw [Real.cos_zero]
      linear_combination Real.cosh_sq x
    unfold hypLaw
    rw [e]
    exact (Real.arcosh_eq_zero_iff le_rfl).2 rfl
  rcases hα.eq_or_lt with h0 | α0
  · exact ⟨a, ha, le_max_left _ _, by rw [← h0, diag a ha.le, zero_add, zero_add]⟩
  rcases hβ.eq_or_lt with h0 | β0
  · exact ⟨b, hb, le_max_right _ _, by rw [← h0, diag b hb.le, add_zero, add_zero]⟩
  have A0 : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have B0 : 0 < Real.sinh b := Real.sinh_pos_iff.2 hb
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi α0 (by linarith)
  have sβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi β0 (by linarith)
  have sγ : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h
  -- the parameter of the point on the third side
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sinh b * Real.sin β + Real.sinh a * Real.sin α := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]
    exact add_pos (mul_pos B0 sβ) (mul_pos A0 sα)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.sinh a * Real.sin α / S := ⟨_, rfl⟩
  have τS : τ * S = Real.sinh a * Real.sin α := by
    rw [hτ]
    exact div_mul_cancel₀ _ S0.ne'
  have σS : (1 - τ) * S = Real.sinh b * Real.sin β := by
    rw [sub_mul, τS, one_mul, hS]
    ring
  have τ0 : 0 < τ := pos_of_mul_pos_left (by rw [τS]; exact mul_pos A0 sα) S0.le
  have σ0 : 0 < 1 - τ := pos_of_mul_pos_left (by rw [σS]; exact mul_pos B0 sβ) S0.le
  have bal : (1 - τ) * (Real.sinh a * Real.sin α) = τ * (Real.sinh b * Real.sin β) := by
    rw [← τS, ← σS]
    ring
  obtain ⟨g, hg⟩ : ∃ g, g = hypCos a b (α + β) := ⟨_, rfl⟩
  have g1 : 1 ≤ g := by
    rw [hg]
    exact one_le_hypCos ha.le hb.le _
  have hg' : g = Real.cosh a * Real.cosh b -
      Real.sinh a * Real.sinh b * (Real.cos α * Real.cos β - Real.sin α * Real.sin β) := by
    rw [hg, ← Real.cos_add]
    rfl
  obtain ⟨m0, hm0⟩ : ∃ m, m = (1 - τ) * Real.cosh a + τ * Real.cosh b := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m, m = (1 - τ) * (Real.sinh a * Real.cos α) +
      τ * (Real.sinh b * Real.cos β) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (1 - τ) ^ 2 * 1 + 2 * τ * (1 - τ) * g + τ ^ 2 * 1 := ⟨_, rfl⟩
  obtain ⟨n0, -, sum⟩ := arcosh_segment (a := 1) (b := g) (c := 1) (τ := τ) one_pos (by linarith)
    one_pos (by rw [one_mul]; exact one_le_pow₀ g1) τ0.le (by linarith) hn rfl rfl
  have ca := Real.cosh_sq a
  have cb := Real.cosh_sq b
  have ta := Real.sin_sq_add_cos_sq α
  have tb := Real.sin_sq_add_cos_sq β
  have nm : n = m0 ^ 2 - m1 ^ 2 := by
    rw [hn, hm0, hm1, hg']
    linear_combination (-(1 - τ) ^ 2) * ca - τ ^ 2 * cb +
      (1 - τ) ^ 2 * Real.sinh a ^ 2 * ta + τ ^ 2 * Real.sinh b ^ 2 * tb -
        ((1 - τ) * (Real.sinh a * Real.sin α) - τ * (Real.sinh b * Real.sin β)) * bal
  have m1pos : 0 < m1 := by
    have e : m1 * S = Real.sinh a * Real.sinh b * Real.sin (α + β) := by
      rw [hm1, Real.sin_add]
      linear_combination Real.sinh a * Real.cos α * σS + Real.sinh b * Real.cos β * τS
    refine pos_of_mul_pos_left ?_ S0.le
    rw [e]
    exact mul_pos (mul_pos A0 B0) sγ
  have m0pos : 0 < m0 := by
    rw [hm0]
    exact add_pos (mul_pos σ0 (Real.cosh_pos a)) (mul_pos τ0 (Real.cosh_pos b))
  have rn : 0 < √n := Real.sqrt_pos.2 n0
  have rs : √n ^ 2 = n := Real.sq_sqrt n0.le
  obtain ⟨t, ht⟩ : ∃ t, Real.sinh t = m1 / √n := Real.sinh_surjective _
  have t0 : 0 < t := by
    rw [← Real.sinh_pos_iff, ht]
    exact div_pos m1pos rn
  have ct : Real.cosh t = m0 / √n := by
    have k : Real.cosh t ^ 2 = (m0 / √n) ^ 2 := by
      rw [Real.cosh_sq, ht, div_pow, div_pow, rs, div_add_one n0.ne']
      congr 1
      linear_combination nm
    exact (pow_left_inj₀ (Real.cosh_pos t).le (div_pos m0pos rn).le two_ne_zero).1 k
  refine ⟨t, t0, ?_, ?_⟩
  · refine le_of_cosh_le t0.le (ha.le.trans (le_max_left _ _)) ?_
    have n1 : 1 ≤ n := by
      have k := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two τ0.le) σ0.le) (sub_nonneg.2 g1)
      have e : n = 1 + 2 * τ * (1 - τ) * (g - 1) := by
        rw [hn]
        ring
      rw [e]
      linarith
    have r1 : 1 ≤ √n := Real.one_le_sqrt.2 n1
    have M1 : Real.cosh a ≤ Real.cosh (max a b) := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos ha, abs_of_pos (ha.trans_le (le_max_left _ _))]
      exact le_max_left _ _)
    have M2 : Real.cosh b ≤ Real.cosh (max a b) := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos hb, abs_of_pos (hb.trans_le (le_max_right _ _))]
      exact le_max_right _ _)
    rw [ct]
    refine (div_le_self m0pos.le r1).trans ?_
    rw [hm0]
    have k1 := mul_le_mul_of_nonneg_left M1 σ0.le
    have k2 := mul_le_mul_of_nonneg_left M2 τ0.le
    linarith
  · have e1 : hypCos a t α = ((1 - τ) * 1 + τ * g) / √(1 * n) := by
      unfold hypCos
      rw [one_mul, ct, ht, eq_div_iff rn.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ rn.ne']
      have r : Real.sinh a * (m1 / √n) * Real.cos α * √n = Real.sinh a * m1 * Real.cos α := by
        rw [mul_right_comm, mul_assoc (Real.sinh a), div_mul_cancel₀ _ rn.ne']
      rw [r, hm0, hm1, hg']
      linear_combination (1 - τ) * ca - (1 - τ) * Real.sinh a ^ 2 * ta +
        Real.sinh a * Real.sin α * bal
    have e2 : hypCos t b β = ((1 - τ) * g + τ * 1) / √(n * 1) := by
      unfold hypCos
      rw [mul_one n, ct, ht, eq_div_iff rn.ne', sub_mul]
      have r1 : m0 / √n * Real.cosh b * √n = m0 * Real.cosh b := by
        rw [mul_right_comm, div_mul_cancel₀ _ rn.ne']
      have r2 : m1 / √n * Real.sinh b * Real.cos β * √n = m1 * Real.sinh b * Real.cos β := by
        rw [mul_right_comm, mul_right_comm (m1 / √n), div_mul_cancel₀ _ rn.ne']
      rw [r1, r2, hm0, hm1, hg']
      linear_combination τ * cb - τ * Real.sinh b ^ 2 * tb - Real.sinh b * Real.sin β * bal
    have e3 : hypCos a b (α + β) = g / √(1 * 1) := by
      rw [mul_one, Real.sqrt_one, div_one, hg]
    unfold hypLaw
    rw [e1, e2, e3]
    exact sum

theorem isLaw_hypLaw (ρ₀ : ℝ) : IsLaw hypLaw ρ₀ where
  mono a b ha _ hb _ θ θ' h0 h1 h2 := by
    refine le_of_cosh_le (hypLaw_nonneg ha hb _) (hypLaw_nonneg ha hb _) ?_
    rw [cosh_hypLaw ha hb, cosh_hypLaw ha hb]
    exact hypCos_mono ha hb (Real.cos_le_cos_of_nonneg_of_le_pi h0 h2 h1)
  tri a b c ha _ hb _ hc _ α β a0 a1 b0 b1 := by
    rcases le_total (α + β) Real.pi with h | h
    · rw [min_eq_right h]
      exact hypLaw_add ha hb hc
    · rw [min_eq_left h]
      have k := hypLaw_add (α := α) (β := Real.pi - α) ha hb hc
      have e : α + (Real.pi - α) = Real.pi := by ring
      rw [e] at k
      refine k.trans (add_le_add le_rfl ?_)
      refine le_of_cosh_le (hypLaw_nonneg hb hc _) (hypLaw_nonneg hb hc _) ?_
      rw [cosh_hypLaw hb hc, cosh_hypLaw hb hc]
      exact hypCos_mono hb hc (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) b1 (by linarith))
  cut a b ha _ hb _ α β a0 b0 h := hypLaw_cut ha hb a0 b0 h
  cont a b ha _ hb _ := by
    have c : Continuous fun θ => hypCos a b θ :=
      continuous_const.sub (continuous_const.mul Real.continuous_cos)
    exact Real.continuousOn_arcosh.comp_continuous c fun θ => one_le_hypCos ha hb θ
  left b θ hb _ := by
    unfold hypLaw hypCos
    rw [Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, zero_mul, sub_zero,
      Real.arcosh_cosh hb]
  right a θ ha _ := by
    unfold hypLaw hypCos
    rw [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, zero_mul, sub_zero,
      Real.arcosh_cosh ha]
  pi a b ha _ hb _ := by
    unfold hypLaw hypCos
    rw [Real.cos_pi, mul_neg_one, sub_neg_eq_add, ← Real.cosh_add,
      Real.arcosh_cosh (add_nonneg ha hb)]
  diag a ha _ := by
    have e : hypCos a a 0 = 1 := by
      unfold hypCos
      rw [Real.cos_zero]
      linear_combination Real.cosh_sq a
    unfold hypLaw
    rw [e]
    exact (Real.arcosh_eq_zero_iff le_rfl).2 rfl

end SmoothCAT
