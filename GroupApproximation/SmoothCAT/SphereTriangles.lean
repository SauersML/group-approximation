import Mathlib

/-!
# Triangles on the sphere, in polar coordinates

A point of the unit sphere of `ℝ³` is written as `(T, ρ, θ)`: the height `T`, the distance `ρ ≥ 0` from
the axis, with `T² + ρ² = 1`, and the angle `θ` around the axis. The distance of two points is
`arccos (T T' + ρ ρ' cos θ)`, where `θ` is the difference of the angles.

* `susp_tri`: the triangle inequality, also if the third angle is smaller than the sum of the other two.
* `susp_split`: each meridian between two points contains a point where the triangle inequality is an
  equality.
* `susp_pole`: for opposite meridians one of the two poles is such a point.
* `two_sub_le_arccos_sq`, `arccos_sq_mul_le`: chords and arcs.
-/

open Real InnerProductGeometry

namespace SmoothCAT

/-! ### Vectors in three coordinates -/

theorem inner_three (a b c a' b' c' : ℝ) :
    inner ℝ (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[a', b', c'] = a * a' + b * b' + c * c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_three {a b c R : ℝ} (hR : 0 ≤ R) (h : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = R := by
  have k := real_inner_self_eq_norm_sq (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))
  rw [inner_three] at k
  have k2 : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = R ^ 2 := by
    rw [← k, ← h]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 k2

theorem angle_three {a b c a' b' c' R : ℝ} (hR : 0 ≤ R) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h' : a' ^ 2 + b' ^ 2 + c' ^ 2 = R ^ 2) :
    angle (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[a', b', c'] =
      arccos ((a * a' + b * b' + c * c') / R) := by
  have n₁ : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    norm_three zero_le_one (h.trans (one_pow 2).symm)
  have n₂ : ‖(!₂[a', b', c'] : EuclideanSpace ℝ (Fin 3))‖ = R := norm_three hR h'
  unfold InnerProductGeometry.angle
  rw [inner_three, n₁, n₂, one_mul]

theorem angle_three_unit {a b c a' b' c' : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h' : a' ^ 2 + b' ^ 2 + c' ^ 2 = 1) :
    angle (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[a', b', c'] =
      arccos (a * a' + b * b' + c * c') := by
  have k := angle_three zero_le_one h (h'.trans (one_pow 2).symm)
  rwa [div_one] at k

theorem combination_three (r s a b c a' b' c' : ℝ) :
    r • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) + s • !₂[a', b', c'] =
      !₂[r * a + s * a', r * b + s * b', r * c + s * c'] := by
  ext i
  fin_cases i <;> simp

/-! ### Triangles -/

theorem polar_unit {T ρ θ : ℝ} (h : T ^ 2 + ρ ^ 2 = 1) :
    T ^ 2 + (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = 1 := by
  linear_combination h + ρ ^ 2 * sin_sq_add_cos_sq θ

/-- The triangle inequality on the sphere in polar coordinates. -/
theorem susp_tri {T₁ ρ₁ T₂ ρ₂ T₃ ρ₃ α β γ : ℝ} (r₁ : 0 ≤ ρ₁) (r₂ : 0 ≤ ρ₂) (r₃ : 0 ≤ ρ₃)
    (h₁ : T₁ ^ 2 + ρ₁ ^ 2 = 1) (h₂ : T₂ ^ 2 + ρ₂ ^ 2 = 1) (h₃ : T₃ ^ 2 + ρ₃ ^ 2 = 1)
    (hα : α ≤ π) (hβ : 0 ≤ β) (hβ' : β ≤ π) (hγ : 0 ≤ γ) (hγ' : γ ≤ π) (h : γ ≤ α + β) :
    arccos (T₁ * T₃ + ρ₁ * ρ₃ * cos γ) ≤
      arccos (T₁ * T₂ + ρ₁ * ρ₂ * cos α) + arccos (T₂ * T₃ + ρ₂ * ρ₃ * cos β) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min β (π - α) := ⟨_, rfl⟩
  have d0 : 0 ≤ δ := by
    rw [hδ]
    exact le_min hβ (sub_nonneg.2 hα)
  have d1 : δ ≤ β := by
    rw [hδ]
    exact min_le_left _ _
  have d2 : α + δ ≤ π := by
    have : δ ≤ π - α := by
      rw [hδ]
      exact min_le_right _ _
    linarith
  have d3 : γ ≤ α + δ := by
    rcases le_total β (π - α) with k | k
    · rw [hδ, min_eq_left k]
      exact h
    · rw [hδ, min_eq_right k]
      linarith
  have u₁ : T₁ ^ 2 + (ρ₁ * cos α) ^ 2 + (ρ₁ * sin α) ^ 2 = 1 := polar_unit h₁
  have u₂ : T₂ ^ 2 + ρ₂ ^ 2 + (0 : ℝ) ^ 2 = 1 := by linarith
  have u₃ : T₃ ^ 2 + (ρ₃ * cos δ) ^ 2 + (-(ρ₃ * sin δ)) ^ 2 = 1 := by
    rw [neg_sq]
    exact polar_unit h₃
  have t := angle_le_angle_add_angle
    (!₂[T₁, ρ₁ * cos α, ρ₁ * sin α] : EuclideanSpace ℝ (Fin 3)) !₂[T₂, ρ₂, 0]
    !₂[T₃, ρ₃ * cos δ, -(ρ₃ * sin δ)]
  rw [angle_three_unit u₁ u₃, angle_three_unit u₁ u₂, angle_three_unit u₂ u₃] at t
  have e₁₃ : T₁ * T₃ + ρ₁ * cos α * (ρ₃ * cos δ) + ρ₁ * sin α * -(ρ₃ * sin δ) =
      T₁ * T₃ + ρ₁ * ρ₃ * cos (α + δ) := by
    rw [cos_add]
    ring
  have e₁₂ : T₁ * T₂ + ρ₁ * cos α * ρ₂ + ρ₁ * sin α * 0 = T₁ * T₂ + ρ₁ * ρ₂ * cos α := by ring
  have e₂₃ : T₂ * T₃ + ρ₂ * (ρ₃ * cos δ) + 0 * -(ρ₃ * sin δ) = T₂ * T₃ + ρ₂ * ρ₃ * cos δ := by ring
  rw [e₁₃, e₁₂, e₂₃] at t
  have m₁ : cos (α + δ) ≤ cos γ := cos_le_cos_of_nonneg_of_le_pi hγ d2 d3
  have m₂ : cos β ≤ cos δ := cos_le_cos_of_nonneg_of_le_pi d0 hβ' d1
  have n₁ : arccos (T₁ * T₃ + ρ₁ * ρ₃ * cos γ) ≤ arccos (T₁ * T₃ + ρ₁ * ρ₃ * cos (α + δ)) :=
    arccos_le_arccos (by linarith [mul_le_mul_of_nonneg_left m₁ (mul_nonneg r₁ r₃)])
  have n₂ : arccos (T₂ * T₃ + ρ₂ * ρ₃ * cos δ) ≤ arccos (T₂ * T₃ + ρ₂ * ρ₃ * cos β) :=
    arccos_le_arccos (by linarith [mul_le_mul_of_nonneg_left m₂ (mul_nonneg r₂ r₃)])
  linarith

/-- On the meridian at the angle `α` there is a point between two points at the angles `0` and `α + β`. -/
theorem susp_split {T ρ T' ρ' α β : ℝ} (r : 0 ≤ ρ) (r' : 0 ≤ ρ') (h : T ^ 2 + ρ ^ 2 = 1)
    (h' : T' ^ 2 + ρ' ^ 2 = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < π) :
    ∃ T₀ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ T₀ ^ 2 + ρ₀ ^ 2 = 1 ∧
      arccos (T * T₀ + ρ * ρ₀ * cos α) + arccos (T₀ * T' + ρ₀ * ρ' * cos β) =
        arccos (T * T' + ρ * ρ' * cos (α + β)) := by
  rcases eq_or_lt_of_le r with r0 | r0
  · refine ⟨T, ρ, r, h, ?_⟩
    have e : T * T = 1 := by
      rw [← r0] at h
      linarith
    rw [← r0]
    simp only [zero_mul, add_zero]
    rw [e, arccos_one, zero_add]
  rcases eq_or_lt_of_le r' with r0' | r0'
  · refine ⟨T', ρ', r', h', ?_⟩
    have e : T' * T' = 1 := by
      rw [← r0'] at h'
      linarith
    rw [← r0']
    simp only [zero_mul, mul_zero, add_zero]
    rw [e, arccos_one, add_zero]
  rcases eq_or_lt_of_le hα with a0 | a0
  · refine ⟨T, ρ, r, h, ?_⟩
    have e : T * T + ρ * ρ * cos 0 = 1 := by
      rw [cos_zero]
      linarith
    rw [← a0, e, arccos_one, zero_add, zero_add]
  have b1 : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  have b2 : 0 < sin α := sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have b3 : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ (by linarith)
  have eβ : sin β = sin (α + β) * cos α - cos (α + β) * sin α := by
    rw [← sin_sub, add_sub_cancel_left]
  rcases eq_or_lt_of_le hβ with b0 | b0
  · refine ⟨T', ρ', r', h', ?_⟩
    have e : T' * T' + ρ' * ρ' * cos 0 = 1 := by
      rw [cos_zero]
      linarith
    rw [← b0, e, arccos_one, add_zero, add_zero]
  have b4 : 0 < sin β := sin_pos_of_pos_of_lt_pi b0 (by linarith)
  -- the coefficients of the two points
  obtain ⟨a, ha⟩ : ∃ a, a = ρ' * sin β := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ρ * sin α := ⟨_, rfl⟩
  have pa : 0 < a := by
    rw [ha]
    exact mul_pos r0' b4
  have pb : 0 < b := by
    rw [hb]
    exact mul_pos r0 b2
  obtain ⟨W, hW⟩ : ∃ W, W = a * T + b * T' := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ρ * ρ' * sin (α + β) := ⟨_, rfl⟩
  have pP : 0 < P := by
    rw [hP]
    exact mul_pos (mul_pos r0 r0') b1
  obtain ⟨R, hR⟩ : ∃ R, R = √(W ^ 2 + P ^ 2) := ⟨_, rfl⟩
  have pos : 0 < W ^ 2 + P ^ 2 := by positivity
  have pR : 0 < R := by
    rw [hR]
    exact sqrt_pos.2 pos
  have R2 : R ^ 2 = W ^ 2 + P ^ 2 := by
    rw [hR]
    exact sq_sqrt pos.le
  have u : T ^ 2 + ρ ^ 2 + (0 : ℝ) ^ 2 = 1 := by linarith
  have u' : T' ^ 2 + (ρ' * cos (α + β)) ^ 2 + (ρ' * sin (α + β)) ^ 2 = 1 := polar_unit h'
  have w : W ^ 2 + (P * cos α) ^ 2 + (P * sin α) ^ 2 = R ^ 2 := by
    linear_combination P ^ 2 * sin_sq_add_cos_sq α - R2
  have comb : a • (!₂[T, ρ, 0] : EuclideanSpace ℝ (Fin 3)) +
      b • !₂[T', ρ' * cos (α + β), ρ' * sin (α + β)] = !₂[W, P * cos α, P * sin α] := by
    rw [combination_three]
    have e₁ : a * T + b * T' = W := hW.symm
    have e₂ : a * ρ + b * (ρ' * cos (α + β)) = P * cos α := by
      rw [ha, hb, hP]
      linear_combination ρ * ρ' * eβ
    have e₃ : a * 0 + b * (ρ' * sin (α + β)) = P * sin α := by
      rw [hb, hP]
      ring
    rw [e₁, e₂, e₃]
  have ne : b • (!₂[T', ρ' * cos (α + β), ρ' * sin (α + β)] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    refine smul_ne_zero pb.ne' fun k => ?_
    have k2 : ‖(!₂[T', ρ' * cos (α + β), ρ' * sin (α + β)] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      norm_three zero_le_one (u'.trans (one_pow 2).symm)
    rw [k, norm_zero] at k2
    exact zero_ne_one k2
  have t := angle_eq_angle_add_add_angle_add
    (a • (!₂[T, ρ, 0] : EuclideanSpace ℝ (Fin 3))) ne
  rw [comb, angle_smul_left_of_pos _ _ pa, angle_smul_right_of_pos _ _ pb,
    angle_smul_left_of_pos _ _ pa, angle_smul_left_of_pos _ _ pb, angle_three_unit u u',
    angle_three pR.le u w, angle_three pR.le u' w] at t
  refine ⟨W / R, P / R, div_nonneg pP.le pR.le, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, ← R2, div_self (pow_ne_zero 2 pR.ne')]
  · have e₁ : T * (W / R) + ρ * (P / R) * cos α = (T * W + ρ * (P * cos α) + 0 * (P * sin α)) / R := by
      ring
    have e₂ : W / R * T' + P / R * ρ' * cos β =
        (T' * W + ρ' * cos (α + β) * (P * cos α) + ρ' * sin (α + β) * (P * sin α)) / R := by
      have : cos β = cos (α + β) * cos α + sin (α + β) * sin α := by
        rw [← cos_sub, add_sub_cancel_left]
      rw [this]
      ring
    have e₃ : T * T' + ρ * ρ' * cos (α + β) =
        T * T' + ρ * (ρ' * cos (α + β)) + 0 * (ρ' * sin (α + β)) := by ring
    rw [e₁, e₂, e₃]
    exact t.symm

/-- If the meridians of two points are opposite to each other, then one of the poles lies between them. -/
theorem susp_pole {T ρ T' ρ' : ℝ} (r : 0 ≤ ρ) (r' : 0 ≤ ρ') (h : T ^ 2 + ρ ^ 2 = 1)
    (h' : T' ^ 2 + ρ' ^ 2 = 1) :
    ∃ T₀ : ℝ, T₀ ^ 2 = 1 ∧ arccos (T * T₀) + arccos (T₀ * T') = arccos (T * T' - ρ * ρ') := by
  have b : -1 ≤ T ∧ T ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ρ]) zero_le_one
  have b' : -1 ≤ T' ∧ T' ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ρ']) zero_le_one
  have s : sin (arccos T) = ρ := by
    have e : 1 - T ^ 2 = ρ ^ 2 := by linarith
    rw [sin_arccos, e, sqrt_sq r]
  have s' : sin (arccos T') = ρ' := by
    have e : 1 - T' ^ 2 = ρ' ^ 2 := by linarith
    rw [sin_arccos, e, sqrt_sq r']
  have c : cos (arccos T + arccos T') = T * T' - ρ * ρ' := by
    rw [cos_add, s, s', cos_arccos b.1 b.2, cos_arccos b'.1 b'.2]
  rcases le_total (arccos T + arccos T') π with k | k
  · refine ⟨1, one_pow 2, ?_⟩
    rw [mul_one, one_mul, ← c, arccos_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) k]
  · refine ⟨-1, by norm_num, ?_⟩
    have c' : cos (2 * π - (arccos T + arccos T')) = T * T' - ρ * ρ' := by
      rw [cos_two_pi_sub, c]
    rw [mul_neg_one, neg_one_mul, arccos_neg, arccos_neg, ← c',
      arccos_cos (by linarith [arccos_le_pi T, arccos_le_pi T']) (by linarith)]
    ring

/-! ### Chords and arcs -/

/-- A chord is not longer than its arc. -/
theorem two_sub_le_arccos_sq {k : ℝ} (h : -1 ≤ k) (h' : k ≤ 1) : 2 - 2 * k ≤ arccos k ^ 2 := by
  have e := one_sub_sq_div_two_le_cos (x := arccos k)
  rw [cos_arccos h h'] at e
  linarith

/-- A short arc is not much longer than its chord. -/
theorem arccos_sq_mul_le {k : ℝ} (h : -1 ≤ k) (h' : k ≤ 1) :
    arccos k ^ 2 * ((1 + k) / 2) ≤ 2 - 2 * k := by
  obtain ⟨t, ht⟩ : ∃ t, t = arccos k / 2 := ⟨_, rfl⟩
  have e : arccos k = 2 * t := by
    rw [ht]
    ring
  have t0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (arccos_nonneg k) zero_le_two
  have t1 : t ≤ π / 2 := by
    rw [ht]
    linarith [arccos_le_pi k]
  have ck : k = 2 * cos t ^ 2 - 1 := by
    rw [← cos_two_mul, ← e, cos_arccos h h']
  have ct : 0 ≤ cos t := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) t1
  have st : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [pi_pos])
  have m : t * cos t ≤ sin t := by
    rcases eq_or_lt_of_le t0 with q | q
    · rw [← q, zero_mul, sin_zero]
    rcases eq_or_lt_of_le t1 with q' | q'
    · rw [q', cos_pi_div_two, mul_zero, sin_pi_div_two]
      exact zero_le_one
    · have k1 := lt_tan q q'
      have k2 : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, q'⟩
      rw [tan_eq_sin_div_cos, lt_div_iff₀ k2] at k1
      exact k1.le
  have m2 : (t * cos t) ^ 2 ≤ sin t ^ 2 := pow_le_pow_left₀ (mul_nonneg t0 ct) m 2
  have p := sin_sq_add_cos_sq t
  rw [e, ck]
  nlinarith

end SmoothCAT
