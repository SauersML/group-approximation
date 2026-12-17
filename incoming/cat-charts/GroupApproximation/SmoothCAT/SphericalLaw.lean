import GroupApproximation.SmoothCAT.ConeChart

/-!
# The law of cosines of the unit sphere

`sphLaw r₁ r₂ θ` is the third side of a spherical triangle with the sides `r₁`, `r₂` and the angle
`θ` between them. For sides shorter than `π / 2` it has the properties `IsLaw` of `ConeChart.lean`
(`isLaw_sphLaw`).

The points of the sphere are written as the vectors `sphVec r φ`, with the distance `r` from the
pole and the longitude `φ`. The angle of two such vectors is `sphLaw`, so the triangle inequality is
the one for angles, and a vector in the span of two others divides their angle.
-/

open Real Set

namespace SmoothCAT

/-- The distance of two points of the unit sphere that have the distances `r₁` and `r₂` from the
pole and are seen from there under the angle `θ`. -/
noncomputable def sphLaw (r₁ r₂ θ : ℝ) : ℝ := arccos (cos r₁ * cos r₂ + sin r₁ * sin r₂ * cos θ)

/-- The point of the unit sphere with the distance `r` from the pole and the longitude `φ`. -/
noncomputable def sphVec (r φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos r, sin r * cos φ, sin r * sin φ]

theorem inner_sphVec (r φ r' φ' : ℝ) : inner ℝ (sphVec r φ) (sphVec r' φ') =
    cos r * cos r' + sin r * sin r' * cos (φ' - φ) := by
  rw [cos_sub, PiLp.inner_apply, Fin.sum_univ_three]
  show inner ℝ (cos r) (cos r') + inner ℝ (sin r * cos φ) (sin r' * cos φ') +
    inner ℝ (sin r * sin φ) (sin r' * sin φ') = _
  have e : ∀ a b : ℝ, inner ℝ a b = b * a := fun a b => by simp [mul_comm]
  rw [e, e, e]
  ring

theorem norm_sphVec (r φ : ℝ) : ‖sphVec r φ‖ = 1 := by
  have k := real_inner_self_eq_norm_sq (sphVec r φ)
  rw [inner_sphVec, sub_self, cos_zero, mul_one] at k
  have k' : ‖sphVec r φ‖ ^ 2 = 1 := by
    rw [← k]
    linarith [sin_sq_add_cos_sq r]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 k'

theorem angle_sphVec (r φ r' φ' : ℝ) :
    InnerProductGeometry.angle (sphVec r φ) (sphVec r' φ') = sphLaw r r' (φ' - φ) := by
  unfold InnerProductGeometry.angle sphLaw
  rw [inner_sphVec, norm_sphVec, norm_sphVec, mul_one, div_one]

theorem cos_sphLaw (r r' θ : ℝ) :
    cos (sphLaw r r' θ) = cos r * cos r' + sin r * sin r' * cos θ := by
  have k := abs_real_inner_le_norm (sphVec r 0) (sphVec r' θ)
  rw [inner_sphVec, norm_sphVec, norm_sphVec, mul_one, sub_zero, abs_le] at k
  exact cos_arccos k.1 k.2

theorem sphLaw_mono {r₁ r₂ γ α : ℝ} (h : 0 ≤ sin r₁ * sin r₂) (h0 : 0 ≤ γ) (h1 : γ ≤ α)
    (h2 : α ≤ π) : sphLaw r₁ r₂ γ ≤ sphLaw r₁ r₂ α := by
  refine arccos_le_arccos ?_
  have k := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi h0 h2 h1) h
  linarith

/-- The segment between two points of the sphere crosses every meridian between them. -/
theorem sphLaw_cut {r₁ r₃ α β : ℝ} (h₁ : r₁ ∈ Ioo 0 (π / 2)) (h₃ : r₃ ∈ Ioo 0 (π / 2))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β < π) : ∃ t, 0 < t ∧ t ≤ max r₁ r₃ ∧
      sphLaw r₁ t α + sphLaw t r₃ β = sphLaw r₁ r₃ (α + β) := by
  have sn : ∀ r ∈ Ioo 0 (π / 2), 0 < sin r := fun r hr =>
    sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, pi_pos])
  have cn : ∀ r ∈ Ioo 0 (π / 2), 0 < cos r := fun r hr =>
    cos_pos_of_mem_Ioo ⟨by linarith [hr.1, pi_pos], hr.2⟩
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
  · have a0 : α = 0 := by linarith
    have b0 : β = 0 := by linarith
    refine ⟨r₁, h₁.1, le_max_left _ _, ?_⟩
    have e : sphLaw r₁ r₁ 0 = 0 := by
      unfold sphLaw
      rw [cos_zero, mul_one, ← arccos_one]
      exact congrArg arccos (by linarith [sin_sq_add_cos_sq r₁])
    rw [a0, b0, e, zero_add, zero_add]
  obtain ⟨x, hx⟩ : ∃ x, x = sin r₃ * sin β := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = sin r₁ * sin α := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg (sn r₃ h₃).le (sin_nonneg_of_nonneg_of_le_pi hβ (by linarith))
  have y0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (sn r₁ h₁).le (sin_nonneg_of_nonneg_of_le_pi hα (by linarith))
  have xy : 0 < x + y := by
    rcases hα.eq_or_lt with ha | ha
    · have : 0 < x := by
        rw [hx]
        exact mul_pos (sn r₃ h₃) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      linarith
    · have : 0 < y := by
        rw [hy]
        exact mul_pos (sn r₁ h₁) (sin_pos_of_pos_of_lt_pi ha (by linarith))
      linarith
  -- the point on the segment, not yet of length 1
  obtain ⟨W, hW⟩ : ∃ W, W = x • sphVec r₁ 0 + y • sphVec r₃ (α + β) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x * cos r₁ + y * cos r₃ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = sin r₁ * sin r₃ * sin (α + β) := ⟨_, rfl⟩
  have v0 : 0 < v := by
    rw [hv]
    exact mul_pos (mul_pos (sn r₁ h₁) (sn r₃ h₃)) (sin_pos_of_pos_of_lt_pi h0 h)
  obtain ⟨m, hm⟩ : ∃ m, m = min (cos r₁) (cos r₃) := ⟨_, rfl⟩
  have m0 : 0 < m := by
    rw [hm]
    exact lt_min (cn r₁ h₁) (cn r₃ h₃)
  have um : m * (x + y) ≤ u := by
    have k1 : m ≤ cos r₁ := by
      rw [hm]
      exact min_le_left _ _
    have k2 : m ≤ cos r₃ := by
      rw [hm]
      exact min_le_right _ _
    rw [hu]
    linarith [mul_le_mul_of_nonneg_left k1 x0, mul_le_mul_of_nonneg_left k2 y0]
  have u0 : 0 < u := (mul_pos m0 xy).trans_le um
  have n0' : 0 < u ^ 2 + v ^ 2 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = √(u ^ 2 + v ^ 2) := ⟨_, rfl⟩
  have n0 : 0 < n := by
    rw [hn]
    exact sqrt_pos.2 n0'
  have n2 : n ^ 2 = u ^ 2 + v ^ 2 := by
    rw [hn]
    exact sq_sqrt n0'.le
  have un : u < n := lt_of_pow_lt_pow_left₀ 2 n0.le (by linarith [pow_pos v0 2])
  obtain ⟨t, ht⟩ : ∃ t, t = arccos (u / n) := ⟨_, rfl⟩
  have ct : cos t = u / n := by
    rw [ht]
    exact cos_arccos (by linarith [div_pos u0 n0]) ((div_le_one n0).2 un.le)
  have st : sin t = v / n := by
    rw [ht, sin_arccos]
    have e : 1 - (u / n) ^ 2 = (v / n) ^ 2 := by
      field_simp
      linarith
    rw [e, sqrt_sq (div_nonneg v0.le n0.le)]
  have ct' : n * cos t = u := by
    rw [ct]
    field_simp
  have st' : n * sin t = v := by
    rw [st]
    field_simp
  have eW : W = n • sphVec t α := by
    rw [hW]
    ext i
    have s1 : sin β = sin (α + β) * cos α - cos (α + β) * sin α := by
      have k := sin_sub (α + β) α
      rwa [add_sub_cancel_left] at k
    fin_cases i
    · show x * cos r₁ + y * cos r₃ = n * cos t
      rw [ct', hu]
    · show x * (sin r₁ * cos 0) + y * (sin r₃ * cos (α + β)) = n * (sin t * cos α)
      rw [cos_zero]
      linear_combination (-cos α) * st' - cos α * hv + sin r₁ * hx + sin r₃ * cos (α + β) * hy +
        sin r₁ * sin r₃ * s1
    · show x * (sin r₁ * sin 0) + y * (sin r₃ * sin (α + β)) = n * (sin t * sin α)
      rw [sin_zero]
      linear_combination (-sin α) * st' - sin α * hv + sin r₃ * sin (α + β) * hy
  have nW : ‖W‖ = n := by
    rw [eW, norm_smul, norm_sphVec, mul_one, Real.norm_eq_abs, abs_of_pos n0]
  have nxy : n ≤ x + y := by
    rw [← nW, hW]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, norm_sphVec, norm_sphVec, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg x0, abs_of_nonneg y0, mul_one, mul_one]
  have mt : m ≤ cos t := by
    rw [ct, le_div_iff₀ n0]
    exact (mul_le_mul_of_nonneg_left nxy m0.le).trans um
  have t1 : t ≤ π := by
    rw [ht]
    exact arccos_le_pi _
  have t0 : 0 < t := by
    rw [ht]
    exact arccos_pos.2 ((div_lt_one n0).2 un)
  have tR : t ≤ max r₁ r₃ := by
    by_contra hge
    rw [not_le] at hge
    have k1 := cos_lt_cos_of_nonneg_of_le_pi h₁.1.le t1 ((le_max_left _ _).trans_lt hge)
    have k3 := cos_lt_cos_of_nonneg_of_le_pi h₃.1.le t1 ((le_max_right _ _).trans_lt hge)
    have k := lt_min k1 k3
    rw [← hm] at k
    linarith
  refine ⟨t, t0, tR, ?_⟩
  have W0 : W ≠ 0 := by
    intro e
    rw [e, norm_zero] at nW
    exact n0.ne nW
  have key := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
    (x := sphVec r₁ 0) (y := W) (z := sphVec r₃ (α + β)) W0
    (Submodule.mem_span_pair.2 ⟨⟨x, x0⟩, ⟨y, y0⟩, hW.symm⟩)
  rw [eW, InnerProductGeometry.angle_smul_right_of_pos _ _ n0,
    InnerProductGeometry.angle_smul_left_of_pos _ _ n0, angle_sphVec, angle_sphVec, angle_sphVec,
    sub_zero, sub_zero, add_sub_cancel_left] at key
  exact key.symm

/-- The law of cosines of the unit sphere has the properties `IsLaw`. -/
theorem isLaw_sphLaw {R : ℝ} (hR : R ≤ π / 2) : IsLaw sphLaw R := by
  have sn : ∀ r, 0 ≤ r → r < R → 0 ≤ sin r := fun r h0 h1 =>
    sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  -- the triangle inequality, when the two angles add up to at most `π`
  have add : ∀ a b c α β, sphLaw a c (α + β) ≤ sphLaw a b α + sphLaw b c β := by
    intro a b c α β
    have k := InnerProductGeometry.angle_le_angle_add_angle (sphVec a 0) (sphVec b α)
      (sphVec c (α + β))
    rwa [angle_sphVec, angle_sphVec, angle_sphVec, sub_zero, sub_zero, add_sub_cancel_left] at k
  exact
    { mono := fun a b a0 a1 b0 b1 θ θ' h0 h1 h2 =>
        sphLaw_mono (mul_nonneg (sn a a0 a1) (sn b b0 b1)) h0 h1 h2
      tri := fun a b c _ _ b0 b1 c0 c1 α β _ α1 _ β1 => by
        rcases le_total (α + β) π with h | h
        · rw [min_eq_right h]
          exact add a b c α β
        · rw [min_eq_left h]
          have k := add a b c α (π - α)
          rw [add_sub_cancel] at k
          exact k.trans (add_le_add le_rfl (sphLaw_mono (mul_nonneg (sn b b0 b1) (sn c c0 c1))
            (sub_nonneg.2 α1) (by linarith) β1))
      cut := fun a b a0 a1 b0 b1 α β α0 β0 h =>
        sphLaw_cut ⟨a0, a1.trans_le hR⟩ ⟨b0, b1.trans_le hR⟩ α0 β0 h
      cont := fun a b _ _ _ _ => by
        have c : Continuous fun θ : ℝ => cos a * cos b + sin a * sin b * cos θ :=
          continuous_const.add (continuous_const.mul continuous_cos)
        exact continuous_arccos.comp c
      left := fun b θ b0 b1 => by
        unfold sphLaw
        rw [cos_zero, sin_zero, one_mul, zero_mul, zero_mul, add_zero,
          arccos_cos b0 (by linarith [pi_pos])]
      right := fun a θ a0 a1 => by
        unfold sphLaw
        rw [cos_zero, sin_zero, mul_one, mul_zero, zero_mul, add_zero,
          arccos_cos a0 (by linarith [pi_pos])]
      pi := fun a b a0 a1 b0 b1 => by
        have e : cos a * cos b + sin a * sin b * cos π = cos (a + b) := by
          rw [cos_pi, cos_add]
          ring
        unfold sphLaw
        rw [e, arccos_cos (add_nonneg a0 b0) (by linarith)]
      diag := fun a _ _ => by
        unfold sphLaw
        rw [cos_zero, mul_one, ← arccos_one]
        exact congrArg arccos (by linarith [sin_sq_add_cos_sq a]) }

end SmoothCAT
