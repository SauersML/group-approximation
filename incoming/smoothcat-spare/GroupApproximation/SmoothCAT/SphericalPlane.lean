import GroupApproximation.SmoothCAT.ConeChart

/-!
# The spherical law of cosines

`sphDist r r' θ` is the distance on the unit sphere of two points with the distances `r` and `r'`
from the pole, if the angle at the pole is `θ`.

* `sphDist_le_add`: the triangle inequality for three points in the directions `0`, `α`, `α + β`.
* `exists_sphDist_add`: the segment between two points in the directions `0` and `α + β < π` meets
  the direction `α`, not farther from the pole than one of the two points.
* `isLaw_sphDist`: `sphDist` is a law of cosines in the sense of `ConeChart.lean`.
-/

open Real

namespace SmoothCAT

/-- The distance on the unit sphere, in polar coordinates. -/
noncomputable def sphDist (r r' θ : ℝ) : ℝ := arccos (cos r * cos r' + sin r * sin r' * cos θ)

theorem sphDist_comm (r r' θ : ℝ) : sphDist r r' θ = sphDist r' r θ := by
  unfold sphDist
  congr 1
  ring

theorem polar_mem_Icc (r r' θ : ℝ) : -1 ≤ cos r * cos r' + sin r * sin r' * cos θ ∧
    cos r * cos r' + sin r * sin r' * cos θ ≤ 1 := by
  have h1 := sin_sq_add_cos_sq r
  have h2 := sin_sq_add_cos_sq r'
  have h3 : sin r' ^ 2 * cos θ ^ 2 ≤ sin r' ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (cos_sq_le_one θ)
  constructor
  · nlinarith [sq_nonneg (cos r + cos r'), sq_nonneg (sin r + sin r' * cos θ)]
  · nlinarith [sq_nonneg (cos r - cos r'), sq_nonneg (sin r - sin r' * cos θ)]

theorem cos_sphDist (r r' θ : ℝ) :
    cos (sphDist r r' θ) = cos r * cos r' + sin r * sin r' * cos θ :=
  cos_arccos (polar_mem_Icc r r' θ).1 (polar_mem_Icc r r' θ).2

theorem sphDist_mono {r r' θ θ' : ℝ} (h : 0 ≤ sin r * sin r') (h0 : 0 ≤ θ) (h1 : θ ≤ θ')
    (h2 : θ' ≤ π) : sphDist r r' θ ≤ sphDist r r' θ' := by
  refine arccos_le_arccos ?_
  have k := mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi h0 h2 h1) h
  linarith

theorem sphDist_zero_left {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ π) (θ : ℝ) : sphDist 0 r θ = r := by
  unfold sphDist
  rw [cos_zero, sin_zero, one_mul, zero_mul, zero_mul, add_zero, arccos_cos h0 h1]

theorem sphDist_zero_right {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ π) (θ : ℝ) : sphDist r 0 θ = r := by
  rw [sphDist_comm, sphDist_zero_left h0 h1]

theorem sphDist_pi {r r' : ℝ} (h0 : 0 ≤ r + r') (h1 : r + r' ≤ π) : sphDist r r' π = r + r' := by
  unfold sphDist
  have e : cos r * cos r' + sin r * sin r' * cos π = cos (r + r') := by
    rw [cos_pi, cos_add]
    ring
  rw [e, arccos_cos h0 h1]

theorem sphDist_self (r : ℝ) : sphDist r r 0 = 0 := by
  unfold sphDist
  have e : cos r * cos r + sin r * sin r * cos 0 = 1 := by
    rw [cos_zero]
    linear_combination sin_sq_add_cos_sq r
  rw [e, arccos_one]

theorem continuous_sphDist (r r' : ℝ) : Continuous fun θ => sphDist r r' θ :=
  continuous_arccos.comp (continuous_const.add (continuous_const.mul continuous_cos))

/-- The triangle inequality on the sphere. -/
theorem sphDist_le_add (r₁ r₂ r₃ α β : ℝ) :
    sphDist r₁ r₃ (α + β) ≤ sphDist r₁ r₂ α + sphDist r₂ r₃ β := by
  obtain ⟨X, hX⟩ : ∃ X : EuclideanSpace ℝ (Fin 3),
      X = !₂[sin r₁ * cos α, -(sin r₁ * sin α), cos r₁] := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : EuclideanSpace ℝ (Fin 3), Y = !₂[sin r₂, 0, cos r₂] := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : EuclideanSpace ℝ (Fin 3),
      Z = !₂[sin r₃ * cos β, sin r₃ * sin β, cos r₃] := ⟨_, rfl⟩
  have s₁ := sin_sq_add_cos_sq r₁
  have s₂ := sin_sq_add_cos_sq r₂
  have s₃ := sin_sq_add_cos_sq r₃
  have sα := sin_sq_add_cos_sq α
  have sβ := sin_sq_add_cos_sq β
  have nX : ‖X‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one, hX]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination s₁ + sin r₁ ^ 2 * sα
  have nY : ‖Y‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one, hY]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
  have nZ : ‖Z‖ = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one, hZ]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination s₃ + sin r₃ ^ 2 * sβ
  have a₁ : InnerProductGeometry.angle X Z = sphDist r₁ r₃ (α + β) := by
    unfold InnerProductGeometry.angle sphDist
    rw [nX, nZ, hX, hZ, PiLp.inner_apply]
    simp only [Fin.sum_univ_three, cos_add]
    congr 1
    simp
    ring
  have a₂ : InnerProductGeometry.angle X Y = sphDist r₁ r₂ α := by
    unfold InnerProductGeometry.angle sphDist
    rw [nX, nY, hX, hY, PiLp.inner_apply]
    simp only [Fin.sum_univ_three]
    congr 1
    simp
    ring
  have a₃ : InnerProductGeometry.angle Y Z = sphDist r₂ r₃ β := by
    unfold InnerProductGeometry.angle sphDist
    rw [nY, nZ, hY, hZ, PiLp.inner_apply]
    simp only [Fin.sum_univ_three]
    congr 1
    simp
    ring
  rw [← a₁, ← a₂, ← a₃]
  exact InnerProductGeometry.angle_le_angle_add_angle X Y Z

/-- Three vectors of length `1` in a plane, the second a positive combination of the others: the
angles add up. Here `c` is the inner product of the outer ones. -/
theorem arccos_add_arccos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c0 : -1 ≤ c) (c1 : c ≤ 1)
    (h : a ^ 2 + b ^ 2 + 2 * a * b * c = 1) :
    arccos (a + b * c) + arccos (a * c + b) = arccos c := by
  have hs : sin (arccos c) ^ 2 = 1 - c ^ 2 := by
    rw [sin_arccos, sq_sqrt]
    nlinarith
  have S0 : 0 ≤ sin (arccos c) := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg c) (arccos_le_pi c)
  obtain ⟨S, hS⟩ : ∃ S, S = sin (arccos c) := ⟨_, rfl⟩
  rw [← hS] at hs S0
  have q1 : 1 - (a + b * c) ^ 2 = (b * S) ^ 2 := by
    rw [mul_pow, hs]
    linear_combination -h
  have q2 : 1 - (a * c + b) ^ 2 = (a * S) ^ 2 := by
    rw [mul_pow, hs]
    linear_combination -h
  have m1 := abs_le_of_sq_le_sq' (a := a + b * c) (b := 1)
    (by nlinarith [sq_nonneg (b * S)]) one_pos.le
  have m2 := abs_le_of_sq_le_sq' (a := a * c + b) (b := 1)
    (by nlinarith [sq_nonneg (a * S)]) one_pos.le
  have s1 : sin (arccos (a + b * c)) = b * S := by
    rw [sin_arccos, q1, sqrt_sq (mul_nonneg hb S0)]
  have s2 : sin (arccos (a * c + b)) = a * S := by
    rw [sin_arccos, q2, sqrt_sq (mul_nonneg ha S0)]
  have t1 := cos_arccos m1.1 m1.2
  have t2 := cos_arccos m2.1 m2.2
  have cs : cos (arccos (a + b * c) + arccos (a * c + b)) = c := by
    rw [cos_add, s1, s2, t1, t2]
    linear_combination c * h - a * b * hs
  have sn : sin (arccos (a + b * c) + arccos (a * c + b)) = S := by
    rw [sin_add, s1, s2, t1, t2]
    linear_combination S * h
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = arccos (a + b * c) + arccos (a * c + b) := ⟨_, rfl⟩
  have φ0 : 0 ≤ φ := by
    rw [hφ]
    exact add_nonneg (arccos_nonneg _) (arccos_nonneg _)
  have φ1 : φ ≤ 2 * π := by
    rw [hφ]
    linarith [arccos_le_pi (a + b * c), arccos_le_pi (a * c + b)]
  rw [← hφ] at cs sn ⊢
  rcases le_or_gt φ π with k | k
  · rw [← cs, arccos_cos φ0 k]
  · -- then the sine is not positive, so it is zero, and the sum is `2 π`
    have e : sin φ = -sin (φ - π) := by rw [sin_sub_pi, neg_neg]
    have s0 : 0 ≤ sin (φ - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have S1 : S = 0 := by linarith
    have z : φ - π = π := by
      by_contra hne
      have := sin_pos_of_pos_of_lt_pi (x := φ - π) (by linarith)
        (lt_of_le_of_ne (by linarith) hne)
      linarith
    have c2 : c = 1 := by
      rw [← cs, show φ = 2 * π by linarith, cos_two_pi]
    -- both numbers are `a + b = 1`
    have ab : a + b = 1 := by
      rw [c2] at h
      have : (a + b) ^ 2 = 1 ^ 2 := by linear_combination h
      exact (pow_left_inj₀ (add_nonneg ha hb) one_pos.le two_ne_zero).1 this
    rw [c2, mul_one, mul_one, ab, arccos_one] at hφ
    rw [hφ] at k
    linarith [pi_pos]

theorem sin_sq_add_angle (α β : ℝ) :
    sin α ^ 2 + sin β ^ 2 + 2 * sin α * sin β * cos (α + β) = sin (α + β) ^ 2 := by
  rw [cos_add, sin_add]
  linear_combination (-sin β ^ 2) * sin_sq_add_cos_sq α - sin α ^ 2 * sin_sq_add_cos_sq β

/-- **The segment in polar coordinates.** The segment between two points at distance at most `π / 2`
from the pole, whose directions have the angle `α + β < π`, meets the direction with the angle
`α`. -/
theorem exists_sphDist_add {r₁ r₃ α β : ℝ} (h₁ : 0 < r₁) (h₁' : r₁ ≤ π / 2) (h₃ : 0 < r₃)
    (h₃' : r₃ ≤ π / 2) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hπ : α + β < π) :
    ∃ t, 0 < t ∧ t ≤ max r₁ r₃ ∧ sphDist r₁ t α + sphDist t r₃ β = sphDist r₁ r₃ (α + β) := by
  have pp := pi_pos
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with k | k
  · have a0 : α = 0 := by linarith
    have b0 : β = 0 := by linarith
    refine ⟨r₁, h₁, le_max_left _ _, ?_⟩
    rw [a0, b0, sphDist_self, zero_add, zero_add]
  have S₁ : 0 < sin r₁ := sin_pos_of_pos_of_lt_pi h₁ (by linarith)
  have S₃ : 0 < sin r₃ := sin_pos_of_pos_of_lt_pi h₃ (by linarith)
  have S : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi k hπ
  have C₁ : 0 ≤ cos r₁ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h₁'
  have C₃ : 0 ≤ cos r₃ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h₃'
  have q₁ := sin_sq_add_cos_sq r₁
  have q₃ := sin_sq_add_cos_sq r₃
  have id := sin_sq_add_angle α β
  -- the point is `a X + b Z`, divided by its length `n`
  obtain ⟨a, ha⟩ : ∃ a, a = sin r₃ * sin β := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sin r₁ * sin α := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg S₃.le (sin_nonneg_of_nonneg_of_le_pi hβ (by linarith))
  have b0 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg S₁.le (sin_nonneg_of_nonneg_of_le_pi hα (by linarith))
  obtain ⟨c, hc⟩ : ∃ c, c = cos r₁ * cos r₃ + sin r₁ * sin r₃ * cos (α + β) := ⟨_, rfl⟩
  have mc := polar_mem_Icc r₁ r₃ (α + β)
  rw [← hc] at mc
  obtain ⟨A, hA⟩ : ∃ A, A = sin r₁ * sin r₃ * sin (α + β) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = a * cos r₁ + b * cos r₃ := ⟨_, rfl⟩
  have A0 : 0 < A := by
    rw [hA]
    exact mul_pos (mul_pos S₁ S₃) S
  have nn : a ^ 2 + b ^ 2 + 2 * a * b * c = A ^ 2 + H ^ 2 := by
    rw [hA, hH, hc, ha, hb]
    linear_combination (-(sin r₃ * sin β) ^ 2) * q₁ - (sin r₁ * sin α) ^ 2 * q₃ +
      (sin r₁ * sin r₃) ^ 2 * id
  obtain ⟨n, hn⟩ : ∃ n, n = √(A ^ 2 + H ^ 2) := ⟨_, rfl⟩
  have n0 : 0 < n := by
    rw [hn]
    exact sqrt_pos.2 (by positivity)
  have n2 : n ^ 2 = A ^ 2 + H ^ 2 := by
    rw [hn]
    exact sq_sqrt (by positivity)
  have H0 : 0 ≤ H := by
    rw [hH]
    exact add_nonneg (mul_nonneg a0 C₁) (mul_nonneg b0 C₃)
  have Hn := abs_le_of_sq_le_sq' (a := H) (b := n) (by nlinarith [sq_nonneg A]) n0.le
  have ct : cos (arccos (H / n)) = H / n :=
    cos_arccos (by rw [le_div_iff₀ n0]; linarith) (by rw [div_le_one n0]; exact Hn.2)
  have st : sin (arccos (H / n)) = A / n := by
    rw [sin_arccos]
    have : 1 - (H / n) ^ 2 = (A / n) ^ 2 := by
      field_simp
      linarith
    rw [this, sqrt_sq (div_pos A0 n0).le]
  have unit : (a / n) ^ 2 + (b / n) ^ 2 + 2 * (a / n) * (b / n) * c = 1 := by
    have : (a / n) ^ 2 + (b / n) ^ 2 + 2 * (a / n) * (b / n) * c =
        (a ^ 2 + b ^ 2 + 2 * a * b * c) / n ^ 2 := by ring
    rw [this, nn, ← n2, div_self (pow_ne_zero 2 n0.ne')]
  have key := arccos_add_arccos (div_nonneg a0 n0.le) (div_nonneg b0 n0.le) mc.1 mc.2 unit
  have sβ : sin β = sin (α + β) * cos α - cos (α + β) * sin α := by
    rw [← sin_sub, add_sub_cancel_left]
  have sα : sin α = sin (α + β) * cos β - cos (α + β) * sin β := by
    rw [← sin_sub, add_sub_cancel_right]
  have t0 : 0 < arccos (H / n) := lt_of_le_of_ne (arccos_nonneg _) fun e => by
    rw [← e, sin_zero] at st
    exact (div_pos A0 n0).ne st
  refine ⟨arccos (H / n), t0, ?_, ?_⟩
  · -- the height of the point is at least that of one of the ends
    have nab : n ≤ a + b := by
      refine (abs_le_of_sq_le_sq' ?_ (add_nonneg a0 b0)).2
      rw [n2, ← nn]
      nlinarith [mul_nonneg (mul_nonneg a0 b0) (sub_nonneg.2 mc.2)]
    have conv : ∀ v, 0 ≤ v → v ≤ π / 2 → cos v ≤ cos r₁ → cos v ≤ cos r₃ →
        arccos (H / n) ≤ v := by
      intro v v0 v1 l₁ l₃
      have cv : 0 ≤ cos v := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) v1
      have : cos v ≤ H / n := by
        rw [le_div_iff₀ n0, hH]
        nlinarith [mul_le_mul_of_nonneg_left l₁ a0, mul_le_mul_of_nonneg_left l₃ b0,
          mul_le_mul_of_nonneg_left nab cv]
      calc arccos (H / n) ≤ arccos (cos v) := arccos_le_arccos this
        _ = v := arccos_cos v0 (by linarith)
    rcases le_total r₁ r₃ with l | l
    · rw [max_eq_right l]
      exact conv r₃ h₃.le h₃' (cos_le_cos_of_nonneg_of_le_pi h₁.le (by linarith) l) le_rfl
    · rw [max_eq_left l]
      exact conv r₁ h₁.le h₁' le_rfl (cos_le_cos_of_nonneg_of_le_pi h₃.le (by linarith) l)
  · have e1 : cos r₁ * cos (arccos (H / n)) + sin r₁ * sin (arccos (H / n)) * cos α =
        a / n + b / n * c := by
      rw [ct, st]
      have : cos r₁ * H + sin r₁ * A * cos α = a + b * c := by
        rw [hH, hA, hc, ha, hb]
        linear_combination (sin r₃ * sin β) * q₁ - sin r₁ ^ 2 * sin r₃ * sβ
      field_simp
      linarith
    have e2 : cos (arccos (H / n)) * cos r₃ + sin (arccos (H / n)) * sin r₃ * cos β =
        a / n * c + b / n := by
      rw [ct, st]
      have : H * cos r₃ + A * sin r₃ * cos β = a * c + b := by
        rw [hH, hA, hc, ha, hb]
        linear_combination (sin r₁ * sin α) * q₃ - sin r₃ ^ 2 * sin r₁ * sα
      field_simp
      linarith
    unfold sphDist
    rw [e1, e2, key, hc]

theorem sin_nonneg_of_lt {t ρ₀ : ℝ} (h : ρ₀ ≤ π / 2) (h0 : 0 ≤ t) (h1 : t < ρ₀) : 0 ≤ sin t :=
  sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])

theorem isLaw_sphDist {ρ₀ : ℝ} (h : ρ₀ ≤ π / 2) : IsLaw sphDist ρ₀ where
  mono a b ha ha' hb hb' θ θ' h0 h1 h2 :=
    sphDist_mono (mul_nonneg (sin_nonneg_of_lt h ha ha') (sin_nonneg_of_lt h hb hb')) h0 h1 h2
  tri a b c ha ha' hb hb' hc hc' α β a0 a1 b0 b1 := by
    rcases le_total (α + β) π with k | k
    · rw [min_eq_right k]
      exact sphDist_le_add a b c α β
    · rw [min_eq_left k]
      have k1 := sphDist_le_add a b c α (π - α)
      rw [add_sub_cancel] at k1
      exact k1.trans (add_le_add le_rfl (sphDist_mono (mul_nonneg (sin_nonneg_of_lt h hb hb')
        (sin_nonneg_of_lt h hc hc')) (by linarith) (by linarith) b1))
  cut a b ha ha' hb hb' α β a0 b0 k :=
    exists_sphDist_add ha (by linarith) hb (by linarith) a0 b0 k
  cont a b _ _ _ _ := continuous_sphDist a b
  left b θ hb hb' := sphDist_zero_left hb (by linarith [pi_pos]) θ
  right a θ ha ha' := sphDist_zero_right ha (by linarith [pi_pos]) θ
  pi a b ha ha' hb hb' := sphDist_pi (add_nonneg ha hb) (by linarith)
  diag a _ _ := sphDist_self a

end SmoothCAT
