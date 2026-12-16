import GroupApproximation.SmoothCAT.Spherical

/-!
# The spherical cone over a CAT(1) space

* `IsSpherical.of_cone`, `IsSpherical.of_cone_ball`: balls in the spherical cone over a CAT(1) space
  are CAT(1), around the apex and around any point.
-/

open Real

namespace SmoothCAT

/-- The spherical cone over a CAT(1) space, general form. `C` is a part of the cone that contains
the segments between its points: by `hs` each vector `(t, ζ)` in the hull of two points `x`, `y` of
`C` belongs to `C`. -/
theorem IsSpherical.of_cone_hull {L C : Type*} [MetricSpace L] [MetricSpace C] (hL : IsSpherical L)
    (pi : ∀ u v : C, dist u v ≤ π) (r : C → ℝ) (dir : C → L) (r0 : ∀ u, 0 ≤ r u)
    (r1 : ∀ u, r u ≤ π)
    (hd : ∀ u v, cos (dist u v) = cos (r u) * cos (r v) +
      sin (r u) * sin (r v) * cos (dist (dir u) (dir v)))
    (hs : ∀ x y : C, ∀ t ∈ Set.Icc 0 π, ∀ ζ : L, (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 1 ≤ α + β ∧
      ∀ a ∈ Set.Icc 0 π, ∀ ξ,
        α * (cos (r x) * cos a + sin (r x) * sin a * cos (dist (dir x) ξ)) +
          β * (cos (r y) * cos a + sin (r y) * sin a * cos (dist (dir y) ξ)) ≤
            cos t * cos a + sin t * sin a * cos (dist ζ ξ)) →
      ∃ w, r w = t ∧ (sin t ≠ 0 → dir w = ζ)) :
    IsSpherical C := by
  refine IsSpherical.of_points pi fun x y lt s hs' => ?_
  obtain ⟨l, hl⟩ : ∃ l, l = dist x y := ⟨_, rfl⟩
  rw [← hl] at hs' lt ⊢
  obtain ⟨s0, s1⟩ := hs'
  rcases eq_or_lt_of_le (s0.trans s1) with l0 | l0
  · have s2 : s = 0 := by linarith
    refine ⟨x, by rw [dist_self, s2], by rw [← hl, s2, sub_zero], fun z => ?_⟩
    rw [← l0, s2, sub_zero, sin_zero]
    simp
  have S0 : 0 < sin l := sin_pos_of_pos_of_lt_pi l0 lt
  obtain ⟨S, hS⟩ : ∃ S, S = sin l := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = sin (l - s) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = sin s := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = cos (l - s) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = cos s := ⟨_, rfl⟩
  have q₁ : S₁ ^ 2 + c₁ ^ 2 = 1 := by rw [hc₁, hS₁, sin_sq_add_cos_sq]
  have q₂ : S₂ ^ 2 + c₂ ^ 2 = 1 := by rw [hc₂, hS₂, sin_sq_add_cos_sq]
  have eS : S = S₁ * c₂ + c₁ * S₂ := by
    have := sin_add (l - s) s
    rw [sub_add_cancel] at this
    rw [hS, hS₁, hS₂, hc₁, hc₂, this]
  have ec : cos l = c₁ * c₂ - S₁ * S₂ := by
    have := cos_add (l - s) s
    rw [sub_add_cancel] at this
    rw [hS₁, hS₂, hc₁, hc₂, this]
  have p₁ : 0 ≤ S₁ := by
    rw [hS₁]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p₂ : 0 ≤ S₂ := by
    rw [hS₂]
    exact sin_nonneg_of_nonneg_of_le_pi s0 (by linarith)
  have g₁ : c₁ ≤ 1 := by
    rw [hc₁]
    exact cos_le_one _
  have g₂ : c₂ ≤ 1 := by
    rw [hc₂]
    exact cos_le_one _
  rw [← hS] at S0 ⊢
  rw [← hS₁, ← hS₂]
  have hxy := hd x y
  rw [← hl] at hxy
  have sn : ∀ u, 0 ≤ sin (r u) := fun u =>
    sin_nonneg_of_nonneg_of_le_pi (r0 u) (r1 u)
  have a0 := sn x
  have b0 := sn y
  obtain ⟨A, hA⟩ : ∃ A, A = S₁ * sin (r x) / S := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = S₂ * sin (r y) / S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S₁ * cos (r x) + S₂ * cos (r y)) / S := ⟨_, rfl⟩
  have A' : A * S = S₁ * sin (r x) := by
    rw [hA]
    field_simp
  have B' : B * S = S₂ * sin (r y) := by
    rw [hB]
    field_simp
  have T' : T * S = S₁ * cos (r x) + S₂ * cos (r y) := by
    rw [hT]
    field_simp
  obtain ⟨ρ, ζ, ρ0, e1, -, e2, e3, e4⟩ := hL.exists_add (dir x) (dir y) (A := A) (B := B)
    (by rw [hA]; exact div_nonneg (mul_nonneg p₁ a0) S0.le)
    (by rw [hB]; exact div_nonneg (mul_nonneg p₂ b0) S0.le)
  obtain ⟨k, hk⟩ : ∃ k, k = cos (dist (dir x) (dir y)) := ⟨_, rfl⟩
  rw [← hk] at hxy e1 e2 e3
  -- the new point lies on the sphere
  have unit : 1 - T ^ 2 = ρ ^ 2 := by
    have : S ^ 2 * (T ^ 2 + ρ ^ 2 - 1) = 0 := by
      have x2 := sin_sq_add_cos_sq (r x)
      have y2 := sin_sq_add_cos_sq (r y)
      calc S ^ 2 * (T ^ 2 + ρ ^ 2 - 1)
          = (T * S) ^ 2 + ((A * S) ^ 2 + (B * S) ^ 2 + 2 * (A * S) * (B * S) * k) - S ^ 2 := by
            rw [e1]
            ring
        _ = S₁ ^ 2 + S₂ ^ 2 + 2 * S₁ * S₂ * cos l - S ^ 2 := by
            rw [T', A', B', hxy]
            linear_combination S₁ ^ 2 * x2 + S₂ ^ 2 * y2
        _ = 0 := by
            rw [ec, eS]
            linear_combination (-S₁ ^ 2) * q₂ - S₂ ^ 2 * q₁
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 S0.ne')
    linarith
  have T1 : -1 ≤ T ∧ T ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ρ]) one_pos.le
  have ρc : cos (arccos T) = T := cos_arccos T1.1 T1.2
  have ρs : sin (arccos T) = ρ := by rw [sin_arccos, unit, sqrt_sq ρ0]
  have ρ1 : 0 ≤ arccos T := arccos_nonneg T
  -- it lies in the hull of `x` and `y`
  have conv : S ≤ S₁ + S₂ := by
    rw [eS]
    nlinarith [mul_nonneg p₁ (sub_nonneg.2 g₂), mul_nonneg p₂ (sub_nonneg.2 g₁)]
  obtain ⟨w, w1, w2⟩ : ∃ w, r w = arccos T ∧ (sin (arccos T) ≠ 0 → dir w = ζ) := by
    refine hs x y _ ⟨ρ1, arccos_le_pi T⟩ ζ ⟨S₁ / S, S₂ / S, div_nonneg p₁ S0.le,
      div_nonneg p₂ S0.le, ?_, fun a ha ξ => ?_⟩
    · rw [← add_div, le_div_iff₀ S0, one_mul]
      exact conv
    · have k1 := mul_le_mul_of_nonneg_left (e4 ξ) (sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2)
      rw [ρc, ρs]
      calc S₁ / S * (cos (r x) * cos a + sin (r x) * sin a * cos (dist (dir x) ξ)) +
              S₂ / S * (cos (r y) * cos a + sin (r y) * sin a * cos (dist (dir y) ξ))
          = T * cos a + sin a * (A * cos (dist (dir x) ξ) + B * cos (dist (dir y) ξ)) := by
            rw [hT, hA, hB]
            ring
        _ ≤ T * cos a + ρ * sin a * cos (dist ζ ξ) := by linarith
  have w3 : ∀ ω, ρ * cos (dist ω (dir w)) = ρ * cos (dist ω ζ) := fun ω => by
    by_cases h : sin (arccos T) = 0
    · have : ρ = 0 := by rw [← ρs, h]
      rw [this, zero_mul, zero_mul]
    · rw [w2 h]
  have dw : ∀ u, cos (dist u w) = cos (r u) * T + sin (r u) * (ρ * cos (dist (dir u) ζ)) := by
    intro u
    rw [hd u w, w1, ρc, ρs]
    linear_combination sin (r u) * w3 (dir u)
  refine ⟨w, ?_, ?_, fun z => ?_⟩
  · refine injOn_cos ⟨dist_nonneg, pi x w⟩ ⟨s0, by linarith⟩ (mul_right_cancel₀ S0.ne' ?_)
    rw [dw x, e2, ← hc₂]
    have x2 := sin_sq_add_cos_sq (r x)
    calc (cos (r x) * T + sin (r x) * (A + B * k)) * S
        = cos (r x) * (T * S) + sin (r x) * (A * S + B * S * k) := by ring
      _ = S₁ + S₂ * cos l := by
          rw [T', A', B', hxy]
          linear_combination S₁ * x2
      _ = c₂ * S := by
          rw [ec, eS]
          linear_combination (-S₁) * q₂
  · refine injOn_cos ⟨dist_nonneg, pi w y⟩ ⟨by linarith, by linarith⟩ (mul_right_cancel₀ S0.ne' ?_)
    rw [dist_comm w y, dw y, e3, ← hc₁]
    have y2 := sin_sq_add_cos_sq (r y)
    calc (cos (r y) * T + sin (r y) * (A * k + B)) * S
        = cos (r y) * (T * S) + sin (r y) * (A * S * k + B * S) := by ring
      _ = S₁ * cos l + S₂ := by
          rw [T', A', B', hxy]
          linear_combination S₂ * y2
      _ = c₁ * S := by
          rw [ec, eS]
          linear_combination (-S₂) * q₁
  · have k1 := mul_le_mul_of_nonneg_left (e4 (dir z)) (mul_nonneg (sn z) S0.le)
    rw [dist_comm w z, dw z, hd x z, hd y z, dist_comm (dir z) ζ]
    calc S₁ * (cos (r x) * cos (r z) + sin (r x) * sin (r z) * cos (dist (dir x) (dir z))) +
            S₂ * (cos (r y) * cos (r z) + sin (r y) * sin (r z) * cos (dist (dir y) (dir z)))
        = cos (r z) * (T * S) + sin (r z) * (A * S * cos (dist (dir x) (dir z)) +
            B * S * cos (dist (dir y) (dir z))) := by
          rw [T', A', B']
          ring
      _ = cos (r z) * (T * S) + sin (r z) * S *
            (A * cos (dist (dir x) (dir z)) + B * cos (dist (dir y) (dir z))) := by ring
      _ ≤ cos (r z) * (T * S) + sin (r z) * S * (ρ * cos (dist ζ (dir z))) := by linarith
      _ = S * (cos (r z) * T + sin (r z) * (ρ * cos (dist ζ (dir z)))) := by ring

/-- A number less than `X` and `Y` is less than `α X + β Y`, if `α + β ≥ 1`. -/
theorem lt_combination {κ X Y α β : ℝ} (hX : κ < X) (hY : κ < Y) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (h : 1 ≤ α + β) : κ < α * X + β * Y := by
  refine lt_of_lt_of_le ((lt_min hX hY).trans_le (le_mul_of_one_le_left (le_min X0 Y0) h)) ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) α0)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) β0)

/-- **The spherical cone over a CAT(1) space is CAT(1).** `C` is a ball around the apex, of radius
at most `π / 2`. -/
theorem IsSpherical.of_cone {L C : Type*} [MetricSpace L] [MetricSpace C] (hL : IsSpherical L)
    (pi : ∀ u v : C, dist u v ≤ π) (r : C → ℝ) (dir : C → L) (r0 : ∀ u, 0 ≤ r u)
    (r1 : ∀ u, r u ≤ π / 2)
    (hd : ∀ u v, cos (dist u v) = cos (r u) * cos (r v) +
      sin (r u) * sin (r v) * cos (dist (dir u) (dir v)))
    (hs : ∀ u : C, ∀ t, 0 ≤ t → t ≤ r u → ∀ ξ, ∃ w, r w = t ∧ (t ≠ 0 → dir w = ξ)) :
    IsSpherical C := by
  have r1' : ∀ u, r u ≤ π := fun u => (r1 u).trans (by linarith [pi_pos])
  refine IsSpherical.of_cone_hull hL pi r dir r0 r1' hd fun x y t ht ζ h => ?_
  obtain ⟨α, β, α0, β0, αβ, H⟩ := h
  have cn : ∀ u, 0 ≤ cos (r u) := fun u =>
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [r0 u, pi_pos]) (r1 u)
  have k := H 0 ⟨le_rfl, pi_pos.le⟩ ζ
  simp only [cos_zero, sin_zero, mul_one, mul_zero, zero_mul, add_zero] at k
  -- the point is not farther from the apex than `x` or `y`
  have far : t ≤ r x ∨ t ≤ r y := by
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    exact absurd k (not_le.2 (lt_combination
      (cos_lt_cos_of_nonneg_of_le_pi (r0 x) ht.2 (not_le.1 h1))
      (cos_lt_cos_of_nonneg_of_le_pi (r0 y) ht.2 (not_le.1 h2)) (cn x) (cn y) α0 β0 αβ))
  have nz : sin t ≠ 0 → t ≠ 0 := fun h e => h (by rw [e, sin_zero])
  rcases far with h | h
  · obtain ⟨w, w1, w2⟩ := hs x t ht.1 h ζ
    exact ⟨w, w1, fun h => w2 (nz h)⟩
  · obtain ⟨w, w1, w2⟩ := hs y t ht.1 h ζ
    exact ⟨w, w1, fun h => w2 (nz h)⟩

/-- **Any ball in the spherical cone over a CAT(1) space is CAT(1)**, if its radius is at most
`π / 2`. `C` is the ball around the point at distance `a` from the apex in the direction `ξ₀`. The
number `κ` is the cosine of the radius. -/
theorem IsSpherical.of_cone_ball {L C : Type*} [MetricSpace L] [MetricSpace C] (hL : IsSpherical L)
    (pi : ∀ u v : C, dist u v ≤ π) (r : C → ℝ) (dir : C → L) (r0 : ∀ u, 0 ≤ r u)
    (r1 : ∀ u, r u ≤ π)
    (hd : ∀ u v, cos (dist u v) = cos (r u) * cos (r v) +
      sin (r u) * sin (r v) * cos (dist (dir u) (dir v)))
    {a κ : ℝ} {ξ₀ : L} (ha : a ∈ Set.Icc 0 π) (κ0 : 0 ≤ κ)
    (hb : ∀ u, κ < cos (r u) * cos a + sin (r u) * sin a * cos (dist (dir u) ξ₀))
    (hs : ∀ t ∈ Set.Icc 0 π, ∀ ξ, κ < cos t * cos a + sin t * sin a * cos (dist ξ ξ₀) →
      ∃ w, r w = t ∧ (sin t ≠ 0 → dir w = ξ)) :
    IsSpherical C := by
  refine IsSpherical.of_cone_hull hL pi r dir r0 r1 hd fun x y t ht ζ h => hs t ht ζ ?_
  obtain ⟨α, β, α0, β0, αβ, H⟩ := h
  exact (lt_combination (hb x) (hb y) (κ0.trans (hb x).le) (κ0.trans (hb y).le) α0 β0 αβ).trans_le
    (H a ha ξ₀)

end SmoothCAT
