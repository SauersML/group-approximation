import GroupApproximation.SmoothCAT.Spherical

/-!
# The spherical cone over a CAT(1) space

* `IsSpherical.of_cone`, `IsSpherical.of_cone_ball`: balls in the spherical cone over a CAT(1) space
  are CAT(1), around the apex and around any point.
-/

open Real

namespace SmoothCAT

/-- An inequality for inner products with a point `(a, a')` of the cone: `(T, ρ)` is the combination
of `(x, x')` and `(y, y')` with the coefficients `S₁ / S` and `S₂ / S`. -/
theorem cone_hull_le {S S₁ S₂ A B T ρ x y x' y' a a' c c' q : ℝ} (hA : A = S₁ * x' / S)
    (hB : B = S₂ * y' / S) (hT : T = (S₁ * x + S₂ * y) / S) (a0 : 0 ≤ a')
    (h : A * c + B * c' ≤ ρ * q) :
    S₁ / S * (x * a + x' * a' * c) + S₂ / S * (y * a + y' * a' * c') ≤ T * a + ρ * a' * q := by
  have k := mul_le_mul_of_nonneg_left h a0
  calc S₁ / S * (x * a + x' * a' * c) + S₂ / S * (y * a + y' * a' * c')
      = T * a + a' * (A * c + B * c') := by
        rw [hT, hA, hB]
        ring
    _ ≤ T * a + ρ * a' * q := by linarith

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
  · have s2 : s = 0 := le_antisymm (s1.trans_eq l0.symm) s0
    refine ⟨x, by rw [dist_self, s2], by rw [← hl, s2, sub_zero], fun z => ?_⟩
    rw [← l0, s2, sub_zero, sin_zero]
    simp
  have t0 : 0 ≤ l - s := sub_nonneg.2 s1
  have t1 : l - s ≤ π := (sub_le_self l s0).trans lt.le
  have S0 : 0 < sin l := sin_pos_of_pos_of_lt_pi l0 lt
  obtain ⟨S, hS⟩ : ∃ S, S = sin l := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = sin (l - s) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = sin s := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = cos (l - s) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = cos s := ⟨_, rfl⟩
  have sq : ∀ a, cos a ^ 2 = 1 + -1 * sin a ^ 2 := fun a => by
    linear_combination sin_sq_add_cos_sq a
  have q₁ : c₁ ^ 2 = 1 + -1 * S₁ ^ 2 := by rw [hc₁, hS₁, sq]
  have q₂ : c₂ ^ 2 = 1 + -1 * S₂ ^ 2 := by rw [hc₂, hS₂, sq]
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
    exact sin_nonneg_of_nonneg_of_le_pi t0 t1
  have p₂ : 0 ≤ S₂ := by
    rw [hS₂]
    exact sin_nonneg_of_nonneg_of_le_pi s0 (s1.trans lt.le)
  have conv : S ≤ S₁ + S₂ := by
    rw [eS, hc₁, hc₂]
    exact add_le_add (mul_le_of_le_one_right p₁ (cos_le_one _))
      (mul_le_of_le_one_left p₂ (cos_le_one _))
  rw [← hS] at S0 ⊢
  rw [← hS₁, ← hS₂]
  have hxy := hd x y
  rw [← hl] at hxy
  have sn : ∀ u, 0 ≤ sin (r u) := fun u =>
    sin_nonneg_of_nonneg_of_le_pi (r0 u) (r1 u)
  obtain ⟨A, hA⟩ : ∃ A, A = S₁ * sin (r x) / S := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = S₂ * sin (r y) / S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S₁ * cos (r x) + S₂ * cos (r y)) / S := ⟨_, rfl⟩
  have A' : A * S = S₁ * sin (r x) := by
    rw [hA, div_mul_cancel₀ _ S0.ne']
  have B' : B * S = S₂ * sin (r y) := by
    rw [hB, div_mul_cancel₀ _ S0.ne']
  have T' : T * S = S₁ * cos (r x) + S₂ * cos (r y) := by
    rw [hT, div_mul_cancel₀ _ S0.ne']
  obtain ⟨ρ, ζ, ρ0, e1, -, e2, e3, e4⟩ := hL.exists_add (dir x) (dir y) (A := A) (B := B)
    (by rw [hA]; exact div_nonneg (mul_nonneg p₁ (sn x)) S0.le)
    (by rw [hB]; exact div_nonneg (mul_nonneg p₂ (sn y)) S0.le)
  obtain ⟨k, hk⟩ : ∃ k, k = cos (dist (dir x) (dir y)) := ⟨_, rfl⟩
  rw [← hk] at hxy e1 e2 e3
  have hC : c₁ * c₂ + -1 * (S₁ * S₂) =
      cos (r x) * cos (r y) - -1 * (sin (r x) * sin (r y) * k) := by
    linear_combination hxy - ec
  -- the new point lies on the sphere
  have unit : T ^ 2 = 1 + -1 * ρ ^ 2 :=
    cone_unit S0 eS q₁ q₂ (sq (r x)) (sq (r y)) hC A' B' T' e1
  have T1 : -1 ≤ T ∧ T ≤ 1 := abs_le_of_sq_le_sq' (by
    rw [unit]
    linarith [sq_nonneg ρ]) one_pos.le
  have ρc : cos (arccos T) = T := cos_arccos T1.1 T1.2
  have ρs : sin (arccos T) = ρ := by
    rw [sin_arccos, show 1 - T ^ 2 = ρ ^ 2 by rw [unit]; ring, sqrt_sq ρ0]
  have ρ1 : 0 ≤ arccos T := arccos_nonneg T
  -- it lies in the hull of `x` and `y`
  obtain ⟨w, w1, w2⟩ : ∃ w, r w = arccos T ∧ (sin (arccos T) ≠ 0 → dir w = ζ) := by
    refine hs x y _ ⟨ρ1, arccos_le_pi T⟩ ζ ⟨S₁ / S, S₂ / S, div_nonneg p₁ S0.le,
      div_nonneg p₂ S0.le, ?_, fun a ha ξ => ?_⟩
    · rw [← add_div, le_div_iff₀ S0, one_mul]
      exact conv
    · rw [ρc, ρs]
      exact cone_hull_le hA hB hT (sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2) (e4 ξ)
  have w3 : ∀ ω, ρ * cos (dist ω (dir w)) = ρ * cos (dist ω ζ) := fun ω => by
    by_cases h : sin (arccos T) = 0
    · have : ρ = 0 := by rw [← ρs, h]
      rw [this, zero_mul, zero_mul]
    · rw [w2 h]
  have dw : ∀ u, cos (dist u w) = cos (r u) * T + sin (r u) * (ρ * cos (dist (dir u) ζ)) := by
    intro u
    rw [hd u w, w1, ρc, ρs]
    linear_combination sin (r u) * w3 (dir u)
  refine ⟨w, injOn_cos ⟨dist_nonneg, pi x w⟩ ⟨s0, s1.trans lt.le⟩ ?_,
    injOn_cos ⟨dist_nonneg, pi w y⟩ ⟨t0, t1⟩ ?_, fun z => ?_⟩
  · rw [dw x, e2, ← hc₂]
    linear_combination cone_dist S0 eS q₂ (sq (r x)) hC A' B' T'
  · rw [dist_comm w y, dw y, e3, ← hc₁]
    have eS' : S = S₂ * c₁ + c₂ * S₁ := by linear_combination eS
    have hC' : c₂ * c₁ + -1 * (S₂ * S₁) =
        cos (r y) * cos (r x) - -1 * (sin (r y) * sin (r x) * k) := by
      linear_combination hC
    linear_combination cone_dist S0 eS' q₁ (sq (r y)) hC' B' A' (T'.trans (add_comm _ _))
  · have p := cone_le S0 (sn z) A' B' (e4 (dir z))
    rw [dist_comm w z, dw z, hd x z, hd y z, dist_comm (dir z) ζ]
    linear_combination p + (-cos (r z)) * T'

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
