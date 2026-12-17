import GroupApproximation.SmoothCAT.MetricParts

/-!
# Curvature at most 1 as an inequality, and cones

`IsSpherical X` (in `MetricParts.lean`) is CAT(1) without triangles: along a segment the function
`f = cos d(z, ·)` satisfies `f'' ≥ - f`, for every point `z`, with the metric cut off at `π`.

* `IsSpherical.of_points`, `IsHyperbolic.of_points`: it is enough to find for any two points ONE
  segment on which the inequality holds. Then this segment is the only one.
* `exists_add`: addition in the cone over `X`. Think of a pair `(A, ξ)` with `A ≥ 0` as a vector of
  length `A` in the direction `ξ`, and of `A B cos d(ξ, η)` as the inner product of `(A, ξ)` and
  `(B, η)`. Any two vectors have a sum `(r, ζ)`: its inner products with the two vectors are the
  expected ones, and its inner product with any other vector is AT LEAST the expected one.
* `IsHyperbolic.of_cone`: the hyperbolic cone over a CAT(1) space is CAT(-1) (Berestovskii).

With `exists_add` the theorem on cones is plain algebra (`cone_unit`, `cone_dist`, `cone_le`).
No case distinction is needed for segments through the apex.
-/

open Real

namespace SmoothCAT

/-! ### One good segment is enough -/

theorem cosh_inj_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : cosh u = cosh v) : u = v := by
  have k1 := cosh_le_cosh.1 e.le
  have k2 := cosh_le_cosh.1 e.ge
  rw [abs_of_nonneg hu, abs_of_nonneg hv] at k1 k2
  exact le_antisymm k1 k2

/-- The segment from `x` to `y` as a curve, if its points exist and are unique. -/
theorem exists_segment {C : Type*} [MetricSpace C] {x y : C}
    (seg : ∀ z : C, dist x z ≤ dist x y → ∀ s ∈ Set.Icc 0 (dist x z),
      ∃ p, dist x p = s ∧ dist p z = dist x z - s)
    (uniq : ∀ p q : C, Between x p y → Between x q y → dist x p = dist x q → p = q) :
    ∃ γ : ℝ → C, γ 0 = x ∧ γ (dist x y) = y ∧
      (∀ s ∈ Set.Icc 0 (dist x y), dist x (γ s) = s ∧ dist (γ s) y = dist x y - s) ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := by
  have hd : 0 ≤ dist x y := dist_nonneg
  haveI : Nonempty C := ⟨x⟩
  choose! γ hγ using seg y le_rfl
  have h1 : ∀ s ∈ Set.Icc 0 (dist x y), dist x (γ s) = s := fun s hs => (hγ s hs).1
  have h2 : ∀ s ∈ Set.Icc 0 (dist x y), dist (γ s) y = dist x y - s := fun s hs => (hγ s hs).2
  have main : ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), s ≤ t →
      dist (γ s) (γ t) = t - s := by
    intro s hs t ht hst
    obtain ⟨q, q1, q2⟩ := seg (γ t) (by rw [h1 t ht]; exact ht.2) s
      ⟨hs.1, by rw [h1 t ht]; exact hst⟩
    rw [h1 t ht] at q2
    have b1 : dist q y ≤ dist x y - s := by
      have := dist_triangle q (γ t) y
      rw [q2, h2 t ht] at this
      linarith
    have b2 := dist_triangle x q y
    have e : q = γ s := uniq q (γ s) (by unfold Between; linarith)
      (by unfold Between; rw [h1 s hs, h2 s hs]; ring) (by rw [q1, h1 s hs])
    rw [← e, q2]
  refine ⟨γ, ?_, ?_, hγ, ?_⟩
  · exact (dist_eq_zero.1 (h1 0 ⟨le_rfl, hd⟩)).symm
  · have := h2 (dist x y) ⟨hd, le_rfl⟩
    rw [sub_self] at this
    exact dist_eq_zero.1 this
  · intro s hs t ht
    rcases le_total s t with h | h
    · rw [main s hs t ht h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, main t ht s hs h, abs_of_nonneg (sub_nonneg.2 h)]

/-- If any two points are joined by a segment, and the points of segments are unique, then the
space is geodesic. -/
theorem isGeodesicSpace_of_points {C : Type*} [MetricSpace C]
    (seg : ∀ x y : C, ∀ s ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = s ∧ dist p y = dist x y - s)
    (uniq : ∀ x y p q : C, Between x p y → Between x q y → dist x p = dist x q → p = q) :
    IsGeodesicSpace C := fun x y => by
  obtain ⟨γ, h0, h1, -, h⟩ := exists_segment (fun z _ => seg x z) (uniq x y)
  exact ⟨γ, h0, h1, h⟩

theorem IsHyperbolic.of_points {C : Type*} [MetricSpace C]
    (h : ∀ x y : C, ∀ s ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = s ∧ dist p y = dist x y - s ∧
      ∀ z, cosh (dist p z) * sinh (dist x y) ≤
        sinh (dist x y - s) * cosh (dist x z) + sinh s * cosh (dist y z)) : IsHyperbolic C := by
  have key : ∀ x y p' : C, Between x p' y → ∀ p, dist x p = dist x p' →
      (∀ z, cosh (dist p z) * sinh (dist x y) ≤ sinh (dist x y - dist x p') * cosh (dist x z) +
        sinh (dist x p') * cosh (dist y z)) → p = p' := by
    intro x y p' hp' p e1 H
    unfold Between at hp'
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | h0
    · have a1 : dist x p' = 0 := by
        linarith [dist_nonneg (x := x) (y := p'), dist_nonneg (x := p') (y := y)]
      exact (dist_eq_zero.1 (e1.trans a1)).symm.trans (dist_eq_zero.1 a1)
    · have k := H p'
      have e3 : dist y p' = dist x y - dist x p' := by
        rw [dist_comm y p']
        linarith
      have e4 := sinh_add (dist x y - dist x p') (dist x p')
      rw [sub_add_cancel] at e4
      rw [e3] at k
      have k2 : cosh (dist p p') ≤ cosh 0 := by
        rw [cosh_zero]
        exact le_of_mul_le_mul_right (by linarith) (sinh_pos_iff.2 h0)
      rw [cosh_le_cosh, abs_zero, abs_of_nonneg dist_nonneg] at k2
      exact dist_eq_zero.1 (le_antisymm k2 dist_nonneg)
  have pt : ∀ x y p' : C, Between x p' y → ∀ z, cosh (dist p' z) * sinh (dist x y) ≤
      sinh (dist x y - dist x p') * cosh (dist x z) + sinh (dist x p') * cosh (dist y z) := by
    intro x y p' hp'
    have hp := hp'
    unfold Between at hp
    obtain ⟨p, e1, -, H⟩ := h x y (dist x p')
      ⟨dist_nonneg, by linarith [dist_nonneg (x := p') (y := y)]⟩
    rw [← key x y p' hp' p e1 H]
    rw [e1]
    exact H
  refine ⟨isGeodesicSpace_of_points (fun x y s hs => ?_) fun x y p q hp hq e => ?_, ?_⟩
  · obtain ⟨p, e1, e2, -⟩ := h x y s hs
    exact ⟨p, e1, e2⟩
  · refine key x y q hq p e ?_
    rw [← e]
    exact pt x y p hp
  · intro x y p z hp
    have hp' := hp
    unfold Between at hp'
    have e : dist p y = dist x y - dist x p := by linarith
    rw [e]
    exact pt x y p hp z

/-- The points of a segment of length less than `π` on which the inequality holds are unique. -/
theorem eq_of_spherical {C : Type*} [MetricSpace C] {x y p p' : C} (pi : dist p p' ≤ π)
    (hl : dist x y < π) (hp' : Between x p' y) (e1 : dist x p = dist x p')
    (H : sin (dist x y - dist x p') * cos (dist x p') + sin (dist x p') * cos (dist y p') ≤
      sin (dist x y) * cos (dist p p')) : p = p' := by
  unfold Between at hp'
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | h0
  · have a1 : dist x p' = 0 := by
      linarith [dist_nonneg (x := x) (y := p'), dist_nonneg (x := p') (y := y)]
    exact (dist_eq_zero.1 (e1.trans a1)).symm.trans (dist_eq_zero.1 a1)
  · have e3 : dist y p' = dist x y - dist x p' := by
      rw [dist_comm y p']
      linarith
    have e4 := sin_add (dist x y - dist x p') (dist x p')
    rw [sub_add_cancel] at e4
    rw [e3] at H
    have k2 : 1 ≤ cos (dist p p') :=
      le_of_mul_le_mul_left (by linarith) (sin_pos_of_pos_of_lt_pi h0 hl)
    have k3 := le_antisymm (cos_le_one _) k2
    have k4 := (cos_eq_one_iff_of_lt_of_lt
      (by linarith [dist_nonneg (x := p) (y := p'), pi_pos]) (by linarith [pi_pos])).1 k3
    exact dist_eq_zero.1 k4

theorem IsSpherical.of_points {C : Type*} [MetricSpace C] (pi : ∀ x y : C, dist x y ≤ π)
    (h : ∀ x y : C, dist x y < π → ∀ s ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = s ∧
      dist p y = dist x y - s ∧ ∀ z, sin (dist x y - s) * cos (dist x z) +
        sin s * cos (dist y z) ≤ sin (dist x y) * cos (dist p z)) : IsSpherical C where
  le_pi := pi
  seg x y hl s hs := by
    obtain ⟨p, e1, e2, -⟩ := h x y hl s hs
    exact ⟨p, e1, e2⟩
  stewart x y p' hl hp' z := by
    have hp := hp'
    unfold Between at hp
    obtain ⟨p, e1, -, H⟩ := h x y hl (dist x p')
      ⟨dist_nonneg, by linarith [dist_nonneg (x := p') (y := y)]⟩
    have e : dist p' y = dist x y - dist x p' := by linarith
    rw [e, ← eq_of_spherical (pi p p') hl hp' e1 (H p'), e1]
    exact H z

/-- In a CAT(1) space the points of segments of length less than `π` are unique. -/
theorem IsSpherical.eq_of_between {C : Type*} [MetricSpace C] (h : IsSpherical C) {x y p p' : C}
    (hl : dist x y < π) (hp : Between x p y) (hp' : Between x p' y) (e : dist x p = dist x p') :
    p = p' := by
  refine eq_of_spherical (h.le_pi p p') hl hp' e ?_
  have k := h.stewart x y p hl hp p'
  unfold Between at hp
  have e2 : dist p y = dist x y - dist x p' := by linarith
  rwa [e2, e] at k

/-! ### Addition in the cone -/

/-- The sum of two vectors of lengths `A`, `B` with angle `θ`, in polar coordinates. -/
theorem exists_polar {A B θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : 0 < A + B) (h0 : 0 < θ)
    (h1 : θ < π) : ∃ r φ : ℝ, 0 < r ∧ 0 ≤ φ ∧ φ ≤ θ ∧ r * cos φ = A + B * cos θ ∧
      r * sin φ = B * sin θ ∧ r * sin (θ - φ) = A * sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  obtain ⟨P, hP⟩ : ∃ P, P = A + B * cos θ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B * sin θ := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have pos : 0 < P ^ 2 + Q ^ 2 := by
    rcases eq_or_lt_of_le hB with hB | hB
    · have : P = A := by
        rw [hP, ← hB]
        ring
      have : 0 < P := by linarith
      positivity
    · have : 0 < Q := by
        rw [hQ]
        positivity
      positivity
  obtain ⟨r, hr⟩ : ∃ r, r = √(P ^ 2 + Q ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by
    rw [hr]
    exact sqrt_pos.2 pos
  have r2 : r ^ 2 = P ^ 2 + Q ^ 2 := by
    rw [hr]
    exact sq_sqrt pos.le
  have b : -r ≤ P ∧ P ≤ r := abs_le_of_sq_le_sq' (by linarith [sq_nonneg Q]) r0.le
  have c : cos (arccos (P / r)) = P / r :=
    cos_arccos (by rw [le_div_iff₀ r0]; linarith) (by rw [div_le_one r0]; exact b.2)
  have s : sin (arccos (P / r)) = Q / r := by
    rw [sin_arccos]
    have : 1 - (P / r) ^ 2 = (Q / r) ^ 2 := by
      field_simp
      linarith
    rw [this, sqrt_sq (by positivity)]
  have c' : r * cos (arccos (P / r)) = P := by
    rw [c]
    field_simp
  have s' : r * sin (arccos (P / r)) = Q := by
    rw [s]
    field_simp
  have d : r * sin (θ - arccos (P / r)) = A * sin θ := by
    rw [sin_sub]
    linear_combination sin θ * c' - cos θ * s' + sin θ * hP - cos θ * hQ
  refine ⟨r, arccos (P / r), r0, arccos_nonneg _, ?_, c'.trans hP, s'.trans hQ, d⟩
  by_contra hlt
  have k : sin (θ - arccos (P / r)) < 0 := sin_neg_of_neg_of_neg_pi_lt
    (by linarith [not_le.1 hlt]) (by linarith [arccos_le_pi (P / r)])
  have k2 : r * sin (θ - arccos (P / r)) < 0 := mul_neg_of_pos_of_neg r0 k
  have k3 : 0 ≤ A * sin θ := by positivity
  linarith

theorem cos_add_cos_nonpos {α β : ℝ} (hα : α ≤ π) (hβ : β ≤ π) (h : π ≤ α + β) :
    cos α + cos β ≤ 0 := by
  have k := cos_le_cos_of_nonneg_of_le_pi (x := π - α) (y := β) (by linarith) hβ (by linarith)
  rw [cos_pi_sub] at k
  linarith

/-- **Addition in the cone.** The vectors `(A, ξ)` and `(B, η)` have a sum `(r, ζ)`. Its inner
products with vectors in the directions in `T` are at least the expected ones, if `T` is a set of
points for which the inequality of CAT(1) holds along a segment from `ξ` to `η`. -/
theorem exists_add {X : Type*} [MetricSpace X] (pi : ∀ x y : X, dist x y ≤ π) {T : Set X} {ξ η : X}
    (H : dist ξ η < π → ∀ s ∈ Set.Icc 0 (dist ξ η), ∃ p, dist ξ p = s ∧ dist p η = dist ξ η - s ∧
      ∀ ω ∈ T, sin (dist ξ η - s) * cos (dist ξ ω) + sin s * cos (dist η ω) ≤
        sin (dist ξ η) * cos (dist p ω))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ (r : ℝ) (ζ : X), 0 ≤ r ∧ r ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * cos (dist ξ η) ∧
      Between ξ ζ η ∧ r * cos (dist ξ ζ) = A + B * cos (dist ξ η) ∧
      r * cos (dist η ζ) = A * cos (dist ξ η) + B ∧
      ∀ ω ∈ T, A * cos (dist ξ ω) + B * cos (dist η ω) ≤ r * cos (dist ζ ω) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = dist ξ η := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by
    rw [hθ]
    exact dist_nonneg
  rcases eq_or_lt_of_le (add_nonneg hA hB) with h | h
  · have a0 : A = 0 := by linarith
    have b0 : B = 0 := by linarith
    refine ⟨0, ξ, le_rfl, ?_, ?_, ?_, ?_, fun ω _ => ?_⟩
    · rw [a0, b0]
      ring
    · unfold Between
      rw [dist_self, zero_add]
    all_goals
      rw [a0, b0]
      simp
  rcases eq_or_lt_of_le θ0 with h0 | h0
  · have e : η = ξ := (dist_eq_zero.1 (hθ.symm.trans h0.symm)).symm
    rw [e]
    refine ⟨A + B, ξ, h.le, ?_, ?_, ?_, ?_, fun ω _ => ?_⟩
    · rw [dist_self, cos_zero]
      ring
    · unfold Between
      rw [dist_self, zero_add]
    · rw [dist_self, cos_zero]
      ring
    · rw [dist_self, cos_zero]
      ring
    · linarith
  rcases eq_or_lt_of_le (pi ξ η) with h1 | h1
  · -- the two directions are opposite to each other
    have opp : ∀ ω, cos (dist ξ ω) + cos (dist η ω) ≤ 0 := fun ω => by
      refine cos_add_cos_nonpos (pi _ _) (pi _ _) ?_
      rw [← h1, dist_comm η ω]
      exact dist_triangle ξ ω η
    rcases le_total B A with hc | hc
    · refine ⟨A - B, ξ, by linarith, ?_, ?_, ?_, ?_, fun ω _ => ?_⟩
      · rw [h1, cos_pi]
        ring
      · unfold Between
        rw [dist_self, zero_add]
      · rw [h1, dist_self, cos_zero, cos_pi]
        ring
      · rw [dist_comm η ξ, h1, cos_pi]
        ring
      · linarith [mul_nonneg hB (neg_nonneg.2 (opp ω)), mul_nonneg hA (neg_nonneg.2 (opp ω))]
    · refine ⟨B - A, η, by linarith, ?_, ?_, ?_, ?_, fun ω _ => ?_⟩
      · rw [h1, cos_pi]
        ring
      · unfold Between
        rw [dist_self, add_zero]
      · rw [h1, cos_pi]
        ring
      · rw [h1, dist_self, cos_zero, cos_pi]
        ring
      · linarith [mul_nonneg hB (neg_nonneg.2 (opp ω)), mul_nonneg hA (neg_nonneg.2 (opp ω))]
  · rw [← hθ] at h1
    obtain ⟨r, φ, r0, φ0, φ1, e1, e2, e3⟩ := exists_polar hA hB h h0 h1
    obtain ⟨p, p1, p2, p3⟩ := H (by rwa [← hθ]) φ ⟨φ0, by rwa [← hθ]⟩
    have sθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
    rw [← hθ] at p2 p3 ⊢
    refine ⟨r, p, r0.le, ?_, ?_, ?_, ?_, fun ω hω => ?_⟩
    · linear_combination (r * cos φ + A + B * cos θ) * e1 + (r * sin φ + B * sin θ) * e2 -
        r ^ 2 * sin_sq_add_cos_sq φ + B ^ 2 * sin_sq_add_cos_sq θ
    · unfold Between
      rw [p1, p2, ← hθ]
      ring
    · rw [p1, e1]
    · rw [dist_comm η p, p2, cos_sub]
      linear_combination cos θ * e1 + sin θ * e2 + B * sin_sq_add_cos_sq θ
    · have k := mul_le_mul_of_nonneg_left (p3 ω hω) r0.le
      refine le_of_mul_le_mul_left ?_ sθ
      calc sin θ * (A * cos (dist ξ ω) + B * cos (dist η ω))
          = r * (sin (θ - φ) * cos (dist ξ ω) + sin φ * cos (dist η ω)) := by
            linear_combination (-cos (dist ξ ω)) * e3 - cos (dist η ω) * e2
        _ ≤ r * (sin θ * cos (dist p ω)) := k
        _ = sin θ * (r * cos (dist p ω)) := by ring

theorem IsSpherical.exists_add {X : Type*} [MetricSpace X] (h : IsSpherical X) (ξ η : X) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ (r : ℝ) (ζ : X), 0 ≤ r ∧ r ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * cos (dist ξ η) ∧
      Between ξ ζ η ∧ r * cos (dist ξ ζ) = A + B * cos (dist ξ η) ∧
      r * cos (dist η ζ) = A * cos (dist ξ η) + B ∧
      ∀ ω, A * cos (dist ξ ω) + B * cos (dist η ω) ≤ r * cos (dist ζ ω) := by
  obtain ⟨r, ζ, a1, a2, a3, a4, a5, a6⟩ := SmoothCAT.exists_add (T := Set.univ) h.le_pi (ξ := ξ)
    (η := η) (fun hl s hs => by
      obtain ⟨p, p1, p2⟩ := h.seg ξ η hl s hs
      refine ⟨p, p1, p2, fun ω _ => ?_⟩
      have k := h.stewart ξ η p hl (by unfold Between; rw [p1, p2]; ring) ω
      rwa [p1, p2] at k) hA hB
  exact ⟨r, ζ, a1, a2, a3, a4, a5, fun ω => a6 ω trivial⟩

/-! ### The algebra of cones

The hyperbolic case is `ε = 1` and the spherical case is `ε = -1`. A segment is cut into two parts.
The (hyperbolic) sines of the segment and of the two parts are `S`, `S₁`, `S₂`, and the cosines of
the parts are `c₁`, `c₂`. The distances of the end points from the apex have the cosines `x`, `y`
and the sines `x'`, `y'`, and `k` is the cosine of the angle at the apex. The point between the two
parts has the coordinates `(T, ρ)`, where `ρ` is the length of the sum of two vectors of lengths
`A`, `B` with this angle. -/

section Algebra

variable {ε S S₁ S₂ c₁ c₂ x x' y y' k A B T ρ : ℝ}

/-- The point lies on the model surface. -/
theorem cone_unit (S0 : 0 < S) (eS : S = S₁ * c₂ + c₁ * S₂) (q₁ : c₁ ^ 2 = 1 + ε * S₁ ^ 2)
    (q₂ : c₂ ^ 2 = 1 + ε * S₂ ^ 2) (hx : x ^ 2 = 1 + ε * x' ^ 2) (hy : y ^ 2 = 1 + ε * y' ^ 2)
    (hC : c₁ * c₂ + ε * (S₁ * S₂) = x * y - ε * (x' * y' * k)) (hA : A * S = S₁ * x')
    (hB : B * S = S₂ * y') (hT : T * S = S₁ * x + S₂ * y)
    (hρ : ρ ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * k) : T ^ 2 = 1 + ε * ρ ^ 2 := by
  have e : S ^ 2 * (T ^ 2 - (1 + ε * ρ ^ 2)) = 0 := by
    calc S ^ 2 * (T ^ 2 - (1 + ε * ρ ^ 2))
        = (T * S) ^ 2 - S ^ 2 -
            ε * ((A * S) ^ 2 + (B * S) ^ 2 + 2 * (A * S) * (B * S) * k) := by
          rw [hρ]
          ring
      _ = S₁ ^ 2 + S₂ ^ 2 + 2 * S₁ * S₂ * (c₁ * c₂ + ε * (S₁ * S₂)) - S ^ 2 := by
          rw [hT, hA, hB, hC]
          linear_combination S₁ ^ 2 * hx + S₂ ^ 2 * hy
      _ = 0 := by
          rw [eS]
          linear_combination (-S₁ ^ 2) * q₂ - S₂ ^ 2 * q₁
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (pow_ne_zero 2 S0.ne'))

/-- The cosine of the distance of the point from the first end point. -/
theorem cone_dist (S0 : 0 < S) (eS : S = S₁ * c₂ + c₁ * S₂) (q₂ : c₂ ^ 2 = 1 + ε * S₂ ^ 2)
    (hx : x ^ 2 = 1 + ε * x' ^ 2) (hC : c₁ * c₂ + ε * (S₁ * S₂) = x * y - ε * (x' * y' * k))
    (hA : A * S = S₁ * x') (hB : B * S = S₂ * y') (hT : T * S = S₁ * x + S₂ * y) :
    x * T - ε * (x' * (A + B * k)) = c₂ := by
  refine mul_right_cancel₀ S0.ne' ?_
  calc (x * T - ε * (x' * (A + B * k))) * S
      = x * (T * S) - ε * (x' * (A * S + B * S * k)) := by ring
    _ = S₁ + S₂ * (c₁ * c₂ + ε * (S₁ * S₂)) := by
        rw [hT, hA, hB, hC]
        linear_combination S₁ * hx
    _ = c₂ * S := by
        rw [eS]
        linear_combination (-S₁) * q₂

/-- An inequality for inner products with the sum of the two vectors. -/
theorem cone_le {z c c' q : ℝ} (S0 : 0 < S) (z0 : 0 ≤ z) (hA : A * S = S₁ * x')
    (hB : B * S = S₂ * y') (h : A * c + B * c' ≤ q) :
    z * (S₁ * x' * c + S₂ * y' * c') ≤ z * q * S := by
  have p := mul_le_mul_of_nonneg_left h (mul_nonneg z0 S0.le)
  calc z * (S₁ * x' * c + S₂ * y' * c')
      = z * S * (A * c + B * c') := by
        rw [← hA, ← hB]
        ring
    _ ≤ z * S * q := p
    _ = z * q * S := by ring

/-- In the hyperbolic case the point is not farther from the apex than both end points. -/
theorem cone_far (S0 : 0 < S) (p₁ : 0 ≤ S₁) (y0 : 0 ≤ y) (conv : S₁ + S₂ ≤ S)
    (hT : T * S = S₁ * x + S₂ * y) (h : x ≤ y) : T ≤ y := by
  refine le_of_mul_le_mul_right ?_ S0
  rw [hT]
  linarith [mul_le_mul_of_nonneg_left h p₁, mul_le_mul_of_nonneg_left conv y0]

end Algebra

/-! ### Cones -/

/-- **The hyperbolic cone over a CAT(1) space is CAT(-1)** (Berestovskii). `C` is the cone or a ball
around its apex: `r u` is the distance of `u` from the apex, and `dir u` its direction. -/
theorem IsHyperbolic.of_cone {L C : Type*} [MetricSpace L] [MetricSpace C] (hL : IsSpherical L)
    (r : C → ℝ) (dir : C → L) (r0 : ∀ u, 0 ≤ r u)
    (hd : ∀ u v, cosh (dist u v) = cosh (r u) * cosh (r v) -
      sinh (r u) * sinh (r v) * cos (dist (dir u) (dir v)))
    (hs : ∀ u : C, ∀ t, 0 ≤ t → t ≤ r u → ∀ ξ, ∃ w, r w = t ∧ (t ≠ 0 → dir w = ξ)) :
    IsHyperbolic C := by
  refine IsHyperbolic.of_points fun x y s hs' => ?_
  obtain ⟨l, hl⟩ : ∃ l, l = dist x y := ⟨_, rfl⟩
  rw [← hl] at hs' ⊢
  obtain ⟨s0, s1⟩ := hs'
  rcases eq_or_lt_of_le (s0.trans s1) with l0 | l0
  · have s2 : s = 0 := le_antisymm (s1.trans_eq l0.symm) s0
    refine ⟨x, by rw [dist_self, s2], by rw [← hl, s2, sub_zero], fun z => ?_⟩
    rw [← l0, s2, sub_zero, sinh_zero]
    simp
  have t0 : 0 ≤ l - s := sub_nonneg.2 s1
  have S0 : 0 < sinh l := sinh_pos_iff.2 l0
  obtain ⟨S, hS⟩ : ∃ S, S = sinh l := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = sinh (l - s) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = sinh s := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = cosh (l - s) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = cosh s := ⟨_, rfl⟩
  have sq : ∀ a, cosh a ^ 2 = 1 + 1 * sinh a ^ 2 := fun a => by
    rw [cosh_sq]
    ring
  have q₁ : c₁ ^ 2 = 1 + 1 * S₁ ^ 2 := by rw [hc₁, hS₁, sq]
  have q₂ : c₂ ^ 2 = 1 + 1 * S₂ ^ 2 := by rw [hc₂, hS₂, sq]
  have eS : S = S₁ * c₂ + c₁ * S₂ := by
    have := sinh_add (l - s) s
    rw [sub_add_cancel] at this
    rw [hS, hS₁, hS₂, hc₁, hc₂, this]
  have ec : cosh l = c₁ * c₂ + S₁ * S₂ := by
    have := cosh_add (l - s) s
    rw [sub_add_cancel] at this
    rw [hS₁, hS₂, hc₁, hc₂, this]
  have p₁ : 0 ≤ S₁ := by
    rw [hS₁]
    exact sinh_nonneg_iff.2 t0
  have p₂ : 0 ≤ S₂ := by
    rw [hS₂]
    exact sinh_nonneg_iff.2 s0
  have conv : S₁ + S₂ ≤ S := by
    rw [eS, hc₁, hc₂]
    exact add_le_add (le_mul_of_one_le_right p₁ (one_le_cosh _))
      (le_mul_of_one_le_left p₂ (one_le_cosh _))
  rw [← hS] at S0 ⊢
  rw [← hS₁, ← hS₂]
  have hxy := hd x y
  rw [← hl] at hxy
  obtain ⟨A, hA⟩ : ∃ A, A = S₁ * sinh (r x) / S := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = S₂ * sinh (r y) / S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (S₁ * cosh (r x) + S₂ * cosh (r y)) / S := ⟨_, rfl⟩
  have A' : A * S = S₁ * sinh (r x) := by
    rw [hA, div_mul_cancel₀ _ S0.ne']
  have B' : B * S = S₂ * sinh (r y) := by
    rw [hB, div_mul_cancel₀ _ S0.ne']
  have T' : T * S = S₁ * cosh (r x) + S₂ * cosh (r y) := by
    rw [hT, div_mul_cancel₀ _ S0.ne']
  have T0 : 0 ≤ T := by
    rw [hT]
    exact div_nonneg (add_nonneg (mul_nonneg p₁ (cosh_pos _).le) (mul_nonneg p₂ (cosh_pos _).le))
      S0.le
  obtain ⟨ρ, ζ, ρ0, e1, -, e2, e3, e4⟩ := hL.exists_add (dir x) (dir y) (A := A) (B := B)
    (by rw [hA]; exact div_nonneg (mul_nonneg p₁ (sinh_nonneg_iff.2 (r0 x))) S0.le)
    (by rw [hB]; exact div_nonneg (mul_nonneg p₂ (sinh_nonneg_iff.2 (r0 y))) S0.le)
  obtain ⟨k, hk⟩ : ∃ k, k = cos (dist (dir x) (dir y)) := ⟨_, rfl⟩
  rw [← hk] at hxy e1 e2 e3
  have hC : c₁ * c₂ + 1 * (S₁ * S₂) =
      cosh (r x) * cosh (r y) - 1 * (sinh (r x) * sinh (r y) * k) := by
    linear_combination hxy - ec
  have unit : T ^ 2 = 1 + 1 * ρ ^ 2 :=
    cone_unit S0 eS q₁ q₂ (sq (r x)) (sq (r y)) hC A' B' T' e1
  have ρs : sinh (arsinh ρ) = ρ := sinh_arsinh ρ
  have ρc : cosh (arsinh ρ) = T := by
    rw [cosh_arsinh, show 1 + ρ ^ 2 = T ^ 2 by rw [unit, one_mul], sqrt_sq T0]
  have ρ1 : 0 ≤ arsinh ρ := arsinh_nonneg_iff.2 ρ0
  -- it is not farther from the apex than `x` or `y`
  have le : ∀ u, T ≤ cosh (r u) → arsinh ρ ≤ r u := fun u h => by
    rwa [← ρc, cosh_le_cosh, abs_of_nonneg ρ1, abs_of_nonneg (r0 u)] at h
  obtain ⟨w, w1, w2⟩ : ∃ w, r w = arsinh ρ ∧ (arsinh ρ ≠ 0 → dir w = ζ) := by
    rcases le_total (cosh (r x)) (cosh (r y)) with h | h
    · exact hs y _ ρ1 (le y (cone_far S0 p₁ (cosh_pos _).le conv T' h)) ζ
    · exact hs x _ ρ1 (le x (cone_far S0 p₂ (cosh_pos _).le ((add_comm S₂ S₁).trans_le conv)
        (T'.trans (add_comm _ _)) h)) ζ
  have w3 : ∀ ω, ρ * cos (dist ω (dir w)) = ρ * cos (dist ω ζ) := fun ω => by
    by_cases h : arsinh ρ = 0
    · have : ρ = 0 := by rw [← ρs, h, sinh_zero]
      rw [this, zero_mul, zero_mul]
    · rw [w2 h]
  have dw : ∀ u, cosh (dist u w) = cosh (r u) * T - sinh (r u) * (ρ * cos (dist (dir u) ζ)) := by
    intro u
    rw [hd u w, w1, ρc, ρs]
    linear_combination (-sinh (r u)) * w3 (dir u)
  refine ⟨w, cosh_inj_of_nonneg dist_nonneg s0 ?_, cosh_inj_of_nonneg dist_nonneg t0 ?_,
    fun z => ?_⟩
  · rw [dw x, e2, ← hc₂]
    linear_combination cone_dist S0 eS q₂ (sq (r x)) hC A' B' T'
  · rw [dist_comm w y, dw y, e3, ← hc₁]
    have eS' : S = S₂ * c₁ + c₂ * S₁ := by linear_combination eS
    have hC' : c₂ * c₁ + 1 * (S₂ * S₁) =
        cosh (r y) * cosh (r x) - 1 * (sinh (r y) * sinh (r x) * k) := by
      linear_combination hC
    linear_combination cone_dist S0 eS' q₁ (sq (r y)) hC' B' A' (T'.trans (add_comm _ _))
  · have p := cone_le S0 (sinh_nonneg_iff.2 (r0 z)) A' B' (e4 (dir z))
    rw [dist_comm w z, dw z, hd x z, hd y z, dist_comm (dir z) ζ]
    linear_combination p + cosh (r z) * T'

end SmoothCAT
