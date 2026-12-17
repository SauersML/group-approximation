import GroupApproximation.SmoothCAT.Parts

/-!
# CAT(-1) without comparison triangles

`IsHyperbolic X` says that `X` is a geodesic space and that for `p` on a geodesic from `x` to `y`

`cosh d(p, z) · sinh d(x, y) ≤ sinh d(p, y) · cosh d(x, z) + sinh d(x, p) · cosh d(y, z)`.

In words: along a geodesic the function `f = cosh d(z, ·)` satisfies `f'' ≥ f`. In the hyperbolic plane
there is equality (`stewart_upperHalfPlane`).

* `isCAT_iff`: this is the same as CAT(-1);
* `catMinusOneIsCATZero`: a CAT(-1) space is CAT(0). The reason is that `cosh √u` is a convex
  function of `u ≥ 0` (`cosh_le_of_sq_eq`).
-/

open UpperHalfPlane

namespace SmoothCAT

/-- A geodesic space in which `f = cosh d(z, ·)` satisfies `f'' ≥ f` along geodesics. -/
structure IsHyperbolic (X : Type*) [MetricSpace X] : Prop where
  geodesic : IsGeodesicSpace X
  stewart : ∀ x y p z : X, Between x p y →
    Real.cosh (dist p z) * Real.sinh (dist x y) ≤
      Real.sinh (dist p y) * Real.cosh (dist x z) + Real.sinh (dist x p) * Real.cosh (dist y z)

/-! ### Triangles in a model space -/

/-- If the opposite inequality holds in `P`, then the triangles of `X` are at most as fat as the
triangles with the same side lengths in `P`. -/
theorem IsHyperbolic.isCAT {P X : Type*} [MetricSpace P] [MetricSpace X] (h : IsHyperbolic X)
    (hP : ∀ x y p z : P, Between x p y →
      Real.sinh (dist p y) * Real.cosh (dist x z) + Real.sinh (dist x p) * Real.cosh (dist y z) ≤
        Real.cosh (dist p z) * Real.sinh (dist x y)) : IsCAT P X where
  geodesic := h.geodesic
  thin x y z p q x' y' z' p' q' hp hq e1 e2 e3 e4 e5 e6 e7 := by
    have step : ∀ (x y p z : X) (x' y' p' z' : P), Between x p y → dist x' y' = dist x y →
        dist x' p' = dist x p → dist p' y' = dist p y → dist x z ≤ dist x' z' →
        dist y z ≤ dist y' z' → dist p z ≤ dist p' z' := by
      intro x y p z x' y' p' z' hp e1 e2 e3 l1 l2
      have hp' : Between x' p' y' := by
        unfold Between at hp ⊢
        rw [e1, e2, e3, hp]
      rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with hd | hd
      · have h0 : dist x p = 0 := by
          unfold Between at hp
          linarith [dist_nonneg (x := x) (y := p), dist_nonneg (x := p) (y := y)]
        have h1 : x' = p' := dist_eq_zero.1 (e2.trans h0)
        have h2 : x = p := dist_eq_zero.1 h0
        rw [← h1, ← h2]
        exact l1
      · have k1 := h.stewart x y p z hp
        have k2 := hP x' y' p' z' hp'
        rw [e1, e2, e3] at k2
        have m1 : Real.cosh (dist x z) ≤ Real.cosh (dist x' z') := by
          rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
          exact l1
        have m2 : Real.cosh (dist y z) ≤ Real.cosh (dist y' z') := by
          rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
          exact l2
        have n1 := mul_le_mul_of_nonneg_left m1
          (Real.sinh_nonneg_iff.2 (dist_nonneg : 0 ≤ dist p y))
        have n2 := mul_le_mul_of_nonneg_left m2
          (Real.sinh_nonneg_iff.2 (dist_nonneg : 0 ≤ dist x p))
        have k : Real.cosh (dist p z) ≤ Real.cosh (dist p' z') :=
          le_of_mul_le_mul_right (by linarith) (Real.sinh_pos_iff.2 hd)
        rwa [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at k
    have s1 : dist p z ≤ dist p' z' := step x y p z x' y' p' z' hp e1 e4 e5 e3.ge e2.ge
    have s2 : dist q p ≤ dist q' p' := step x z q p x' z' q' p' hq e3 e6 e7 e4.ge (by
      rw [dist_comm z p, dist_comm z' p']
      exact s1)
    rwa [dist_comm q p, dist_comm q' p'] at s2

/-! ### The hyperbolic plane -/

/-- Points of the hyperbolic plane as vectors `(A, B, C)` with `A C - B² = 1`: if `p` lies between
`x` and `y`, then `sinh(a + b) p = sinh(b) x + sinh(a) y`. -/
theorem lorentz_aux {a b A₁ B₁ C₁ A₂ B₂ C₂ A B C : ℝ} (h1 : A₁ * C₁ - B₁ ^ 2 = 1)
    (h2 : A₂ * C₂ - B₂ ^ 2 = 1) (h0 : A * C - B ^ 2 = 1) (hA : 0 < A)
    (e1 : Real.cosh a = (A₁ * C + C₁ * A) / 2 - B₁ * B)
    (e2 : Real.cosh b = (A * C₂ + C * A₂) / 2 - B * B₂)
    (e3 : Real.cosh (a + b) = (A₁ * C₂ + C₁ * A₂) / 2 - B₁ * B₂) :
    Real.sinh b * A₁ + Real.sinh a * A₂ = Real.sinh (a + b) * A ∧
      Real.sinh b * B₁ + Real.sinh a * B₂ = Real.sinh (a + b) * B ∧
      Real.sinh b * C₁ + Real.sinh a * C₂ = Real.sinh (a + b) * C := by
  have T : Real.sinh b ^ 2 + Real.sinh a ^ 2 + Real.sinh (a + b) ^ 2 +
      2 * Real.sinh b * Real.sinh a * Real.cosh (a + b) -
      2 * Real.sinh b * Real.sinh (a + b) * Real.cosh a -
      2 * Real.sinh a * Real.sinh (a + b) * Real.cosh b = 0 := by
    rw [Real.sinh_add, Real.cosh_add]
    linear_combination (-Real.sinh b ^ 2) * Real.cosh_sq a + (-Real.sinh a ^ 2) * Real.cosh_sq b
  have O : Real.sinh b * Real.cosh a + Real.sinh a * Real.cosh b = Real.sinh (a + b) := by
    rw [Real.sinh_add]
    ring
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sinh (a + b) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = Real.sinh a := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.sinh b := ⟨_, rfl⟩
  rw [← hσ, ← hα, ← hβ] at T O ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = β * A₁ + α * A₂ - σ * A := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = β * B₁ + α * B₂ - σ * B := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = β * C₁ + α * C₂ - σ * C := ⟨_, rfl⟩
  have q : U * W - V ^ 2 = 0 := by
    rw [hU, hV, hW]
    linear_combination β ^ 2 * h1 + α ^ 2 * h2 + σ ^ 2 * h0 - 2 * β * α * e3 + 2 * β * σ * e1 +
      2 * α * σ * e2 + T
  have o : U * C + A * W - 2 * V * B = 0 := by
    rw [hU, hV, hW]
    linear_combination (-2 * β) * e1 - 2 * α * e2 - 2 * σ * h0 + 2 * O
  have s : (U * C - A * W) ^ 2 + 4 * V ^ 2 = 0 := by
    linear_combination (U * C + A * W + 2 * V * B) * o - 4 * A * C * q - 4 * V ^ 2 * h0
  have v0 : V = 0 := by
    have : V ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (U * C - A * W)]) (sq_nonneg V)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have d0 : U * C - A * W = 0 := by
    have : (U * C - A * W) ^ 2 = 0 := by
      rw [v0] at s
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have w0 : W = 0 := by
    have : A * W = 0 := by
      rw [v0] at o
      linarith
    exact (mul_eq_zero.1 this).resolve_left hA.ne'
  have u0 : U = 0 := by
    have hC : C ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg B]
    have : U * C = 0 := by
      rw [w0] at d0
      linarith
    exact (mul_eq_zero.1 this).resolve_right hC
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The equality of Stewart in the hyperbolic plane. -/
theorem stewart_upperHalfPlane (x y p z : ℍ) (h : Between x p y) :
    Real.sinh (dist p y) * Real.cosh (dist x z) + Real.sinh (dist x p) * Real.cosh (dist y z) =
      Real.cosh (dist p z) * Real.sinh (dist x y) := by
  have vec : ∀ v : ℍ, ∃ A B C : ℝ, A = v.im⁻¹ ∧ B = v.re / v.im ∧
      C = (v.re ^ 2 + v.im ^ 2) / v.im ∧ 0 < A ∧ A * C - B ^ 2 = 1 := by
    intro v
    have hv := v.im_pos
    refine ⟨_, _, _, rfl, rfl, rfl, inv_pos.2 hv, ?_⟩
    field_simp
    ring
  have form : ∀ v w : ℍ, Real.cosh (dist v w) =
      (v.im⁻¹ * ((w.re ^ 2 + w.im ^ 2) / w.im) + (v.re ^ 2 + v.im ^ 2) / v.im * w.im⁻¹) / 2 -
        v.re / v.im * (w.re / w.im) := by
    intro v w
    have hv := v.im_pos
    have hw := w.im_pos
    rw [cosh_dist']
    field_simp
    ring
  obtain ⟨A₁, B₁, C₁, a1, b1, c1, -, n1⟩ := vec x
  obtain ⟨A₂, B₂, C₂, a2, b2, c2, -, n2⟩ := vec y
  obtain ⟨A, B, C, a0, b0, c0, pos, n0⟩ := vec p
  obtain ⟨A₃, B₃, C₃, a3, b3, c3, -, -⟩ := vec z
  have f1 := form x p
  have f2 := form p y
  have f3 := form x y
  have g1 := form x z
  have g2 := form y z
  have g0 := form p z
  rw [← a1, ← b1, ← c1, ← a0, ← b0, ← c0] at f1
  rw [← a2, ← b2, ← c2, ← a0, ← b0, ← c0] at f2
  rw [← a1, ← b1, ← c1, ← a2, ← b2, ← c2] at f3
  rw [← a1, ← b1, ← c1, ← a3, ← b3, ← c3] at g1
  rw [← a2, ← b2, ← c2, ← a3, ← b3, ← c3] at g2
  rw [← a0, ← b0, ← c0, ← a3, ← b3, ← c3] at g0
  have hb : dist x y = dist x p + dist p y := h.symm
  rw [hb] at f3 ⊢
  obtain ⟨hU, hV, hW⟩ := lorentz_aux n1 n2 n0 pos f1 f2 f3
  rw [g1, g2, g0]
  linear_combination C₃ / 2 * hU + A₃ / 2 * hW - B₃ * hV

/-- Triangles with given sides, and points on one side, in the hyperbolic plane. -/
theorem exists_triangle {c X Y : ℝ} (hc : 0 < c) (hX : 0 ≤ X) (hY : 0 ≤ Y) (h1 : c ≤ X + Y)
    (h2 : X ≤ c + Y) (h3 : Y ≤ c + X) : ∃ x y z : ℍ, dist x y = c ∧ dist x z = X ∧ dist y z = Y ∧
      ∀ a ∈ Set.Icc 0 c, ∃ p : ℍ, dist x p = a ∧ dist p y = c - a := by
  have pt : ∀ r s : ℝ, 0 < s → ∃ z : ℍ, z.re = r ∧ z.im = s := fun r s h =>
    ⟨UpperHalfPlane.mk ⟨r, s⟩ h, rfl, rfl⟩
  have inj : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.cosh u = Real.cosh v → u = v := by
    intro u v hu hv e
    have k1 := Real.cosh_le_cosh.1 e.le
    have k2 := Real.cosh_le_cosh.1 e.ge
    rw [abs_of_nonneg hu, abs_of_nonneg hv] at k1 k2
    exact le_antisymm k1 k2
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp c := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp X := ⟨_, rfl⟩
  have E1 : 1 < E := by rw [hE]; exact Real.one_lt_exp_iff.2 hc
  have E0 : 0 < E := by linarith
  have G0 : 0 < G := by rw [hG]; exact Real.exp_pos X
  -- the three relations between the hyperbolic cosines
  have i1 : G ^ 2 + E ^ 2 ≤ 2 * G * E * Real.cosh Y := by
    have k : Real.cosh (X - c) ≤ Real.cosh Y := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hY, abs_le]
      constructor <;> linarith
    have e : Real.cosh (X - c) = (G / E + E / G) / 2 := by
      rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, ← hE, ← hG]
    rw [e] at k
    have m := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2 * G * E)
    have l : 2 * G * E * ((G / E + E / G) / 2) = G ^ 2 + E ^ 2 := by
      field_simp
    linarith
  have i2 : 2 * G * E * Real.cosh Y ≤ G ^ 2 * E ^ 2 + 1 := by
    have k : Real.cosh Y ≤ Real.cosh (X + c) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hY, abs_of_nonneg (by linarith)]
      linarith
    have e : Real.cosh (X + c) = (G * E + (G * E)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_add, ← hE, ← hG]
    rw [e] at k
    have m := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2 * G * E)
    have l : 2 * G * E * ((G * E + (G * E)⁻¹) / 2) = G ^ 2 * E ^ 2 + 1 := by
      field_simp
    linarith
  have i3 : 2 * G * Real.cosh X = G ^ 2 + 1 := by
    rw [Real.cosh_eq, Real.exp_neg, ← hG]
    field_simp
  obtain ⟨D, hD⟩ : ∃ D, D = E * Real.cosh Y - Real.cosh X := ⟨_, rfl⟩
  have D1 : E ^ 2 - 1 ≤ 2 * G * D := by
    rw [hD]
    linarith
  have D2 : 2 * D ≤ G * (E ^ 2 - 1) := by
    have : G * (2 * D) ≤ G * (G * (E ^ 2 - 1)) := by
      rw [hD]
      nlinarith
    exact le_of_mul_le_mul_left this G0
  have E2 : 0 < E ^ 2 - 1 := by nlinarith
  have D0 : 0 < D := by
    by_contra hneg
    have : 2 * G * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hneg)
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (E ^ 2 - 1) / (2 * D) := ⟨_, rfl⟩
  have sD : 2 * s * D = E ^ 2 - 1 := by
    rw [hs]
    field_simp
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s ≤ G := by
    rw [hs, div_le_iff₀ (by positivity)]
    linarith
  have s2 : 1 ≤ s * G := by
    rw [hs, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have r0 : 0 ≤ 2 * s * Real.cosh X - 1 - s ^ 2 := by
    have : 0 ≤ G * (2 * s * Real.cosh X - 1 - s ^ 2) := by
      have k := mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s2)
      nlinarith
    exact nonneg_of_mul_nonneg_right this G0
  obtain ⟨x, xr, xi⟩ := pt 0 1 one_pos
  obtain ⟨y, yr, yi⟩ := pt 0 E E0
  obtain ⟨z, zr, zi⟩ := pt (√(2 * s * Real.cosh X - 1 - s ^ 2)) s s0
  have sq := Real.sq_sqrt r0
  refine ⟨x, y, z, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [dist_of_re_eq (xr.trans yr.symm), xi, yi, Real.log_one, hE, Real.log_exp, dist_zero_left,
      Real.norm_of_nonneg hc.le]
  · refine inj _ _ dist_nonneg hX ?_
    rw [cosh_dist', xr, xi, zr, zi, div_eq_iff (by positivity)]
    linear_combination sq
  · refine inj _ _ dist_nonneg hY ?_
    rw [cosh_dist', yr, yi, zr, zi, div_eq_iff (by positivity)]
    rw [hD] at sD
    linear_combination sq - sD
  · obtain ⟨p, pr, pi⟩ := pt 0 (Real.exp a) (Real.exp_pos a)
    refine ⟨p, ?_, ?_⟩
    · rw [dist_of_re_eq (xr.trans pr.symm), xi, pi, Real.log_one, Real.log_exp, dist_zero_left,
        Real.norm_of_nonneg ha.1]
    · rw [dist_of_re_eq (pr.trans yr.symm), pi, yi, hE, Real.log_exp, Real.log_exp, Real.dist_eq,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ha.2)]

/-- A CAT(-1) space satisfies the inequality of Stewart. -/
theorem IsHyperbolic.of_isCAT {X : Type*} [MetricSpace X] (h : IsCAT ℍ X) : IsHyperbolic X where
  geodesic := h.geodesic
  stewart x y p z hp := by
    have hp' : dist x p + dist p y = dist x y := hp
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with hd | hd
    · have e1 : dist x p = 0 := by
        linarith [dist_nonneg (x := x) (y := p), dist_nonneg (x := p) (y := y)]
      have e2 : dist p y = 0 := by linarith
      rw [← hd, e1, e2, Real.sinh_zero]
      linarith
    · have t1 : dist x y ≤ dist x z + dist y z := dist_triangle_right x y z
      have t2 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
      have t3 : dist y z ≤ dist x y + dist x z := dist_triangle_left y z x
      obtain ⟨x', y', z', e1, e2, e3, H⟩ :=
        exists_triangle hd (dist_nonneg : 0 ≤ dist x z) (dist_nonneg : 0 ≤ dist y z) t1 t2 t3
      obtain ⟨p', e4, e5⟩ := H (dist x p) ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
      have e5' : dist p' y' = dist p y := by linarith
      have k : dist p z ≤ dist p' z' := h.thin x y z p z x' y' z' p' z' hp
        (by unfold Between; rw [dist_self, add_zero]) e1 e3 e2 e4 e5' e2
        (by rw [dist_self, dist_self])
      have b : Between x' p' y' := by
        unfold Between
        rw [e4, e5', e1, hp']
      have s := stewart_upperHalfPlane x' y' p' z' b
      rw [e1, e2, e3, e4, e5'] at s
      rw [s]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sinh_nonneg_iff.2 hd.le)
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
      exact k

/-- **CAT(-1) without comparison triangles.** -/
theorem isCAT_iff {X : Type*} [MetricSpace X] : IsCAT ℍ X ↔ IsHyperbolic X :=
  ⟨IsHyperbolic.of_isCAT, fun h => h.isCAT fun x y p z hp => (stewart_upperHalfPlane x y p z hp).le⟩

/-! ### The Euclidean plane -/

/-- `cosh √u` is a convex function of `u`. -/
theorem cosh_le_of_sq_eq {X s t l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (h : X ^ 2 = l * s ^ 2 + (1 - l) * t ^ 2) :
    Real.cosh X ≤ l * Real.cosh s + (1 - l) * Real.cosh t := by
  refine hasSum_le (fun n => ?_) (Real.hasSum_cosh X)
    (((Real.hasSum_cosh s).mul_left l).add ((Real.hasSum_cosh t).mul_left (1 - l)))
  have k := (convexOn_pow n).2 (sq_nonneg s : s ^ 2 ∈ Set.Ici (0 : ℝ))
    (sq_nonneg t : t ^ 2 ∈ Set.Ici (0 : ℝ)) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul] at k
  rw [← h, ← pow_mul, ← pow_mul, ← pow_mul] at k
  calc X ^ (2 * n) / ((2 * n).factorial : ℝ)
      ≤ (l * s ^ (2 * n) + (1 - l) * t ^ (2 * n)) / ((2 * n).factorial : ℝ) :=
        div_le_div_of_nonneg_right k (Nat.cast_nonneg _)
    _ = l * (s ^ (2 * n) / ((2 * n).factorial : ℝ)) +
        (1 - l) * (t ^ (2 * n) / ((2 * n).factorial : ℝ)) := by ring

/-- Lengths in a Euclidean triangle satisfy the opposite of the hyperbolic inequality. -/
theorem flat_stewart {a b X Y E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (st : b * X ^ 2 + a * Y ^ 2 = (a + b) * (E ^ 2 + a * b)) (t1 : X ≤ E + a) (t2 : E ≤ X + a)
    (t3 : a ≤ X + E) :
    Real.sinh b * Real.cosh X + Real.sinh a * Real.cosh Y ≤ Real.cosh E * Real.sinh (a + b) := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · have : X = E := by linarith
    rw [this, Real.sinh_zero, zero_add]
    linarith
  rcases eq_or_lt_of_le hE with rfl | hE
  · have e1 : X = a := by linarith
    have e2 : Y = b := by
      have k : a * (Y ^ 2 - b ^ 2) = 0 := by
        rw [e1] at st
        linear_combination st
      have k2 := (mul_eq_zero.1 k).resolve_left ha.ne'
      exact (pow_left_inj₀ hY hb two_ne_zero).1 (by linarith)
    rw [e1, e2, Real.cosh_zero, Real.sinh_add]
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (X ^ 2 - (E - a) ^ 2) / (4 * a * E) := ⟨_, rfl⟩
  have l' : 4 * a * E * l = X ^ 2 - (E - a) ^ 2 := by
    rw [hl]
    field_simp
  have l0 : 0 ≤ l := by
    rw [hl]
    refine div_nonneg ?_ (by positivity)
    nlinarith
  have l1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    nlinarith
  have q1 : X ^ 2 = l * (E + a) ^ 2 + (1 - l) * (E - a) ^ 2 := by linear_combination -l'
  have q2 : Y ^ 2 = l * (E - b) ^ 2 + (1 - l) * (E + b) ^ 2 := by
    have k : a * (Y ^ 2 - (l * (E - b) ^ 2 + (1 - l) * (E + b) ^ 2)) = 0 := by
      linear_combination st + b * l'
    linarith [(mul_eq_zero.1 k).resolve_left ha.ne']
  have k1 := mul_le_mul_of_nonneg_left (cosh_le_of_sq_eq l0 l1 q1) (Real.sinh_nonneg_iff.2 hb)
  have k2 := mul_le_mul_of_nonneg_left (cosh_le_of_sq_eq l0 l1 q2) (Real.sinh_nonneg_iff.2 ha.le)
  refine (add_le_add k1 k2).trans_eq ?_
  rw [Real.cosh_add, Real.cosh_sub, Real.cosh_sub, Real.cosh_add, Real.sinh_add]
  ring

/-- The equality of Stewart in a Euclidean space. -/
theorem stewart_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y p z : V)
    (h : Between x p y) : dist p y * dist x z ^ 2 + dist x p * dist y z ^ 2 =
      (dist x p + dist p y) * (dist p z ^ 2 + dist x p * dist p y) := by
  obtain ⟨u, hu⟩ : ∃ u, u = p - x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y - p := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = p - z := ⟨_, rfl⟩
  have n1 : dist x p = ‖u‖ := by rw [dist_comm, dist_eq_norm, hu]
  have n2 : dist p y = ‖v‖ := by rw [dist_comm, dist_eq_norm, hv]
  have n3 : dist x y = ‖u + v‖ := by
    rw [dist_comm, dist_eq_norm, hu, hv]
    congr 1
    abel
  have n4 : dist p z = ‖w‖ := by rw [dist_eq_norm, hw]
  have n5 : dist x z = ‖w - u‖ := by
    rw [dist_eq_norm, hu, hw]
    congr 1
    abel
  have n6 : dist y z = ‖w + v‖ := by
    rw [dist_eq_norm, hv, hw]
    congr 1
    abel
  have h' : ‖u + v‖ = ‖u‖ + ‖v‖ := by
    rw [← n1, ← n2, ← n3]
    exact h.symm
  have r : ‖u‖ • v = ‖v‖ • u := sameRay_iff_norm_smul_eq.1 (sameRay_iff_norm_add.2 h')
  have i := congrArg (fun t => (inner ℝ w t : ℝ)) r
  simp only [real_inner_smul_right] at i
  rw [n1, n2, n4, n5, n6, norm_sub_sq_real, norm_add_sq_real]
  linear_combination 2 * i

/-- PART 1a: a CAT(-1) space is CAT(0). -/
theorem catMinusOneIsCATZero : CATMinusOneIsCATZero := by
  intro X _ h
  refine (IsHyperbolic.of_isCAT h).isCAT fun x y p z hp => ?_
  have hp' : dist x p + dist p y = dist x y := hp
  rw [← hp']
  refine flat_stewart dist_nonneg dist_nonneg dist_nonneg dist_nonneg (stewart_eq x y p z hp)
    ?_ ?_ ?_
  · rw [add_comm]
    exact dist_triangle x p z
  · rw [add_comm]
    exact dist_triangle_left p z x
  · exact dist_triangle_right x p z

end SmoothCAT
