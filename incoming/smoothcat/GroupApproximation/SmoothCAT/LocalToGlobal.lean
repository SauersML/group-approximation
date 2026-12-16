import GroupApproximation.SmoothCAT.Hadamard

/-!
# From local to global in curvature -1

Let `X` be a Hadamard space (curvature at most `0`, so geodesics are unique) in which every small
triangle satisfies the inequality of Stewart of curvature `-1`. Then all triangles do
(`stewart_of_local`). This is the argument of Alexandrov (Bridson and Haefliger, II.4.9 to II.4.12):

* `cang a b c` is the angle between the sides `a` and `b` in a hyperbolic triangle with the sides `a`,
  `b`, `c`; `ang ρ p x y` is the infimum of these angles for points close to `p` on the segments from
  `p` to `x` and to `y`;
* angles satisfy the triangle inequality (`LocHyp.ang_triangle`), and the two angles on both sides of a
  point inside a segment add up to at least `π`;
* a triangle is good at a vertex if its angle is at most the comparison angle. Two good triangles with
  a common side can be glued along it (`LocHyp.glue`);
* small triangles are good, and bisecting twice shows that triangles with sides at most `8 / 7 * l` are
  good if those with sides at most `l` are.
-/

open Set

namespace SmoothCAT

/-! ### Hyperbolic trigonometry -/

/-- The angle between the sides `a` and `b` in the hyperbolic triangle with the sides `a`, `b`, `c`. -/
noncomputable def cang (a b c : ℝ) : ℝ :=
  Real.arccos ((Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b))

theorem cang_nonneg (a b c : ℝ) : 0 ≤ cang a b c := Real.arccos_nonneg _

theorem cang_le_pi (a b c : ℝ) : cang a b c ≤ Real.pi := Real.arccos_le_pi _

theorem cang_comm (a b c : ℝ) : cang a b c = cang b a c := by
  rw [cang, cang, mul_comm (Real.cosh a), mul_comm (Real.sinh a)]

/-- The law of cosines. -/
theorem cos_cang {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (h1 : c ≤ a + b)
    (h2 : a ≤ b + c) (h3 : b ≤ a + c) : Real.cosh c =
      Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos (cang a b c) := by
  have s := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  have k1 : Real.cosh c ≤ Real.cosh (a + b) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hc, abs_of_nonneg (by linarith)]
    exact h1
  have k2 : Real.cosh (a - b) ≤ Real.cosh c := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hc, abs_le]
    constructor <;> linarith
  rw [Real.cosh_add] at k1
  rw [Real.cosh_sub] at k2
  have l1 : -1 ≤ (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := by
    rw [le_div_iff₀ s]
    linarith
  have l2 : (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) ≤ 1 := by
    rw [div_le_iff₀ s]
    linarith
  rw [cang, Real.cos_arccos l1 l2, mul_div_cancel₀ _ s.ne']
  ring

theorem cosh_le_of_cang_le {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (h1 : c ≤ a + b)
    (h2 : a ≤ b + c) (h3 : b ≤ a + c) (h : cang a b c ≤ γ) (hγ : γ ≤ Real.pi) :
    Real.cosh c ≤ Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ := by
  have s := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  have k := Real.cos_le_cos_of_nonneg_of_le_pi (cang_nonneg a b c) hγ h
  have k2 := mul_le_mul_of_nonneg_left k s.le
  linarith [cos_cang ha hb hc h1 h2 h3]

theorem le_cosh_of_le_cang {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (h1 : c ≤ a + b)
    (h2 : a ≤ b + c) (h3 : b ≤ a + c) (h : γ ≤ cang a b c) (hγ : 0 ≤ γ) :
    Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ ≤ Real.cosh c := by
  have s := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  have k := Real.cos_le_cos_of_nonneg_of_le_pi hγ (cang_le_pi a b c) h
  have k2 := mul_le_mul_of_nonneg_left k s.le
  linarith [cos_cang ha hb hc h1 h2 h3]

theorem cang_le_of_cosh_le {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ γ)
    (hγ : γ ≤ Real.pi) (h : Real.cosh c ≤
      Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ) : cang a b c ≤ γ := by
  have s := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  have k : Real.cos γ ≤
      (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := by
    rw [le_div_iff₀ s]
    linarith
  exact (Real.arccos_le_arccos k).trans_eq (Real.arccos_cos h0 hγ)

theorem le_cang_of_le_cosh {a b c γ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ γ)
    (hγ : γ ≤ Real.pi) (h : Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ ≤
      Real.cosh c) : γ ≤ cang a b c := by
  have s := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  have k : (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) ≤
      Real.cos γ := by
    rw [div_le_iff₀ s]
    linarith
  exact (Real.arccos_cos h0 hγ).symm.trans_le (Real.arccos_le_arccos k)

theorem cang_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : cang a b (a + b) = Real.pi := by
  have s := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  have e : Real.cosh a * Real.cosh b - Real.cosh (a + b) = -(Real.sinh a * Real.sinh b) := by
    rw [Real.cosh_add]
    ring
  rw [cang, e, neg_div, div_self s.ne', Real.arccos_neg_one]

/-- Two adjacent triangles whose common side is on the ray `κ`: the sum of the opposite sides. -/
theorem cosh_add_le {K a b κ c₁ c₂ : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (k1 : κ ^ 2 * (a ^ 2 + b ^ 2 + 2 * a * b * K) = 1) (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (e1 : Real.cosh c₁ ≤ κ * (b + a * K)) (e2 : Real.cosh c₂ ≤ κ * (a + b * K)) :
    Real.cosh (c₁ + c₂) ≤ K := by
  have K0 : 0 < K := by linarith
  obtain ⟨w, w0, hw⟩ : ∃ w, 0 ≤ w ∧ w ^ 2 = K ^ 2 - 1 :=
    ⟨√(K ^ 2 - 1), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith)⟩
  have p1 : 0 ≤ κ * a * w := mul_nonneg (mul_pos hκ ha).le w0
  have p2 : 0 ≤ κ * b * w := mul_nonneg (mul_pos hκ hb).le w0
  have s1 : Real.sinh c₁ ≤ κ * a * w := by
    refine (sq_le_sq₀ (Real.sinh_nonneg_iff.2 h1) p1).1 ?_
    have k := pow_le_pow_left₀ (Real.cosh_pos c₁).le e1 2
    have e : (κ * (b + a * K)) ^ 2 - 1 = (κ * a * w) ^ 2 := by
      linear_combination k1 - κ ^ 2 * a ^ 2 * hw
    linarith [Real.cosh_sq c₁]
  have s2 : Real.sinh c₂ ≤ κ * b * w := by
    refine (sq_le_sq₀ (Real.sinh_nonneg_iff.2 h2) p2).1 ?_
    have k := pow_le_pow_left₀ (Real.cosh_pos c₂).le e2 2
    have e : (κ * (a + b * K)) ^ 2 - 1 = (κ * b * w) ^ 2 := by
      linear_combination k1 - κ ^ 2 * b ^ 2 * hw
    linarith [Real.cosh_sq c₂]
  have q1 := mul_le_mul e1 e2 (Real.cosh_pos c₂).le
    (mul_nonneg hκ.le (add_nonneg hb.le (mul_pos ha K0).le))
  have q2 := mul_le_mul s1 s2 (Real.sinh_nonneg_iff.2 h2) p1
  have e : κ * (b + a * K) * (κ * (a + b * K)) + κ * a * w * (κ * b * w) = K := by
    linear_combination K * k1 + κ ^ 2 * a * b * hw
  rw [Real.cosh_add]
  linarith

/-- In the hyperbolic plane two rays with the angle `α + β < π` and a ray between them: the segment
between the points at distance `s` on the outer rays crosses the ray in the middle at a distance
`u ≤ s`. -/
theorem exists_ray {s α β : ℝ} (hs : 0 < s) (hα : 0 < α) (hβ : 0 < β) (h : α + β < Real.pi) :
    ∃ u, 0 < u ∧ u ≤ s ∧ ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ →
      Real.cosh c₁ ≤ Real.cosh s * Real.cosh u - Real.sinh s * Real.sinh u * Real.cos α →
      Real.cosh c₂ ≤ Real.cosh s * Real.cosh u - Real.sinh s * Real.sinh u * Real.cos β →
      Real.cosh (c₁ + c₂) ≤
        Real.cosh s * Real.cosh s - Real.sinh s * Real.sinh s * Real.cos (α + β) := by
  have a0 := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have b0 := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have g0 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α + β) h
  have S0 := Real.sinh_pos_iff.2 hs
  have C0 := Real.cosh_pos s
  have cle := Real.cos_le_one (α + β)
  have ra := Real.sin_sq_add_cos_sq α
  have rb := Real.sin_sq_add_cos_sq β
  have rS := Real.cosh_sq s
  have us : ∀ U, U ≤ Real.sinh s → Real.arsinh U ≤ s := fun U hU => by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact hU
  rw [Real.sin_add] at g0
  rw [Real.cos_add] at cle ⊢
  obtain ⟨a, ea⟩ : ∃ a, a = Real.sin α := ⟨_, rfl⟩
  obtain ⟨a', ea'⟩ : ∃ a', a' = Real.cos α := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = Real.sin β := ⟨_, rfl⟩
  obtain ⟨b', eb'⟩ : ∃ b', b' = Real.cos β := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S, S = Real.sinh s := ⟨_, rfl⟩
  obtain ⟨C, eC⟩ : ∃ C, C = Real.cosh s := ⟨_, rfl⟩
  rw [← ea, ← ea', ← eb, ← eb'] at g0 cle ⊢
  rw [← ea] at a0
  rw [← eb] at b0
  rw [← ea, ← ea'] at ra
  rw [← eb, ← eb'] at rb
  rw [← eS] at S0 us ⊢
  rw [← eC] at C0 ⊢
  rw [← eS, ← eC] at rS
  obtain ⟨K, eK⟩ : ∃ K, K = C * C - S * S * (a' * b' - a * b) := ⟨_, rfl⟩
  rw [← eK]
  have K1 : 1 ≤ K := by
    have := mul_nonneg (mul_self_nonneg S) (sub_nonneg.2 cle)
    rw [eK]
    linarith
  have K2 : a' * b' - a * b ≤ K := cle.trans K1
  have K0 : 0 < K := by linarith
  have ab := mul_pos a0 b0
  have N0 : 0 < a ^ 2 + b ^ 2 + 2 * a * b * K := by positivity
  obtain ⟨κ, k0, k1⟩ : ∃ κ, 0 < κ ∧ κ ^ 2 * (a ^ 2 + b ^ 2 + 2 * a * b * K) = 1 :=
    ⟨√((a ^ 2 + b ^ 2 + 2 * a * b * K)⁻¹), Real.sqrt_pos.2 (inv_pos.2 N0), by
      rw [Real.sq_sqrt (inv_pos.2 N0).le, inv_mul_cancel₀ N0.ne']⟩
  obtain ⟨g, eg⟩ : ∃ g, g = a * b' + a' * b := ⟨_, rfl⟩
  rw [← eg] at g0
  have U0 : 0 < κ * S * g := mul_pos (mul_pos k0 S0) g0
  have V0 : 0 < κ * (a + b) * C := mul_pos (mul_pos k0 (add_pos a0 b0)) C0
  have UV : 1 + (κ * S * g) ^ 2 = (κ * (a + b) * C) ^ 2 := by
    rw [eg]
    linear_combination -(κ ^ 2) * ((a ^ 2 + b ^ 2) * rS - S ^ 2 * a ^ 2 * rb - S ^ 2 * b ^ 2 * ra) +
      2 * a * b * κ ^ 2 * eK - k1
  have g1 : κ * g ≤ 1 := by
    have e : 1 - (κ * g) ^ 2 = κ ^ 2 * (2 * (a * b) * (K - (a' * b' - a * b))) := by
      rw [eg]
      linear_combination -k1 - κ ^ 2 * a ^ 2 * rb - κ ^ 2 * b ^ 2 * ra
    have p : 0 ≤ κ ^ 2 * (2 * (a * b) * (K - (a' * b' - a * b))) :=
      mul_nonneg (sq_nonneg κ) (mul_nonneg (by linarith) (sub_nonneg.2 K2))
    refine (sq_le_sq₀ (mul_pos k0 g0).le zero_le_one).1 ?_
    rw [one_pow]
    linarith
  refine ⟨Real.arsinh (κ * S * g), Real.arsinh_pos_iff.2 U0, us _ ?_, fun c₁ c₂ h1 h2 h3 h4 => ?_⟩
  · have := mul_le_mul_of_nonneg_right g1 S0.le
    linarith
  · rw [Real.sinh_arsinh, Real.cosh_arsinh, UV, Real.sqrt_sq V0.le] at h3 h4
    refine cosh_add_le K1 a0 b0 k0 k1 h1 h2 (h3.trans_eq ?_) (h4.trans_eq ?_)
    · rw [eg]
      linear_combination κ * (b * rS - b * S ^ 2 * ra) - κ * a * eK
    · rw [eg]
      linear_combination κ * (a * rS - a * S ^ 2 * rb) - κ * b * eK

/-- The two inequalities at the end `r` of the common side of two adjacent triangles. -/
theorem star_of_angles {a₁ a₂ b c₁ c₂ ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ b)
    (hρ₁ : ρ₁ ≤ Real.pi) (hρ₂ : ρ₂ ≤ Real.pi) (hρ : Real.pi ≤ ρ₁ + ρ₂)
    (e1 : Real.cosh b * Real.cosh a₁ - Real.sinh b * Real.sinh a₁ * Real.cos ρ₁ ≤ Real.cosh c₁)
    (e2 : Real.cosh b * Real.cosh a₂ - Real.sinh b * Real.sinh a₂ * Real.cos ρ₂ ≤ Real.cosh c₂) :
    Real.cosh b * Real.sinh (a₁ + a₂) ≤
      Real.sinh a₂ * Real.cosh c₁ + Real.sinh a₁ * Real.cosh c₂ := by
  have k : Real.cos ρ₂ ≤ -Real.cos ρ₁ := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hρ₂ (by linarith)
  have s1 := Real.sinh_nonneg_iff.2 h1
  have s2 := Real.sinh_nonneg_iff.2 h2
  have s3 := Real.sinh_nonneg_iff.2 h3
  have m1 := mul_le_mul_of_nonneg_left e1 s2
  have m2 := mul_le_mul_of_nonneg_left e2 s1
  have m3 := mul_nonneg (mul_nonneg (mul_nonneg s3 s1) s2)
    (by linarith : 0 ≤ -(Real.cos ρ₁ + Real.cos ρ₂))
  rw [Real.sinh_add]
  linarith

/-- Gluing two triangles: the angle at an end of the divided side. -/
theorem side_of_star {a₁ a₂ b c₁ c₂ γ : ℝ} (h1 : 0 < a₁) (h2 : 0 ≤ a₂)
    (H : Real.cosh b * Real.sinh (a₁ + a₂) ≤
      Real.sinh a₂ * Real.cosh c₁ + Real.sinh a₁ * Real.cosh c₂)
    (e : Real.cosh a₁ * Real.cosh c₁ - Real.sinh a₁ * Real.sinh c₁ * Real.cos γ ≤ Real.cosh b) :
    Real.cosh (a₁ + a₂) * Real.cosh c₁ - Real.sinh (a₁ + a₂) * Real.sinh c₁ * Real.cos γ ≤
      Real.cosh c₂ := by
  have s1 := Real.sinh_pos_iff.2 h1
  have sA : 0 ≤ Real.sinh (a₁ + a₂) := Real.sinh_nonneg_iff.2 (by linarith)
  have id : Real.sinh (a₁ + a₂) * Real.cosh a₁ - Real.sinh a₂ =
      Real.cosh (a₁ + a₂) * Real.sinh a₁ := by
    rw [Real.sinh_add, Real.cosh_add]
    linear_combination Real.sinh a₂ * Real.cosh_sq a₁
  have m := mul_le_mul_of_nonneg_left e sA
  refine le_of_mul_le_mul_left ?_ s1
  have e2 : Real.sinh a₁ * (Real.cosh (a₁ + a₂) * Real.cosh c₁ -
      Real.sinh (a₁ + a₂) * Real.sinh c₁ * Real.cos γ) =
      Real.sinh (a₁ + a₂) * (Real.cosh a₁ * Real.cosh c₁ -
        Real.sinh a₁ * Real.sinh c₁ * Real.cos γ) - Real.sinh a₂ * Real.cosh c₁ := by
    linear_combination (-Real.cosh c₁) * id
  linarith

theorem cross_nonneg {A₁ A₂ X₁ X₂ Y₁ Y₂ : ℝ} (h1 : A₁ ^ 2 = X₁ ^ 2 + Y₁ ^ 2)
    (h2 : A₂ ^ 2 = X₂ ^ 2 + Y₂ ^ 2) (a1 : 0 < A₁) (a2 : 0 < A₂) (y1 : 0 ≤ Y₁) (y2 : 0 ≤ Y₂)
    (hi : 0 ≤ A₂ * X₁ + A₁ * X₂) : 0 ≤ Y₁ * X₂ + Y₂ * X₁ := by
  have main : ∀ {A₁ A₂ X₁ X₂ Y₁ Y₂ : ℝ}, A₁ ^ 2 = X₁ ^ 2 + Y₁ ^ 2 → A₂ ^ 2 = X₂ ^ 2 + Y₂ ^ 2 →
      0 < A₁ → 0 < A₂ → 0 ≤ Y₁ → 0 ≤ Y₂ → 0 ≤ A₂ * X₁ + A₁ * X₂ → X₁ < 0 →
      0 ≤ Y₁ * X₂ + Y₂ * X₁ := by
    intro A₁ A₂ X₁ X₂ Y₁ Y₂ h1 h2 a1 a2 y1 y2 hi hx
    have p1 : 0 ≤ A₂ * -X₁ := mul_nonneg a2.le (by linarith)
    have p2 : A₂ * -X₁ ≤ A₁ * X₂ := by linarith
    have x2 : 0 ≤ X₂ := by
      by_contra hn
      rw [not_le] at hn
      linarith [mul_neg_of_pos_of_neg a1 hn]
    have q := pow_le_pow_left₀ p1 p2 2
    have q2 : (Y₂ * -X₁) ^ 2 ≤ (Y₁ * X₂) ^ 2 := by
      have e1 : (A₂ * -X₁) ^ 2 = (X₂ ^ 2 + Y₂ ^ 2) * X₁ ^ 2 := by
        rw [← h2]
        ring
      have e2 : (A₁ * X₂) ^ 2 = (X₁ ^ 2 + Y₁ ^ 2) * X₂ ^ 2 := by
        rw [← h1]
        ring
      rw [e1, e2] at q
      linarith
    have q3 := (sq_le_sq₀ (mul_nonneg y2 (by linarith)) (mul_nonneg y1 x2)).1 q2
    linarith
  rcases lt_or_ge X₁ 0 with x1 | x1
  · exact main h1 h2 a1 a2 y1 y2 hi x1
  rcases lt_or_ge X₂ 0 with x2 | x2
  · have k := main h2 h1 a2 a1 y2 y1 (by linarith) x2
    linarith
  · exact add_nonneg (mul_nonneg y1 x2) (mul_nonneg y2 x1)

/-- Gluing two triangles: the angle at the common vertex opposite to the divided side. -/
theorem apex_of_star {a₁ a₂ b c₁ c₂ β₁ β₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb : 0 < b)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (l1 : 0 ≤ β₁) (l2 : 0 ≤ β₂) (u1 : β₁ ≤ Real.pi)
    (u2 : β₂ ≤ Real.pi)
    (e1 : Real.cosh a₁ =
      Real.cosh c₁ * Real.cosh b - Real.sinh c₁ * Real.sinh b * Real.cos β₁)
    (e2 : Real.cosh a₂ =
      Real.cosh c₂ * Real.cosh b - Real.sinh c₂ * Real.sinh b * Real.cos β₂)
    (H : Real.cosh b * Real.sinh (a₁ + a₂) ≤
      Real.sinh a₂ * Real.cosh c₁ + Real.sinh a₁ * Real.cosh c₂) :
    β₁ + β₂ ≤ Real.pi ∧
      Real.cosh c₁ * Real.cosh c₂ - Real.sinh c₁ * Real.sinh c₂ * Real.cos (β₁ + β₂) ≤
        Real.cosh (a₁ + a₂) := by
  have rB := Real.cosh_sq b
  have r1 := Real.cosh_sq c₁
  have r2 := Real.cosh_sq c₂
  have w1 := Real.cosh_sq a₁
  have w2 := Real.cosh_sq a₂
  have A1 := Real.sinh_pos_iff.2 ha₁
  have A2 := Real.sinh_pos_iff.2 ha₂
  have S0 := Real.sinh_pos_iff.2 hb
  have S1 := Real.sinh_pos_iff.2 hc₁
  have S2 := Real.sinh_pos_iff.2 hc₂
  have B0 := Real.cosh_pos b
  have C1 := Real.cosh_pos c₁
  have C2 := Real.cosh_pos c₂
  have t1 := Real.sin_sq_add_cos_sq β₁
  have t2 := Real.sin_sq_add_cos_sq β₂
  have y1 := Real.sin_nonneg_of_nonneg_of_le_pi l1 u1
  have y2 := Real.sin_nonneg_of_nonneg_of_le_pi l2 u2
  rw [Real.sinh_add] at H
  obtain ⟨X₁, eX₁⟩ : ∃ X, X = Real.cosh b * Real.sinh c₁ * Real.cos β₁ -
      Real.sinh b * Real.cosh c₁ := ⟨_, rfl⟩
  obtain ⟨X₂, eX₂⟩ : ∃ X, X = Real.cosh b * Real.sinh c₂ * Real.cos β₂ -
      Real.sinh b * Real.cosh c₂ := ⟨_, rfl⟩
  obtain ⟨Y₁, eY₁⟩ : ∃ Y, Y = Real.sinh c₁ * Real.sin β₁ := ⟨_, rfl⟩
  obtain ⟨Y₂, eY₂⟩ : ∃ Y, Y = Real.sinh c₂ * Real.sin β₂ := ⟨_, rfl⟩
  have Y1 : 0 ≤ Y₁ := by
    rw [eY₁]
    exact mul_nonneg S1.le y1
  have Y2 : 0 ≤ Y₂ := by
    rw [eY₂]
    exact mul_nonneg S2.le y2
  have n1 : Real.sinh a₁ ^ 2 = X₁ ^ 2 + Y₁ ^ 2 := by
    rw [e1] at w1
    rw [eX₁, eY₁]
    linear_combination -w1 + (Real.cosh c₁ ^ 2 - Real.sinh c₁ ^ 2 * Real.cos β₁ ^ 2) * rB + r1 -
      Real.sinh c₁ ^ 2 * t1
  have n2 : Real.sinh a₂ ^ 2 = X₂ ^ 2 + Y₂ ^ 2 := by
    rw [e2] at w2
    rw [eX₂, eY₂]
    linear_combination -w2 + (Real.cosh c₂ ^ 2 - Real.sinh c₂ ^ 2 * Real.cos β₂ ^ 2) * rB + r2 -
      Real.sinh c₂ ^ 2 * t2
  have hi : 0 ≤ Real.sinh a₂ * X₁ + Real.sinh a₁ * X₂ := by
    have e : Real.sinh b * (Real.sinh a₂ * X₁ + Real.sinh a₁ * X₂) =
        Real.sinh a₂ * (Real.cosh c₁ - Real.cosh b * Real.cosh a₁) +
          Real.sinh a₁ * (Real.cosh c₂ - Real.cosh b * Real.cosh a₂) := by
      rw [e1, e2, eX₁, eX₂]
      linear_combination (Real.sinh a₂ * Real.cosh c₁ + Real.sinh a₁ * Real.cosh c₂) * rB
    have k : 0 ≤ Real.sinh b * (Real.sinh a₂ * X₁ + Real.sinh a₁ * X₂) := by
      rw [e]
      linarith
    exact nonneg_of_mul_nonneg_right k S0
  have cr := cross_nonneg n1 n2 A1 A2 Y1 Y2 hi
  refine ⟨?_, ?_⟩
  · by_contra hn
    rw [not_le] at hn
    have sn : Real.sin (β₁ + β₂) ≤ 0 := by
      have k := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ β₁ + β₂ - Real.pi)
        (by linarith)
      rw [Real.sin_sub_pi] at k
      linarith
    rw [Real.sin_add] at sn
    have k1 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg B0.le S1.le) S2.le) sn
    have e : Real.cosh b * Real.sinh c₁ * Real.sinh c₂ *
        (Real.sin β₁ * Real.cos β₂ + Real.cos β₁ * Real.sin β₂) =
        Y₁ * X₂ + Y₂ * X₁ + Real.sinh b * (Y₁ * Real.cosh c₂ + Y₂ * Real.cosh c₁) := by
      rw [eX₁, eX₂, eY₁, eY₂]
      ring
    have z1 : 0 ≤ Y₁ * Real.cosh c₂ := mul_nonneg Y1 C2.le
    have z2 : 0 ≤ Y₂ * Real.cosh c₁ := mul_nonneg Y2 C1.le
    have z3 : Real.sinh b * (Y₁ * Real.cosh c₂ + Y₂ * Real.cosh c₁) ≤ 0 := by linarith
    have z4 : Y₁ * Real.cosh c₂ + Y₂ * Real.cosh c₁ ≤ 0 := by
      by_contra hz
      rw [not_le] at hz
      linarith [mul_pos S0 hz]
    have v1 : Real.sin β₁ = 0 := by
      have a : Y₁ * Real.cosh c₂ = 0 := by linarith
      have b := (mul_eq_zero.1 a).resolve_right C2.ne'
      rw [eY₁] at b
      exact (mul_eq_zero.1 b).resolve_left S1.ne'
    have v2 : Real.sin β₂ = 0 := by
      have a : Y₂ * Real.cosh c₁ = 0 := by linarith
      have b := (mul_eq_zero.1 a).resolve_right C1.ne'
      rw [eY₂] at b
      exact (mul_eq_zero.1 b).resolve_left S2.ne'
    have o1 : β₁ = Real.pi := by
      by_contra hne
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β₁) (lt_of_le_of_ne u1 hne)
      linarith
    have o2 : β₂ = Real.pi := by
      by_contra hne
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < β₂) (lt_of_le_of_ne u2 hne)
      linarith
    have x1 : X₁ < 0 := by
      rw [eX₁, o1, Real.cos_pi]
      linarith [mul_pos B0 S1, mul_pos S0 C1]
    have x2 : X₂ < 0 := by
      rw [eX₂, o2, Real.cos_pi]
      linarith [mul_pos B0 S2, mul_pos S0 C2]
    linarith [mul_neg_of_pos_of_neg A2 x1, mul_neg_of_pos_of_neg A1 x2]
  · have cs : Y₁ * Y₂ - X₁ * X₂ ≤ Real.sinh a₁ * Real.sinh a₂ := by
      by_contra hn
      rw [not_le] at hn
      have k := mul_self_lt_mul_self (mul_pos A1 A2).le hn
      have e : Real.sinh a₁ * Real.sinh a₂ * (Real.sinh a₁ * Real.sinh a₂) =
          (X₁ ^ 2 + Y₁ ^ 2) * (X₂ ^ 2 + Y₂ ^ 2) := by
        rw [← n1, ← n2]
        ring
      rw [e] at k
      linarith [sq_nonneg (X₁ * Y₂ + X₂ * Y₁)]
    have e : Real.cosh c₁ * Real.cosh c₂ - Real.sinh c₁ * Real.sinh c₂ *
        (Real.cos β₁ * Real.cos β₂ - Real.sin β₁ * Real.sin β₂) =
        Real.cosh a₁ * Real.cosh a₂ + (Y₁ * Y₂ - X₁ * X₂) := by
      rw [e1, e2, eX₁, eX₂, eY₁, eY₂]
      linear_combination (Real.sinh c₁ * Real.sinh c₂ * Real.cos β₁ * Real.cos β₂ -
        Real.cosh c₁ * Real.cosh c₂) * rB
    rw [Real.cos_add, Real.cosh_add, e]
    linarith

/-! ### Points on segments of a Hadamard space -/

variable {X : Type*} [MetricSpace X]

theorem Between.symm {x p y : X} (h : Between x p y) : Between y p x := by
  unfold Between at h ⊢
  rw [dist_comm y p, dist_comm p x, dist_comm y x]
  linarith

theorem between_right (p x : X) : Between p x x := by
  unfold Between
  rw [dist_self, add_zero]

theorem between_trans {p a b x : X} (h1 : Between p a b) (h2 : Between p b x) : Between p a x := by
  unfold Between at h1 h2 ⊢
  exact le_antisymm (by linarith [dist_triangle a b x]) (dist_triangle p a x)

namespace IsHadamard

theorem exists_on (h : IsHadamard X) (p x : X) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist p x) :
    ∃ m, Between p m x ∧ dist p m = s := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p x) with e | e
  · refine ⟨p, ?_, ?_⟩
    · unfold Between
      rw [dist_self, zero_add]
    · rw [dist_self]
      linarith
  · obtain ⟨m, m1, m2⟩ :=
      h.seg p x (s / dist p x) ⟨div_nonneg h0 e.le, (div_le_one e).2 h1⟩
    have k : s / dist p x * dist p x = s := div_mul_cancel₀ _ e.ne'
    rw [k] at m1
    refine ⟨m, ?_, m1⟩
    unfold Between
    rw [m1, m2, sub_mul, k]
    ring

theorem on_unique (h : IsHadamard X) {p x m m' : X} (h1 : Between p m x) (h2 : Between p m' x)
    (e : dist p m = dist p m') : m = m' := by
  unfold Between at h1 h2
  have n1 : 0 ≤ dist p m := dist_nonneg
  have n2 : 0 ≤ dist m x := dist_nonneg
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p x) with d | d
  · have a : dist p m = 0 := by linarith
    have b : dist p m' = 0 := by linarith
    exact (dist_eq_zero.1 a).symm.trans (dist_eq_zero.1 b)
  · obtain ⟨t, ht⟩ : ∃ t, t = dist p m / dist p x := ⟨_, rfl⟩
    have t1 : t * dist p x = dist p m := by rw [ht, div_mul_cancel₀ _ d.ne']
    have tm : t ∈ Icc (0 : ℝ) 1 := by
      rw [ht]
      exact ⟨div_nonneg n1 d.le, (div_le_one d).2 (by linarith)⟩
    have a1 : dist m x = (1 - t) * dist p x := by linarith
    have a2 : dist m' p = t * dist p x := by
      rw [dist_comm]
      linarith
    have a3 : dist m' x = (1 - t) * dist p x := by linarith
    have k := h.stewart p x m m' t tm t1.symm a1
    rw [a2, a3] at k
    have k2 : dist m' m ^ 2 ≤ 0 := k.trans_eq (by ring)
    have k3 : dist m' m = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm k2 (sq_nonneg _))
    exact (dist_eq_zero.1 k3).symm

/-- Two points on one segment: the nearer one lies on the segment to the farther one. -/
theorem between_order (h : IsHadamard X) {p m m' x : X} (h1 : Between p m x) (h2 : Between p m' x)
    (e : dist p m ≤ dist p m') : Between p m m' := by
  obtain ⟨n, n1, n2⟩ := h.exists_on p m' dist_nonneg e
  rwa [h.on_unique (between_trans n1 h2) h1 n2] at n1

theorem isGeodesicSpace (h : IsHadamard X) : IsGeodesicSpace X := by
  intro x y
  have ex : ∀ s : ℝ, ∃ m, s ∈ Icc 0 (dist x y) → Between x m y ∧ dist x m = s := fun s => by
    by_cases hs : s ∈ Icc 0 (dist x y)
    · obtain ⟨m, hm⟩ := h.exists_on x y hs.1 hs.2
      exact ⟨m, fun _ => hm⟩
    · exact ⟨x, fun k => absurd k hs⟩
  choose γ hγ using ex
  have d0 : 0 ≤ dist x y := dist_nonneg
  have key : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), s ≤ t →
      dist (γ s) (γ t) = t - s := by
    intro s hs t ht hst
    obtain ⟨a1, a2⟩ := hγ s hs
    obtain ⟨b1, b2⟩ := hγ t ht
    have k : dist x (γ s) + dist (γ s) (γ t) = dist x (γ t) :=
      h.between_order a1 b1 (by rw [a2, b2]; exact hst)
    linarith
  refine ⟨γ, ?_, ?_, fun s hs t ht => ?_⟩
  · exact (dist_eq_zero.1 (hγ 0 ⟨le_rfl, d0⟩).2).symm
  · obtain ⟨a1, a2⟩ := hγ (dist x y) ⟨d0, le_rfl⟩
    have a3 : dist x (γ (dist x y)) + dist (γ (dist x y)) y = dist x y := a1
    exact dist_eq_zero.1 (by linarith)
  · rcases le_total s t with l | l
    · rw [key s hs t ht l, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 l)]
    · rw [dist_comm, key t ht s hs l, abs_of_nonneg (sub_nonneg.2 l)]

end IsHadamard

/-! ### Angles -/

/-- A Hadamard space in which small triangles satisfy the inequality of Stewart in
curvature `-1`. -/
structure LocHyp (X : Type*) [MetricSpace X] (ρ : ℝ) : Prop where
  pos : 0 < ρ
  had : IsHadamard X
  stewart : ∀ x y p z : X, Between x p y → dist x y < 2 * ρ → dist x z < 2 * ρ →
    dist y z < 2 * ρ → Real.cosh (dist p z) * Real.sinh (dist x y) ≤
      Real.sinh (dist p y) * Real.cosh (dist x z) + Real.sinh (dist x p) * Real.cosh (dist y z)

/-- `x'` is a point near `p` on the segment from `p` to `x`, and not `p`. -/
def Near (ρ : ℝ) (p x x' : X) : Prop := Between p x' x ∧ x' ≠ p ∧ dist p x' < ρ

/-- The comparison angles at `p` for points near `p` on the segments to `x` and to `y`. -/
def angSet (ρ : ℝ) (p x y : X) : Set ℝ :=
  {α | ∃ x' y', Near ρ p x x' ∧ Near ρ p y y' ∧
    α = cang (dist p x') (dist p y') (dist x' y')}

/-- The angle at `p` between the segments to `x` and to `y`. -/
noncomputable def ang (ρ : ℝ) (p x y : X) : ℝ := sInf (angSet ρ p x y)

variable {ρ : ℝ} {p x y z x' y' : X}

theorem cang_pt (p x y : X) :
    cang (dist p x) (dist p y) (dist x y) = cang (dist p y) (dist p x) (dist y x) := by
  rw [cang_comm, dist_comm x y]

theorem angSet_bdd : BddBelow (angSet ρ p x y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x', y', -, -, rfl⟩
  exact cang_nonneg _ _ _

theorem ang_le (h1 : Near ρ p x x') (h2 : Near ρ p y y') :
    ang ρ p x y ≤ cang (dist p x') (dist p y') (dist x' y') :=
  csInf_le angSet_bdd ⟨x', y', h1, h2, rfl⟩

theorem ang_nonneg : 0 ≤ ang ρ p x y := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x', y', -, -, rfl⟩
  exact cang_nonneg _ _ _

theorem ang_le_pi : ang ρ p x y ≤ Real.pi := by
  rcases (angSet ρ p x y).eq_empty_or_nonempty with e | ⟨_, x', y', h1, h2, rfl⟩
  · rw [ang, e, Real.sInf_empty]
    exact Real.pi_pos.le
  · exact (ang_le h1 h2).trans (cang_le_pi _ _ _)

theorem ang_comm : ang ρ p x y = ang ρ p y x := by
  have e : ∀ x y : X, angSet ρ p x y ⊆ angSet ρ p y x := by
    rintro x y _ ⟨x', y', h1, h2, rfl⟩
    exact ⟨y', x', h2, h1, cang_pt p x' y'⟩
  rw [ang, ang, Set.Subset.antisymm (e x y) (e y x)]

namespace LocHyp

variable (H : LocHyp X ρ)

include H

/-- Comparison angles of small triangles decrease when a side is shortened. -/
theorem cang_mono (hx : Between p x' x) (n : x' ≠ p) (ny : y ≠ p) (dx : dist p x < ρ)
    (dy : dist p y < ρ) : cang (dist p x') (dist p y) (dist x' y) ≤
      cang (dist p x) (dist p y) (dist x y) := by
  have hx' : dist p x' + dist x' x = dist p x := hx
  have a0 : 0 < dist p x' := dist_pos.2 n.symm
  have b0 : 0 < dist p y := dist_pos.2 ny.symm
  have a1 : 0 < dist p x := by linarith [dist_nonneg (x := x') (y := x)]
  have k := H.stewart p x x' y hx (by linarith) (by linarith)
    (by linarith [dist_triangle_left x y p])
  have e : Real.sinh (dist x' x) = Real.sinh (dist p x) * Real.cosh (dist p x') -
      Real.cosh (dist p x) * Real.sinh (dist p x') := by
    rw [← Real.sinh_sub]
    exact congrArg Real.sinh (by linarith)
  rw [e] at k
  have s0 := Real.sinh_pos_iff.2 a0
  have s1 := Real.sinh_pos_iff.2 a1
  have sb := Real.sinh_pos_iff.2 b0
  have k2 := mul_le_mul_of_nonneg_left k sb.le
  unfold cang
  refine Real.arccos_le_arccos ?_
  rw [div_le_div_iff₀ (mul_pos s1 sb) (mul_pos s0 sb)]
  linarith

theorem shrink (h : Near ρ p x x') {s : ℝ} (h0 : 0 < s) (h1 : s ≤ dist p x') :
    ∃ x'', Near ρ p x x'' ∧ Between p x'' x' ∧ dist p x'' = s := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨m, m1, m2⟩ := H.had.exists_on p x' h0.le h1
  refine ⟨m, ⟨between_trans m1 a1, ?_, by linarith⟩, m1, m2⟩
  intro e
  rw [e, dist_self] at m2
  linarith

theorem exists_near (n : x ≠ p) : ∃ x', Near ρ p x x' := by
  have hρ := H.pos
  have d : 0 < dist p x := dist_pos.2 n.symm
  obtain ⟨m, m1, m2⟩ := H.had.exists_on p x (s := min (ρ / 2) (dist p x))
    (le_min (by linarith) d.le) (min_le_right _ _)
  refine ⟨m, m1, ?_, ?_⟩
  · intro e
    rw [e, dist_self] at m2
    linarith [lt_min (half_pos hρ) d]
  · rw [m2]
    exact (min_le_left _ _).trans_lt (by linarith)

theorem angSet_nonempty (nx : x ≠ p) (ny : y ≠ p) : (angSet ρ p x y).Nonempty := by
  obtain ⟨x', hx⟩ := H.exists_near nx
  obtain ⟨y', hy⟩ := H.exists_near ny
  exact ⟨_, x', y', hx, hy, rfl⟩

/-- The angle depends only on the beginning of the segments. -/
theorem ang_dir (h : Between p x' x) (n : x' ≠ p) (ny : y ≠ p) :
    ang ρ p x y = ang ρ p x' y := by
  have nx : x ≠ p := by
    intro e
    rw [e] at h
    have h' : dist p x' + dist x' p = dist p p := h
    rw [dist_self] at h'
    have k : dist x' p ≤ 0 := by linarith [dist_nonneg (x := p) (y := x')]
    exact n (dist_le_zero.1 k)
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf angSet_bdd (H.angSet_nonempty n ny) ?_
    rintro _ ⟨u, v, ⟨h1, h2, h3⟩, h4, rfl⟩
    exact ⟨u, v, ⟨between_trans h1 h, h2, h3⟩, h4, rfl⟩
  · refine le_csInf (H.angSet_nonempty nx ny) ?_
    rintro _ ⟨u, v, h1, h4, rfl⟩
    obtain ⟨s, s0, s1, s2⟩ : ∃ s, 0 < s ∧ s ≤ dist p u ∧ s ≤ dist p x' :=
      ⟨min (dist p u) (dist p x'), lt_min (dist_pos.2 h1.2.1.symm) (dist_pos.2 n.symm),
        min_le_left _ _, min_le_right _ _⟩
    obtain ⟨w, ⟨w1, w2, w3⟩, w4, w5⟩ := H.shrink h1 s0 s1
    have k : Between p w x' := H.had.between_order w1 h (by rw [w5]; exact s2)
    exact (ang_le ⟨k, w2, w3⟩ h4).trans (H.cang_mono w4 w2 h4.2.1 h1.2.2 h4.2.2)

/-- The angle at a point inside a segment is `π`. -/
theorem pi_le_ang (h : Between x p y) (nx : x ≠ p) (ny : y ≠ p) : Real.pi ≤ ang ρ p x y := by
  refine le_csInf (H.angSet_nonempty nx ny) ?_
  rintro _ ⟨u, v, ⟨h1, h2, -⟩, ⟨k1, k2, -⟩, rfl⟩
  have h' : dist x p + dist p y = dist x y := h
  have h1' : dist p u + dist u x = dist p x := h1
  have k1' : dist p v + dist v y = dist p y := k1
  have t := dist_triangle4 x u v y
  rw [dist_comm x u] at t
  rw [dist_comm x p] at h'
  have e : dist u v = dist p u + dist p v :=
    le_antisymm (dist_triangle_left u v p) (by linarith)
  rw [e, cang_add (dist_pos.2 h2.symm) (dist_pos.2 k2.symm)]

/-- The triangle inequality for angles. -/
theorem ang_triangle (nx : x ≠ p) (ny : y ≠ p) (nz : z ≠ p) :
    ang ρ p x z ≤ ang ρ p x y + ang ρ p y z := by
  have eps : ∀ a b : ℝ, (∀ ε : ℝ, 0 < ε → a ≤ b + ε) → a ≤ b := by
    intro a b h
    by_contra hn
    rw [not_le] at hn
    linarith [h ((a - b) / 2) (by linarith)]
  refine eps _ _ fun ε hε => ?_
  have e4 : 0 < ε / 4 := by linarith
  obtain ⟨_, ⟨x₁, y₁, hx₁, hy₁, rfl⟩, l1⟩ := exists_lt_of_csInf_lt (H.angSet_nonempty nx ny)
    (lt_add_of_pos_right (ang ρ p x y) e4)
  obtain ⟨_, ⟨y₂, z₂, hy₂, hz₂, rfl⟩, l2⟩ := exists_lt_of_csInf_lt (H.angSet_nonempty ny nz)
    (lt_add_of_pos_right (ang ρ p y z) e4)
  obtain ⟨α, eα⟩ : ∃ α, α = cang (dist p x₁) (dist p y₁) (dist x₁ y₁) + ε / 4 := ⟨_, rfl⟩
  obtain ⟨β, eβ⟩ : ∃ β, β = cang (dist p y₂) (dist p z₂) (dist y₂ z₂) + ε / 4 := ⟨_, rfl⟩
  have α0 : 0 < α := by linarith [cang_nonneg (dist p x₁) (dist p y₁) (dist x₁ y₁)]
  have β0 : 0 < β := by linarith [cang_nonneg (dist p y₂) (dist p z₂) (dist y₂ z₂)]
  rcases le_or_gt Real.pi (α + β) with hπ | hπ
  · exact ang_le_pi.trans (by linarith)
  obtain ⟨s, s0, s1, s2, s3, s4⟩ : ∃ s, 0 < s ∧ s ≤ dist p x₁ ∧ s ≤ dist p y₁ ∧
      s ≤ dist p y₂ ∧ s ≤ dist p z₂ :=
    ⟨min (min (dist p x₁) (dist p y₁)) (min (dist p y₂) (dist p z₂)),
      lt_min (lt_min (dist_pos.2 hx₁.2.1.symm) (dist_pos.2 hy₁.2.1.symm))
        (lt_min (dist_pos.2 hy₂.2.1.symm) (dist_pos.2 hz₂.2.1.symm)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨u, u0, us, hu⟩ := exists_ray s0 α0 β0 hπ
  obtain ⟨x', hx', bx, dx⟩ := H.shrink hx₁ s0 s1
  obtain ⟨z', hz', bz, dz⟩ := H.shrink hz₂ s0 s4
  obtain ⟨y', hy', by1, dy⟩ := H.shrink hy₁ u0 (us.trans s2)
  have by2 : Between p y' y₂ :=
    H.had.between_order hy'.1 hy₂.1 (by rw [dy]; exact us.trans s3)
  have m1 : cang (dist p x') (dist p y') (dist x' y') ≤ α := by
    have k1 := H.cang_mono bx hx'.2.1 hy₁.2.1 hx₁.2.2 hy₁.2.2
    have k2 := H.cang_mono by1 hy'.2.1 hx'.2.1 hy₁.2.2 hx'.2.2
    rw [cang_pt p y' x', cang_pt p y₁ x'] at k2
    linarith
  have m2 : cang (dist p z') (dist p y') (dist z' y') ≤ β := by
    have k1 := H.cang_mono bz hz'.2.1 hy₂.2.1 hz₂.2.2 hy₂.2.2
    have k2 := H.cang_mono by2 hy'.2.1 hz'.2.1 hy₂.2.2 hz'.2.2
    rw [cang_pt p y' z', cang_pt p y₂ z'] at k2
    rw [cang_pt p z₂ y₂] at k1
    linarith
  have px : 0 < dist p x' := by rw [dx]; exact s0
  have py : 0 < dist p y' := by rw [dy]; exact u0
  have pz : 0 < dist p z' := by rw [dz]; exact s0
  have c1 := cosh_le_of_cang_le px py dist_nonneg (dist_triangle_left x' y' p)
    (dist_triangle_right p x' y') (dist_triangle p x' y') m1 (by linarith)
  have c2 := cosh_le_of_cang_le pz py dist_nonneg (dist_triangle_left z' y' p)
    (dist_triangle_right p z' y') (dist_triangle p z' y') m2 (by linarith)
  rw [dx, dy] at c1
  rw [dz, dy] at c2
  have k := hu _ _ dist_nonneg dist_nonneg c1 c2
  have k3 : Real.cosh (dist x' z') ≤ Real.cosh (dist x' y' + dist z' y') := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact dist_triangle_right x' z' y'
  have k4 : cang (dist p x') (dist p z') (dist x' z') ≤ α + β := by
    rw [dx, dz]
    exact cang_le_of_cosh_le s0 s0 (by linarith) hπ.le (k3.trans k)
  exact (ang_le hx' hz').trans (k4.trans (by linarith))

end LocHyp

/-! ### GoodAt triangles -/

/-- The angle at `p` is at most the angle of the hyperbolic triangle with the same sides. -/
def GoodAt (ρ : ℝ) (p x y : X) : Prop := ang ρ p x y ≤ cang (dist p x) (dist p y) (dist x y)

theorem GoodAt.symm (h : GoodAt ρ p x y) : GoodAt ρ p y x := by
  unfold GoodAt at h ⊢
  rwa [ang_comm, ← cang_pt p x y]

/-- The law of cosines as an inequality. -/
theorem GoodAt.law (h : GoodAt ρ p x y) (nx : x ≠ p) (ny : y ≠ p) :
    Real.cosh (dist p x) * Real.cosh (dist p y) -
      Real.sinh (dist p x) * Real.sinh (dist p y) * Real.cos (ang ρ p x y) ≤
        Real.cosh (dist x y) :=
  le_cosh_of_le_cang (dist_pos.2 nx.symm) (dist_pos.2 ny.symm) dist_nonneg
    (dist_triangle_left x y p) (dist_triangle_right p x y) (dist_triangle p x y) h ang_nonneg

theorem good_of_law (nx : x ≠ p) (ny : y ≠ p) (h : Real.cosh (dist p x) * Real.cosh (dist p y) -
      Real.sinh (dist p x) * Real.sinh (dist p y) * Real.cos (ang ρ p x y) ≤
        Real.cosh (dist x y)) : GoodAt ρ p x y :=
  le_cang_of_le_cosh (dist_pos.2 nx.symm) (dist_pos.2 ny.symm) ang_nonneg ang_le_pi h

/-- Triangles with two equal vertices are good. -/
theorem good_left (p y : X) : GoodAt ρ p p y := by
  have e : angSet ρ p p y = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨u, v, ⟨h1, h2, -⟩, -, rfl⟩
    have h' : dist p u + dist u p = dist p p := h1
    rw [dist_self] at h'
    exact h2 (dist_le_zero.1 (by linarith [dist_nonneg (x := p) (y := u)]))
  unfold GoodAt
  rw [ang, e, Real.sInf_empty]
  exact cang_nonneg _ _ _

theorem LocHyp.ang_self (H : LocHyp X ρ) (n : x ≠ p) : ang ρ p x x = 0 := by
  obtain ⟨u, hu⟩ := H.exists_near n
  have d : 0 < dist p u := dist_pos.2 hu.2.1.symm
  have s := Real.sinh_pos_iff.2 d
  have k := ang_le hu hu
  have e1 : Real.cosh (dist p u) * Real.cosh (dist p u) - Real.cosh 0 =
      Real.sinh (dist p u) * Real.sinh (dist p u) := by
    rw [Real.cosh_zero]
    linear_combination Real.cosh_sq (dist p u)
  rw [dist_self, cang, e1, div_self (mul_pos s s).ne', Real.arccos_one] at k
  exact le_antisymm k ang_nonneg

theorem LocHyp.good_opp (H : LocHyp X ρ) (p x : X) : GoodAt ρ p x x := by
  by_cases n : x = p
  · rw [n]
    exact good_left p p
  · unfold GoodAt
    rw [H.ang_self n]
    exact cang_nonneg _ _ _

/-- A triangle that is good at its three vertices. -/
def Tri (ρ : ℝ) (p x y : X) : Prop := GoodAt ρ p x y ∧ GoodAt ρ x y p ∧ GoodAt ρ y p x

theorem Tri.rot (h : Tri ρ p x y) : Tri ρ x y p := ⟨h.2.1, h.2.2, h.1⟩

theorem Tri.swap (h : Tri ρ p x y) : Tri ρ p y x := ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩

namespace LocHyp

variable (H : LocHyp X ρ)

include H

theorem tri_eq (p x : X) : Tri ρ p p x :=
  ⟨good_left p x, (good_left p x).symm, H.good_opp x p⟩

omit H in
theorem tri_small (h1 : dist p x < ρ) (h2 : dist p y < ρ) (h3 : dist x y < ρ) : Tri ρ p x y := by
  have g : ∀ p x y : X, dist p x < ρ → dist p y < ρ → GoodAt ρ p x y := by
    intro p x y h1 h2
    by_cases nx : x = p
    · rw [nx]
      exact good_left p y
    by_cases ny : y = p
    · rw [ny]
      exact (good_left p x).symm
    exact ang_le ⟨between_right p x, nx, h1⟩ ⟨between_right p y, ny, h2⟩
  exact ⟨g p x y h1 h2, g x y p h3 (by rwa [dist_comm]),
    g y p x (by rwa [dist_comm]) (by rwa [dist_comm])⟩

/-- The two angles on both sides of a point inside a segment. -/
theorem star {q₁ r q₂ : X} (hr : Between q₁ r q₂) (n1 : q₁ ≠ r) (n2 : q₂ ≠ r) (np : p ≠ r)
    (g1 : GoodAt ρ r p q₁) (g2 : GoodAt ρ r p q₂) :
    Real.cosh (dist r p) * Real.sinh (dist r q₁ + dist r q₂) ≤
      Real.sinh (dist r q₂) * Real.cosh (dist p q₁) +
        Real.sinh (dist r q₁) * Real.cosh (dist p q₂) := by
  refine star_of_angles dist_nonneg dist_nonneg dist_nonneg (ang_le_pi (x := p) (y := q₁))
    (ang_le_pi (x := p) (y := q₂)) ?_ (g1.law np n1) (g2.law np n2)
  have k1 := H.pi_le_ang hr n1 n2
  have k2 := H.ang_triangle n1 np n2
  rw [ang_comm (x := q₁) (y := p)] at k2
  exact k1.trans k2

/-- **Alexandrov's lemma.** Two good triangles with a common side can be glued. -/
theorem glue {q₁ r q₂ : X} (hr : Between q₁ r q₂) (n1 : q₁ ≠ r) (n2 : q₂ ≠ r) (np : p ≠ r)
    (p1 : p ≠ q₁) (p2 : p ≠ q₂) (n12 : q₁ ≠ q₂) (g1 : Tri ρ p q₁ r) (g2 : Tri ρ p r q₂) :
    Tri ρ p q₁ q₂ := by
  have hr' : dist q₁ r + dist r q₂ = dist q₁ q₂ := hr
  have S := H.star hr n1 n2 np g1.2.2 g2.2.1.symm
  have a1 : 0 < dist q₁ r := dist_pos.2 n1
  have a2 : 0 < dist r q₂ := dist_pos.2 n2.symm
  have b0 : 0 < dist p r := dist_pos.2 np
  rw [dist_comm r p, dist_comm r q₁] at S
  -- the angle at an end of the divided side
  have side : ∀ q₁ q₂ : X, Between q₁ r q₂ → q₁ ≠ r → p ≠ q₁ → q₁ ≠ q₂ → GoodAt ρ q₁ r p →
      Real.cosh (dist p r) * Real.sinh (dist q₁ r + dist r q₂) ≤
        Real.sinh (dist r q₂) * Real.cosh (dist p q₁) +
          Real.sinh (dist q₁ r) * Real.cosh (dist p q₂) → GoodAt ρ q₁ q₂ p := by
    intro q₁ q₂ hr n1 p1 n12 g S
    have hr' : dist q₁ r + dist r q₂ = dist q₁ q₂ := hr
    have L := g.law n1.symm p1
    refine good_of_law n12.symm p1 ?_
    rw [H.ang_dir hr n1.symm p1, ← hr', dist_comm q₂ p, dist_comm q₁ p]
    rw [dist_comm r p, dist_comm q₁ p] at L
    exact side_of_star (dist_pos.2 n1) dist_nonneg S L
  refine ⟨?_, ?_, ?_⟩
  · -- the vertex `p`
    have e1 := cos_cang (dist_pos.2 p1) b0 (dist_nonneg (x := q₁) (y := r))
      (dist_triangle_left q₁ r p) (dist_triangle_right p q₁ r) (dist_triangle p q₁ r)
    have e2 := cos_cang (dist_pos.2 p2) b0 (dist_nonneg (x := q₂) (y := r))
      (dist_triangle_left q₂ r p) (dist_triangle_right p q₂ r) (dist_triangle p q₂ r)
    rw [dist_comm q₂ r] at e2
    obtain ⟨k1, k2⟩ := apex_of_star a1 a2 b0 (dist_pos.2 p1) (dist_pos.2 p2) (cang_nonneg _ _ _)
      (cang_nonneg _ _ _) (cang_le_pi _ _ _) (cang_le_pi _ _ _) e1 e2 S
    refine good_of_law p1.symm p2.symm (le_trans ?_ (k2.trans_eq (by rw [hr'])))
    have t : ang ρ p q₁ q₂ ≤ cang (dist p q₁) (dist p r) (dist q₁ r) +
        cang (dist p q₂) (dist p r) (dist r q₂) := by
      have t1 := H.ang_triangle p1.symm np.symm p2.symm
      have t2 : ang ρ p q₁ r ≤ _ := g1.1
      have t3 : ang ρ p r q₂ ≤ _ := g2.1
      rw [cang_comm] at t3
      linarith
    have c := Real.cos_le_cos_of_nonneg_of_le_pi ang_nonneg k1 t
    have m := mul_le_mul_of_nonneg_left c
      (mul_nonneg (Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := q₁)))
        (Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := q₂))))
    linarith
  · exact side q₁ q₂ hr n1 p1 n12 g1.2.1 S
  · refine (side q₂ q₁ hr.symm n2 p2 n12.symm g2.2.2.symm ?_).symm
    rw [dist_comm q₂ r, dist_comm r q₁, add_comm]
    linarith

/-- A triangle is good if both halves are, after it has been divided by a median. -/
theorem bisect {q₁ q₂ : X} (h : ∀ r, Between q₁ r q₂ → dist q₁ r = dist q₁ q₂ / 2 →
      dist r q₂ = dist q₁ q₂ / 2 →
      dist p r ^ 2 ≤ dist p q₁ ^ 2 / 2 + dist p q₂ ^ 2 / 2 - dist q₁ q₂ ^ 2 / 4 →
      Tri ρ p q₁ r ∧ Tri ρ p r q₂) : Tri ρ p q₁ q₂ := by
  by_cases p1 : p = q₁
  · rw [← p1]
    exact H.tri_eq p q₂
  by_cases p2 : p = q₂
  · rw [← p2]
    exact (H.tri_eq p q₁).swap
  by_cases n12 : q₁ = q₂
  · rw [← n12]
    exact (H.tri_eq q₁ p).rot.rot
  have d : 0 < dist q₁ q₂ := dist_pos.2 n12
  obtain ⟨r, r1, r2⟩ := H.had.seg q₁ q₂ (1 / 2) ⟨by norm_num, by norm_num⟩
  have k := H.had.stewart q₁ q₂ r p (1 / 2) ⟨by norm_num, by norm_num⟩ r1 r2
  have r1' : dist q₁ r = dist q₁ q₂ / 2 := by linarith
  have r2' : dist r q₂ = dist q₁ q₂ / 2 := by linarith
  have hr : Between q₁ r q₂ := by
    unfold Between
    linarith
  obtain ⟨g1, g2⟩ := h r hr r1' r2' (by linarith)
  have n1 : q₁ ≠ r := dist_pos.1 (by linarith)
  have n2 : q₂ ≠ r := (dist_pos.1 (by linarith : 0 < dist r q₂)).symm
  by_cases np : p = r
  · -- the vertex lies on the opposite side
    rw [← np] at hr
    refine ⟨?_, ?_, ?_⟩
    · have hr' : dist q₁ p + dist p q₂ = dist q₁ q₂ := hr
      have e : dist q₁ q₂ = dist p q₁ + dist p q₂ := by
        rw [← hr', dist_comm q₁ p]
      unfold GoodAt
      rw [e, cang_add (dist_pos.2 p1) (dist_pos.2 p2)]
      exact ang_le_pi
    · unfold GoodAt
      rw [H.ang_dir hr p1 p1, H.ang_self p1]
      exact cang_nonneg _ _ _
    · unfold GoodAt
      rw [ang_comm, H.ang_dir hr.symm p2 p2, H.ang_self p2]
      exact cang_nonneg _ _ _
  · exact H.glue hr n1 n2 np p1 p2 n12 g1 g2

/-- Bisecting twice: from triangles with sides at most `l` to triangles with sides at most
`8 / 7 * l`. -/
theorem tri_step {l : ℝ} (hl : 0 < l)
    (h : ∀ p x y : X, dist p x ≤ l → dist p y ≤ l → dist x y ≤ l → Tri ρ p x y) :
    ∀ p x y : X, dist p x ≤ 8 / 7 * l → dist p y ≤ 8 / 7 * l → dist x y ≤ 8 / 7 * l →
      Tri ρ p x y := by
  -- one side may be as long as `2 * l`
  have one : ∀ p x y : X, dist p x ≤ l → dist p y ≤ l → dist x y ≤ 2 * l → Tri ρ p x y := by
    intro p x y h1 h2 h3
    refine H.bisect fun r _ r1 r2 r3 => ?_
    have m : dist p r ≤ l := by
      refine (sq_le_sq₀ dist_nonneg hl.le).1 ?_
      have k1 := pow_le_pow_left₀ dist_nonneg h1 2
      have k2 := pow_le_pow_left₀ dist_nonneg h2 2
      linarith [sq_nonneg (dist x y)]
    exact ⟨h p x r h1 m (by linarith), h p r y m h2 (by linarith)⟩
  -- the side from `x` to `y` is the longest one
  have two : ∀ p x y : X, dist p x ≤ dist x y → dist p y ≤ dist x y → dist x y ≤ 8 / 7 * l →
      Tri ρ p x y := by
    intro p x y h1 h2 h3
    refine H.bisect fun r _ r1 r2 r3 => ?_
    have m : dist p r ≤ l := by
      refine (sq_le_sq₀ dist_nonneg hl.le).1 ?_
      have k1 := pow_le_pow_left₀ dist_nonneg h1 2
      have k2 := pow_le_pow_left₀ dist_nonneg h2 2
      have k3 := pow_le_pow_left₀ dist_nonneg h3 2
      have k4 : (8 / 7 * l) ^ 2 = 64 / 49 * l ^ 2 := by ring
      linarith [sq_nonneg l]
    have a1 : Tri ρ r p x := one r p x (by rwa [dist_comm])
      (by rw [dist_comm]; linarith) (by linarith)
    have a2 : Tri ρ r y p := one r y p (by linarith) (by rwa [dist_comm])
      (by rw [dist_comm]; linarith)
    exact ⟨a1.rot, a2.rot.rot⟩
  intro p x y h1 h2 h3
  rcases le_total (dist p x) (dist x y) with a | a
  · rcases le_total (dist p y) (dist x y) with b | b
    · exact two p x y a b h3
    · exact (two x y p (by rwa [dist_comm y p])
        (by rw [dist_comm x p, dist_comm y p]; linarith)
        (by rwa [dist_comm])).rot.rot
  · rcases le_total (dist p y) (dist p x) with b | b
    · exact (two y p x (by rwa [dist_comm]) (by rwa [dist_comm]) h1).rot
    · exact (two x y p (by rw [dist_comm y p]; linarith)
        (by rw [dist_comm x p, dist_comm y p]; exact b)
        (by rwa [dist_comm])).rot.rot

/-- All triangles are good. -/
theorem tri (p x y : X) : Tri ρ p x y := by
  have hρ := H.pos
  have all : ∀ n : ℕ, ∀ p x y : X, dist p x ≤ (8 / 7) ^ n * (ρ / 2) →
      dist p y ≤ (8 / 7) ^ n * (ρ / 2) → dist x y ≤ (8 / 7) ^ n * (ρ / 2) → Tri ρ p x y := by
    intro n
    induction n with
    | zero =>
      intro p x y h1 h2 h3
      rw [pow_zero, one_mul] at h1 h2 h3
      exact tri_small (by linarith) (by linarith) (by linarith)
    | succ n ih =>
      have e : (8 / 7 : ℝ) ^ (n + 1) * (ρ / 2) = 8 / 7 * ((8 / 7) ^ n * (ρ / 2)) := by
        rw [pow_succ]
        ring
      rw [e]
      exact H.tri_step (by positivity) ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((dist p x + dist p y + dist x y) / (ρ / 2)) (by norm_num : (1 : ℝ) < 8 / 7)
  rw [div_lt_iff₀ (half_pos hρ)] at hn
  have d1 : 0 ≤ dist p x := dist_nonneg
  have d2 : 0 ≤ dist p y := dist_nonneg
  have d3 : 0 ≤ dist x y := dist_nonneg
  exact all n p x y (by linarith) (by linarith) (by linarith)

/-- **From local to global, curvature -1.** All triangles satisfy the inequality of Stewart. -/
theorem stewart_global (x y p z : X) (h : Between x p y) :
    Real.cosh (dist p z) * Real.sinh (dist x y) ≤
      Real.sinh (dist p y) * Real.cosh (dist x z) + Real.sinh (dist x p) * Real.cosh (dist y z) := by
  have h' : dist x p + dist p y = dist x y := h
  by_cases nx : x = p
  · rw [nx, dist_self, Real.sinh_zero]
    linarith
  by_cases ny : y = p
  · rw [ny, dist_self, Real.sinh_zero]
    linarith
  by_cases nz : z = p
  · rw [nz, dist_self, Real.cosh_zero, ← h', Real.sinh_add, dist_comm y p]
    linarith
  have k := H.star h nx ny nz (H.tri p z x).1 (H.tri p z y).1
  rw [dist_comm p x, h', dist_comm z x, dist_comm z y] at k
  exact k

end LocHyp

end SmoothCAT
