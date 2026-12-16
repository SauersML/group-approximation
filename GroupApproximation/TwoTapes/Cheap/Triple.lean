import GroupApproximation.TwoTapes.Cheap.Place

/-!
# Two switches make three spaces out of one

Everything here is about matrices of one size.  Let `Λ` be an average, let `x₁, x₂` be the switches of two rooms, `z₁, z₂` the
checks of these rooms, and `c` the matrix by which a check multiplies the switch of its room.  Let `v₀, v₁, v₂` be matrices that
the average and the checks hardly move, and on which `c - 1` is not small.  Then

  `u = Λ v₀ + x₁ * Λ v₁ + x₂ * Λ v₂`

is not small either (`triple_le`): the check `z₁` hardly moves `Λ v₀` and `x₂ * Λ v₂`, but it carries `x₁ * Λ v₁` nearly to
`x₁ * c * Λ v₁`.  And `u` is quiet, seen from the right place, if `v₀, v₁, v₂` are quiet (`triple_quiet`).
-/

open Filter Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

/-! ### Lengths -/

theorem mnorm_neg (x : Mat d) : mnorm (-x) = mnorm x := by
  have h := mnorm_sub_rev 0 x
  rwa [zero_sub, sub_zero] at h

theorem mnorm_sub_le_add (x y : Mat d) : mnorm (x - y) ≤ mnorm x + mnorm y := by
  rw [sub_eq_add_neg, ← mnorm_neg y]
  exact mnorm_add_le _ _

theorem mnorm_add3_le (x y z : Mat d) : mnorm (x + y + z) ≤ mnorm x + mnorm y + mnorm z :=
  (mnorm_add_le _ _).trans (add_le_add (mnorm_add_le _ _) le_rfl)

/-- `c - 1` makes a matrix at most twice as long. -/
theorem mnorm_sub_one_mul_le (c : UMat d) (v : Mat d) : mnorm (((c : Mat d) - 1) * v) ≤ 2 * mnorm v := by
  have h := mnorm_sub_le_add ((c : Mat d) * v) v
  rw [mnorm_unitary_mul] at h
  rw [Matrix.sub_mul, Matrix.one_mul]
  linarith

/-- What is near a matrix that hardly moves hardly moves. -/
theorem mnorm_move_near_le (z : UMat d) {v y : Mat d} {a : ℝ} (h1 : mnorm (y - v) ≤ a)
    (h2 : mnorm (conjLin z v - v) ≤ a) : mnorm (conjLin z y - y) ≤ 3 * a := by
  have e : conjLin z y - y = conjLin z (y - v) + (conjLin z v - v) + (v - y) := by
    rw [map_sub]
    abel
  have h3 := mnorm_add3_le (conjLin z (y - v)) (conjLin z v - v) (v - y)
  rw [mnorm_conjLin, mnorm_sub_rev v y] at h3
  rw [e]
  linarith

/-! ### The switch of a room and its check -/

/-- If the check `z` multiplies the switch `x` by `c`, and `y` and `x * y` hardly move under `z`, then `(c - 1) * y` is small. -/
theorem turn_own (z x c : UMat d) {ε : ℝ}
    (h : ‖(z : Mat d) * (x : Mat d) - (x : Mat d) * ((c : Mat d) * (z : Mat d))‖ ≤ ε) (y : Mat d) :
    mnorm (((c : Mat d) - 1) * y)
      ≤ mnorm (conjLin z ((x : Mat d) * y) - (x : Mat d) * y) + ε * mnorm y + mnorm (conjLin z y - y) := by
  obtain ⟨E, hE⟩ : ∃ E : Mat d, E = (z : Mat d) * (x : Mat d) - (x : Mat d) * ((c : Mat d) * (z : Mat d)) := ⟨_, rfl⟩
  have e : (x : Mat d) * (((c : Mat d) - 1) * y)
      = (conjLin z ((x : Mat d) * y) - (x : Mat d) * y) + -(E * (y * (z : Mat d)ᴴ))
        + -((x : Mat d) * ((c : Mat d) * (conjLin z y - y))) := by
    show (x : Mat d) * (((c : Mat d) - 1) * y)
      = ((z : Mat d) * ((x : Mat d) * y) * (z : Mat d)ᴴ - (x : Mat d) * y) + -(E * (y * (z : Mat d)ᴴ))
        + -((x : Mat d) * ((c : Mat d) * ((z : Mat d) * y * (z : Mat d)ᴴ - y)))
    rw [hE]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have h1 := mnorm_add3_le (conjLin z ((x : Mat d) * y) - (x : Mat d) * y) (-(E * (y * (z : Mat d)ᴴ)))
    (-((x : Mat d) * ((c : Mat d) * (conjLin z y - y))))
  have h2 : mnorm (E * (y * (z : Mat d)ᴴ)) ≤ ε * mnorm y := by
    refine (mnorm_norm_mul_le _ _).trans ?_
    rw [mnorm_mul_star, hE]
    exact mul_le_mul_of_nonneg_right h (mnorm_nonneg _)
  rw [← e, mnorm_neg, mnorm_neg, mnorm_unitary_mul, mnorm_unitary_mul, mnorm_unitary_mul] at h1
  linarith

/-- What is supposed about each of the three matrices. -/
structure Still (c z₁ z₂ : UMat d) (Λ : Mat d →ₗ[ℂ] Mat d) (v : Mat d) : Prop where
  len : mnorm (Λ v) ≤ mnorm v
  near : mnorm (Λ v - v) ≤ 1 / 100 * mnorm v
  one : mnorm (conjLin z₁ v - v) ≤ 1 / 100 * mnorm v
  two : mnorm (conjLin z₂ v - v) ≤ 1 / 100 * mnorm v
  far : mnorm v ≤ 2 * mnorm (((c : Mat d) - 1) * v)

theorem Still.swap {c z₁ z₂ : UMat d} {Λ : Mat d →ₗ[ℂ] Mat d} {v : Mat d} (h : Still c z₁ z₂ Λ v) :
    Still c z₂ z₁ Λ v := ⟨h.len, h.near, h.two, h.one, h.far⟩

/-- The part behind the first switch is not much longer than the sum. -/
theorem part_le {c x₁ x₂ z₁ z₂ : UMat d}
    (h1 : ‖(z₁ : Mat d) * (x₁ : Mat d) - (x₁ : Mat d) * ((c : Mat d) * (z₁ : Mat d))‖ ≤ 1 / 100)
    (h2 : ‖(z₁ : Mat d) * (x₂ : Mat d) - (x₂ : Mat d) * (z₁ : Mat d)‖ ≤ 1 / 100)
    {Λ : Mat d →ₗ[ℂ] Mat d} {v₀ v₁ v₂ : Mat d} (hv₀ : Still c z₁ z₂ Λ v₀) (hv₁ : Still c z₁ z₂ Λ v₁)
    (hv₂ : Still c z₁ z₂ Λ v₂) :
    mnorm v₁ ≤ 4 * mnorm (Λ v₀ + (x₁ : Mat d) * Λ v₁ + (x₂ : Mat d) * Λ v₂)
      + 12 / 100 * (mnorm v₀ + mnorm v₁ + mnorm v₂) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = Λ v₀ := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = Λ v₁ := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = Λ v₂ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = y₀ + (x₁ : Mat d) * y₁ + (x₂ : Mat d) * y₂ := ⟨_, rfl⟩
  have m0 := mnorm_move_near_le z₁ hv₀.near hv₀.one
  have m1 := mnorm_move_near_le z₁ hv₁.near hv₁.one
  have m2 := mnorm_move_near_le z₁ hv₂.near hv₂.one
  have n1 := hv₁.near
  have l1 := hv₁.len
  have l2 := hv₂.len
  have f1 := hv₁.far
  rw [← hy₀] at m0
  rw [← hy₁] at m1 n1 l1
  rw [← hy₂] at m2 l2
  rw [← hy₀, ← hy₁, ← hy₂, ← hu]
  have a0 := mnorm_nonneg v₀
  have a1 := mnorm_nonneg v₁
  have a2 := mnorm_nonneg v₂
  -- the other switch does not feel the check
  have h3 := mnorm_move_mul_le z₁ x₂ y₂
  have h4 : ‖(z₁ : Mat d) * (x₂ : Mat d) - (x₂ : Mat d) * (z₁ : Mat d)‖ * mnorm y₂ ≤ 1 / 100 * mnorm v₂ :=
    mul_le_mul h2 l2 (mnorm_nonneg _) (by norm_num)
  -- so the first summand hardly moves, if `u` is small
  have e : conjLin z₁ ((x₁ : Mat d) * y₁) - (x₁ : Mat d) * y₁
      = (conjLin z₁ u - u) + -(conjLin z₁ y₀ - y₀) + -(conjLin z₁ ((x₂ : Mat d) * y₂) - (x₂ : Mat d) * y₂) := by
    rw [hu, map_add, map_add]
    abel
  have h5 := mnorm_add3_le (conjLin z₁ u - u) (-(conjLin z₁ y₀ - y₀))
    (-(conjLin z₁ ((x₂ : Mat d) * y₂) - (x₂ : Mat d) * y₂))
  rw [← e, mnorm_neg, mnorm_neg] at h5
  have h6 := mnorm_disp_le z₁ u
  -- and this means that `(c - 1) * y₁` is small
  have h7 := turn_own z₁ x₁ c h1 y₁
  have h8 : ((c : Mat d) - 1) * v₁ = ((c : Mat d) - 1) * y₁ - ((c : Mat d) - 1) * (y₁ - v₁) := by
    rw [Matrix.mul_sub]
    abel
  have h9 := mnorm_sub_le_add (((c : Mat d) - 1) * y₁) (((c : Mat d) - 1) * (y₁ - v₁))
  rw [← h8] at h9
  have h10 := mnorm_sub_one_mul_le c (y₁ - v₁)
  linarith

/-- **The sum of the three parts is not small.** -/
theorem triple_le {c x₁ x₂ z₁ z₂ : UMat d}
    (h11 : ‖(z₁ : Mat d) * (x₁ : Mat d) - (x₁ : Mat d) * ((c : Mat d) * (z₁ : Mat d))‖ ≤ 1 / 100)
    (h12 : ‖(z₁ : Mat d) * (x₂ : Mat d) - (x₂ : Mat d) * (z₁ : Mat d)‖ ≤ 1 / 100)
    (h22 : ‖(z₂ : Mat d) * (x₂ : Mat d) - (x₂ : Mat d) * ((c : Mat d) * (z₂ : Mat d))‖ ≤ 1 / 100)
    (h21 : ‖(z₂ : Mat d) * (x₁ : Mat d) - (x₁ : Mat d) * (z₂ : Mat d)‖ ≤ 1 / 100)
    {Λ : Mat d →ₗ[ℂ] Mat d} {v₀ v₁ v₂ : Mat d} (hv₀ : Still c z₁ z₂ Λ v₀) (hv₁ : Still c z₁ z₂ Λ v₁)
    (hv₂ : Still c z₁ z₂ Λ v₂) :
    mnorm v₀ + mnorm v₁ + mnorm v₂ ≤ 34 * mnorm (Λ v₀ + (x₁ : Mat d) * Λ v₁ + (x₂ : Mat d) * Λ v₂) := by
  have p1 := part_le h11 h12 hv₀ hv₁ hv₂
  have p2 := part_le h22 h21 hv₀.swap hv₂.swap hv₁.swap
  rw [add_right_comm (Λ v₀)] at p2
  obtain ⟨u, hu⟩ : ∃ u, u = Λ v₀ + (x₁ : Mat d) * Λ v₁ + (x₂ : Mat d) * Λ v₂ := ⟨_, rfl⟩
  rw [← hu] at p1 p2 ⊢
  -- the first part is what remains
  have e1 : v₀ = u + -((x₁ : Mat d) * Λ v₁) + -((x₂ : Mat d) * Λ v₂) - (Λ v₀ - v₀) := by
    rw [hu]
    abel
  have h1 := mnorm_sub_le_add (u + -((x₁ : Mat d) * Λ v₁) + -((x₂ : Mat d) * Λ v₂)) (Λ v₀ - v₀)
  have h2 := mnorm_add3_le u (-((x₁ : Mat d) * Λ v₁)) (-((x₂ : Mat d) * Λ v₂))
  rw [← e1] at h1
  rw [mnorm_neg, mnorm_neg, mnorm_unitary_mul, mnorm_unitary_mul] at h2
  have h3 := hv₀.near
  have h4 := hv₁.len
  have h5 := hv₂.len
  have a0 := mnorm_nonneg v₀
  have a1 := mnorm_nonneg v₁
  have a2 := mnorm_nonneg v₂
  have a3 := mnorm_nonneg u
  linarith

/-! ### Energies -/

section Energy

variable {σ : Type} [Fintype σ]

/-- The energy of the sum, for moves that commute nearly with both switches. -/
theorem esqOne_triple_le (r : σ → UMat d) (x₁ x₂ : UMat d) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h1 : ∀ t, ‖(r t : Mat d) * (x₁ : Mat d) - (x₁ : Mat d) * (r t : Mat d)‖ ≤ ε)
    (h2 : ∀ t, ‖(r t : Mat d) * (x₂ : Mat d) - (x₂ : Mat d) * (r t : Mat d)‖ ≤ ε) (y₀ y₁ y₂ : Mat d) :
    esqOne r (y₀ + (x₁ : Mat d) * y₁ + (x₂ : Mat d) * y₂)
      ≤ 4 * (esqOne r y₀ + esqOne r y₁ + esqOne r y₂) + 20 * (Fintype.card σ * ε) * (msq y₁ + msq y₂) := by
  have a1 := esqOne_add_le r (y₀ + (x₁ : Mat d) * y₁) ((x₂ : Mat d) * y₂)
  have a2 := esqOne_add_le r y₀ ((x₁ : Mat d) * y₁)
  have a3 := esqOne_mul_le r x₁ hε hε1 h1 y₁
  have a4 := esqOne_mul_le r x₂ hε hε1 h2 y₂
  have b2 := esqOne_nonneg r y₂
  have b3 : 0 ≤ Fintype.card σ * ε * msq y₂ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (msq_nonneg _)
  linarith

/-- A factor that commutes nearly with the average and with both switches. -/
theorem mnorm_fac_triple_le (P : Mat d) (x₁ x₂ : UMat d) (Λ : Mat d →ₗ[ℂ] Mat d) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ‖P * (x₁ : Mat d) - (x₁ : Mat d) * P‖ ≤ ε) (h2 : ‖P * (x₂ : Mat d) - (x₂ : Mat d) * P‖ ≤ ε)
    (hP : ∀ v, mnorm (P * Λ v - Λ (P * v)) ≤ ε * mnorm v) (hΛ : ∀ v, mnorm (Λ v) ≤ mnorm v) (v₀ v₁ v₂ : Mat d) :
    mnorm (P * (Λ v₀ + (x₁ : Mat d) * Λ v₁ + (x₂ : Mat d) * Λ v₂))
      ≤ (mnorm (P * v₀) + mnorm (P * v₁) + mnorm (P * v₂)) + 2 * ε * (mnorm v₀ + mnorm v₁ + mnorm v₂) := by
  have hone : ∀ v, mnorm (P * Λ v) ≤ mnorm (P * v) + ε * mnorm v := fun v => by
    have e : P * Λ v = Λ (P * v) + (P * Λ v - Λ (P * v)) := by abel
    have b1 := mnorm_add_le (Λ (P * v)) (P * Λ v - Λ (P * v))
    rw [← e] at b1
    linarith [hP v, hΛ (P * v)]
  have hsw : ∀ x : UMat d, ‖P * (x : Mat d) - (x : Mat d) * P‖ ≤ ε → ∀ v,
      mnorm (P * ((x : Mat d) * Λ v)) ≤ mnorm (P * v) + 2 * ε * mnorm v := fun x hx v => by
    have e : P * ((x : Mat d) * Λ v) = (x : Mat d) * (P * Λ v) + (P * ((x : Mat d) * Λ v) - (x : Mat d) * (P * Λ v)) := by
      abel
    have b1 := mnorm_add_le ((x : Mat d) * (P * Λ v)) (P * ((x : Mat d) * Λ v) - (x : Mat d) * (P * Λ v))
    rw [← e, mnorm_unitary_mul] at b1
    have b2 := mnorm_fac_mul_le P P (x : Mat d) (Λ v)
    have b3 : ‖P * (x : Mat d) - (x : Mat d) * P‖ * mnorm (Λ v) ≤ ε * mnorm v :=
      mul_le_mul hx (hΛ v) (mnorm_nonneg _) hε
    linarith [hone v]
  have b0 := mul_nonneg hε (mnorm_nonneg v₀)
  have b4 := mnorm_add3_le (P * Λ v₀) (P * ((x₁ : Mat d) * Λ v₁)) (P * ((x₂ : Mat d) * Λ v₂))
  rw [Matrix.mul_add, Matrix.mul_add]
  linarith [hone v₀, hsw x₁ h1 v₁, hsw x₂ h2 v₂]

/-- **Another point of view.**  If `s t` after `g` does nearly what `g` does after `r t`, then the energy of `g v` for the
moves `s` is nearly that of `v` for the moves `r`. -/
theorem esqOne_look_le (s r : σ → UMat d) (g : UMat d) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∀ t v, mnorm (conjLin (s t) (conjLin g v) - conjLin g (conjLin (r t) v)) ≤ δ * mnorm v) (v : Mat d) :
    esqOne s (conjLin g v) ≤ esqOne r v + 5 * (Fintype.card σ * δ) * msq v := by
  have h1 : ∀ t, msq (conjLin (s t) (conjLin g v) - conjLin g v) ≤ msq (conjLin (r t) v - v) + 5 * δ * msq v := fun t => by
    have h3 := mnorm_add_le (conjLin (s t) (conjLin g v) - conjLin g (conjLin (r t) v)) (conjLin g (conjLin (r t) v - v))
    have e : conjLin (s t) (conjLin g v) - conjLin g (conjLin (r t) v) + conjLin g (conjLin (r t) v - v)
        = conjLin (s t) (conjLin g v) - conjLin g v := by
      rw [map_sub]
      abel
    rw [e, mnorm_conjLin g (conjLin (r t) v - v)] at h3
    rw [← mnorm_sq (conjLin (s t) (conjLin g v) - conjLin g v), ← mnorm_sq (conjLin (r t) v - v), ← mnorm_sq v]
    exact sq_le_of_le_add (mnorm_nonneg _) (mnorm_nonneg _) hδ hδ1 (mnorm_disp_le _ _) (by linarith [h t v])
  calc esqOne s (conjLin g v) ≤ ∑ t, (msq (conjLin (r t) v - v) + 5 * δ * msq v) := Finset.sum_le_sum fun t _ => h1 t
    _ = esqOne r v + 5 * (Fintype.card σ * δ) * msq v := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esqOne]
        ring

/-- **The sum of the three parts is quiet**, seen from the right place.  The level is `k ^ 2`. -/
theorem triple_quiet (s r : σ → UMat d) (x₁ x₂ g : UMat d) (P : Mat d) (Λ : Mat d →ₗ[ℂ] Mat d) {ε k : ℝ} (hk : 0 < k)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεk : ε ≤ k / 10000) (hεc : 23120 * (Fintype.card σ * ε) ≤ k ^ 2 / 100)
    (h1 : ∀ t, ‖(r t : Mat d) * (x₁ : Mat d) - (x₁ : Mat d) * (r t : Mat d)‖ ≤ ε)
    (h2 : ∀ t, ‖(r t : Mat d) * (x₂ : Mat d) - (x₂ : Mat d) * (r t : Mat d)‖ ≤ ε)
    (h3 : ‖P * (x₁ : Mat d) - (x₁ : Mat d) * P‖ ≤ ε) (h4 : ‖P * (x₂ : Mat d) - (x₂ : Mat d) * P‖ ≤ ε)
    (h5 : ∀ v, mnorm (P * Λ v - Λ (P * v)) ≤ ε * mnorm v) (h6 : ‖P * (g : Mat d) - (g : Mat d) * P‖ ≤ ε)
    (h7 : ∀ t v, mnorm (conjLin (s t) (conjLin g v) - conjLin g (conjLin (r t) v)) ≤ ε * mnorm v)
    (hΛ : ∀ v, mnorm (Λ v) ≤ mnorm v) {v₀ v₁ v₂ u : Mat d}
    (hu : u = Λ v₀ + (x₁ : Mat d) * Λ v₁ + (x₂ : Mat d) * Λ v₂)
    (hlen : mnorm v₀ + mnorm v₁ + mnorm v₂ ≤ 34 * mnorm u)
    (hr : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ → esqOne r (Λ v) ≤ k ^ 2 / 100000 * msq v ∧ mnorm (P * v) ≤ k / 500 * mnorm v) :
    esqOne s (conjLin g u) + msq (P * conjLin g u) ≤ k ^ 2 / 3 * msq (conjLin g u) := by
  obtain ⟨q0, p0⟩ := hr v₀ (Or.inl rfl)
  obtain ⟨q1, p1⟩ := hr v₁ (Or.inr (Or.inl rfl))
  obtain ⟨q2, p2⟩ := hr v₂ (Or.inr (Or.inr rfl))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Fintype.card σ * ε := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact mul_nonneg (Nat.cast_nonneg _) hε
  have a0 := mnorm_nonneg v₀
  have a1 := mnorm_nonneg v₁
  have a2 := mnorm_nonneg v₂
  have au := mnorm_nonneg u
  have hl : 0 < k ^ 2 := pow_pos hk 2
  -- the sum of the squares of the lengths
  have hsq : msq v₀ + msq v₁ + msq v₂ ≤ 1156 * msq u := by
    have b1 := pow_le_pow_left₀ (add_nonneg (add_nonneg a0 a1) a2) hlen 2
    rw [← mnorm_sq v₀, ← mnorm_sq v₁, ← mnorm_sq v₂, ← mnorm_sq u]
    have b2 := mul_nonneg a0 a1
    have b3 := mul_nonneg a0 a2
    have b4 := mul_nonneg a1 a2
    have b5 : (34 * mnorm u) ^ 2 = 1156 * mnorm u ^ 2 := by ring
    have b6 : (mnorm v₀ + mnorm v₁ + mnorm v₂) ^ 2 = mnorm v₀ ^ 2 + mnorm v₁ ^ 2 + mnorm v₂ ^ 2
        + 2 * (mnorm v₀ * mnorm v₁) + 2 * (mnorm v₀ * mnorm v₂) + 2 * (mnorm v₁ * mnorm v₂) := by ring
    rw [b5, b6] at b1
    linarith
  have hshort : ∀ v, msq (Λ v) ≤ msq v := fun v => by
    rw [← mnorm_sq (Λ v), ← mnorm_sq v]
    exact pow_le_pow_left₀ (mnorm_nonneg _) (hΛ v) 2
  -- the energy in the room
  have c1 := esqOne_triple_le r x₁ x₂ hε hε1 h1 h2 (Λ v₀) (Λ v₁) (Λ v₂)
  rw [← hu, ← hC] at c1
  have c2 : 20 * C * (msq (Λ v₁) + msq (Λ v₂)) ≤ 20 * C * (1156 * msq u) :=
    mul_le_mul_of_nonneg_left (by linarith [hshort v₁, hshort v₂, msq_nonneg v₀]) (by linarith)
  have c3 : k ^ 2 / 100000 * (msq v₀ + msq v₁ + msq v₂) ≤ k ^ 2 / 100000 * (1156 * msq u) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have c4 : 23120 * C * msq u ≤ k ^ 2 / 100 * msq u := by
    rw [hC]
    exact mul_le_mul_of_nonneg_right hεc (msq_nonneg u)
  -- the same from the other point of view
  have d1 := esqOne_look_le s r g hε hε1 h7 u
  rw [← hC] at d1
  -- the part near `1`
  have e1 := mnorm_fac_triple_le P x₁ x₂ Λ hε h3 h4 h5 hΛ v₀ v₁ v₂
  rw [← hu] at e1
  have e2 : (k / 500 + 2 * ε) * (mnorm v₀ + mnorm v₁ + mnorm v₂) ≤ (k / 500 + 2 * ε) * (34 * mnorm u) :=
    mul_le_mul_of_nonneg_left hlen (by positivity)
  have e3 := mnorm_fac_conj_le P P g u
  have e4 : ‖P * (g : Mat d) - (g : Mat d) * P‖ * mnorm u ≤ ε * mnorm u := mul_le_mul_of_nonneg_right h6 au
  have e5 : P * conjLin g u = conjLin g (P * u) + (P * conjLin g u - conjLin g (P * u)) := by abel
  have e6 := mnorm_add_le (conjLin g (P * u)) (P * conjLin g u - conjLin g (P * u))
  rw [← e5, mnorm_conjLin] at e6
  have e7 : ε * mnorm u ≤ k / 10000 * mnorm u := mul_le_mul_of_nonneg_right hεk au
  have e8 : mnorm (P * conjLin g u) ≤ k / 10 * mnorm u := by
    have e9 : 0 ≤ k * mnorm u := mul_nonneg hk.le au
    linarith
  have e10 : msq (P * conjLin g u) ≤ k ^ 2 / 100 * msq u := by
    rw [← mnorm_sq (P * conjLin g u), ← mnorm_sq u]
    refine (pow_le_pow_left₀ (mnorm_nonneg _) e8 2).trans_eq ?_
    ring
  have hg : msq (conjLin g u) = msq u := msq_conj g u
  have e11 : 0 ≤ k ^ 2 * msq u := mul_nonneg hl.le (msq_nonneg u)
  have e12 : 0 ≤ C * msq u := mul_nonneg hC0 (msq_nonneg u)
  rw [hg]
  linarith

end Energy

end

end GroupApproximation.TwoTapes.Cheap
