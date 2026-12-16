import GroupApproximation.TwoTapes.Cheap.Triple

/-!
# The part near `1` and the part away from `1`

Everything here is about matrices of one size.  Let `c` be a unitary matrix, `s` a family of moves that commute nearly with `c`,
and `τ` a unitary matrix that commutes nearly with the moves and carries `c` nearly to `c²`.  A matrix `v` is *quiet* if
`esqOne s v + 500 ^ 2 * msq (loc c low * v)` is small, compared with `msq v`: it hardly moves, and it has hardly a part near
`c = 1`.

* `eq_zero_of_pieces`: suppose that `w` hardly moves.  Let `loc c mid * w`, carried by `τ`, and `loc c far * w` be not quiet,
  that is, the part of `w` away from `1`, after a doubling if necessary, is orthogonal to all quiet matrices.  Then `w = 0`;
* `exists_far`: if `c` is not close to `1`, then `gap c` has an eigenvalue greater than `9/10`.  For if all of them are at most
  `9/10`, then `τ` more than doubles the largest one;
* `quiet_top`: then the matrix `loc c top` is quiet.  It is not `0`, but its normalized length can be very small, so the error in
  its quietness has to be a multiple of its length.
-/

open Filter Matrix
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ : Type} [Fintype σ]

/-! ### Pieces -/

theorem loc_mul (c : UMat d) (f g : ℝ → ℝ) : loc c f * loc c g = loc c fun t => f t * g t := fn_mul _ _ f g

theorem loc_zero (c : UMat d) {f : ℝ → ℝ} (h : ∀ t, f t = 0) : loc c f = 0 := fn_zero _ _ fun i => h (pos c i)

theorem loc_congr (c : UMat d) {f g : ℝ → ℝ} (h : ∀ t, f t = g t) : loc c f = loc c g := fn_congr _ _ fun i => h (pos c i)

theorem low_mul_far_loc (c : UMat d) : loc c low * loc c far = 0 :=
  (loc_mul c low far).trans (loc_zero c fun _ => low_mul_far)

theorem low_mul_top_loc (c : UMat d) : loc c low * loc c top = 0 :=
  (loc_mul c low top).trans (loc_zero c fun _ => low_mul_top)

theorem low_dbl_mul_mid_loc (c : UMat d) : loc c (fun t => low (dbl t)) * loc c mid = 0 :=
  (loc_mul c (fun t => low (dbl t)) mid).trans (loc_zero c fun _ => low_dbl_mul_mid)

theorem top_dbl_mul_mid_loc (c : UMat d) : loc c (fun t => top (dbl t)) * loc c mid = loc c mid :=
  (loc_mul c (fun t => top (dbl t)) mid).trans (loc_congr c fun _ => top_dbl_mul_mid)

theorem top_mul_off_loc (c : UMat d) : loc c top * loc c off = loc c top :=
  (loc_mul c top off).trans (loc_congr c fun _ => top_mul_off)

theorem norm_loc_le_one (c : UMat d) {f : ℝ → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) : ‖loc c f‖ ≤ 1 :=
  norm_fn_le _ _ zero_le_one fun i => by rw [abs_of_nonneg (h0 _)]; exact h1 _

theorem msq_loc_mul (c : UMat d) (f : ℝ → ℝ) (v : Mat d) :
    msq (loc c f * v) = ∑ i, f (pos c i) ^ 2 * wgt (axes c) v i := msq_fn_mul _ _ f v

theorem msq_loc_mul_le (c : UMat d) {f : ℝ → ℝ} (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) (v : Mat d) :
    msq (loc c f * v) ≤ msq v := by
  have h := msq_norm_mul_le (loc c f) v
  have h2 : ‖loc c f‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_loc_le_one c h0 h1)
  have h3 := mul_le_mul_of_nonneg_right h2 (msq_nonneg v)
  linarith

/-- The pieces `mid` and `far` together are not longer than the whole. -/
theorem msq_mid_add_far_le (c : UMat d) (v : Mat d) : msq (loc c mid * v) + msq (loc c far * v) ≤ msq v := by
  rw [msq_loc_mul, msq_loc_mul, msq_eq_sum (axes c) v, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (wgt_nonneg _ _ _) sq_add_sq_le

/-- The three pieces together have at least half of the square of the length. -/
theorem half_msq_le (c : UMat d) (v : Mat d) :
    1 / 2 * msq v ≤ msq (loc c mid * v) + msq (loc c far * v) + msq (loc c low * v) := by
  rw [msq_loc_mul, msq_loc_mul, msq_loc_mul, msq_eq_sum (axes c) v, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right half_le_sum (wgt_nonneg _ _ _)

/-- A matrix with a short part near `1` is not much longer than its product with `c - 1`. -/
theorem mnorm_le_of_low (c : UMat d) {v : Mat d} (h : mnorm (loc c low * v) ≤ 1 / 500 * mnorm v) :
    mnorm v ≤ 2 * mnorm (((c : Mat d) - 1) * v) := by
  have h1 : 1 / 2 * msq v ≤ msq (((c : Mat d) - 1) * v) + msq (loc c low * v) := by
    rw [msq_sub_one_mul, msq_loc_mul, msq_eq_sum (axes c) v, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (half_le_add_low (pos_mem c i).1) (wgt_nonneg _ _ _)
  have h2 := pow_le_pow_left₀ (mnorm_nonneg _) h 2
  rw [mul_pow, mnorm_sq, mnorm_sq] at h2
  have h3 := msq_nonneg v
  have h4 : mnorm v ^ 2 ≤ (2 * mnorm (((c : Mat d) - 1) * v)) ^ 2 := by
    rw [mul_pow, mnorm_sq, mnorm_sq]
    linarith
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (mul_nonneg zero_le_two (mnorm_nonneg _)))

/-- Two pieces of a matrix together have hardly more energy than the matrix. -/
theorem esqOne_pieces_le (s : σ → UMat d) (c : UMat d) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h1 : ∀ t, ‖loc c mid * (s t : Mat d) - (s t : Mat d) * loc c mid‖ ≤ ε)
    (h2 : ∀ t, ‖loc c far * (s t : Mat d) - (s t : Mat d) * loc c far‖ ≤ ε) (w : Mat d) :
    esqOne s (loc c mid * w) + esqOne s (loc c far * w) ≤ esqOne s w + 10 * (Fintype.card σ * ε) * msq w := by
  have key : ∀ (f : ℝ → ℝ), (∀ t, 0 ≤ f t) → (∀ t, f t ≤ 1) → ∀ t,
      ‖loc c f * (s t : Mat d) - (s t : Mat d) * loc c f‖ ≤ ε →
      msq (conjLin (s t) (loc c f * w) - loc c f * w) ≤ msq (loc c f * (conjLin (s t) w - w)) + 5 * ε * msq w := by
    intro f h0 h1 t ht
    have b1 := mnorm_fac_conj_le (loc c f) (loc c f) (s t) w
    have b2 := mul_le_mul_of_nonneg_right ht (mnorm_nonneg w)
    have e : conjLin (s t) (loc c f * w) - loc c f * w = loc c f * (conjLin (s t) w - w)
        - (loc c f * conjLin (s t) w - conjLin (s t) (loc c f * w)) := by
      rw [Matrix.mul_sub]
      abel
    have b3 := mnorm_sub_le_add (loc c f * (conjLin (s t) w - w))
      (loc c f * conjLin (s t) w - conjLin (s t) (loc c f * w))
    rw [← e] at b3
    have b4 : mnorm (loc c f * (conjLin (s t) w - w)) ≤ 2 * mnorm w := by
      have b5 := mnorm_norm_mul_le (loc c f) (conjLin (s t) w - w)
      have b6 := mul_le_mul_of_nonneg_right (norm_loc_le_one c h0 h1) (mnorm_nonneg (conjLin (s t) w - w))
      linarith [mnorm_disp_le (s t) w]
    rw [← mnorm_sq (conjLin (s t) (loc c f * w) - loc c f * w), ← mnorm_sq (loc c f * (conjLin (s t) w - w)), ← mnorm_sq w]
    exact sq_le_of_le_add (mnorm_nonneg _) (mnorm_nonneg _) hε hε1 b4 (by linarith)
  calc esqOne s (loc c mid * w) + esqOne s (loc c far * w)
      = ∑ t, (msq (conjLin (s t) (loc c mid * w) - loc c mid * w)
          + msq (conjLin (s t) (loc c far * w) - loc c far * w)) := by
        rw [esqOne, esqOne, ← Finset.sum_add_distrib]
    _ ≤ ∑ t, (msq (conjLin (s t) w - w) + 10 * ε * msq w) := Finset.sum_le_sum fun t _ => by
        have b1 := key mid (fun _ => mid_nonneg) (fun _ => mid_le_one) t (h1 t)
        have b2 := key far (fun _ => far_nonneg) (fun _ => far_le_one) t (h2 t)
        have b3 := msq_mid_add_far_le c (conjLin (s t) w - w)
        linarith
    _ = esqOne s w + 10 * (Fintype.card σ * ε) * msq w := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, esqOne]
        ring

/-- **No quiet matrix is orthogonal to all quiet matrices**, even after a doubling.  In `h1` and `h2` the two pieces of `w` are
supposed not to be quiet at the level `l`. -/
theorem eq_zero_of_pieces (s : σ → UMat d) (c τ : UMat d) {ε l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεl : (15 * Fintype.card σ + 500 ^ 2) * ε ≤ l / 12)
    (a1 : ∀ t, ‖loc c mid * (s t : Mat d) - (s t : Mat d) * loc c mid‖ ≤ ε)
    (a2 : ∀ t, ‖loc c far * (s t : Mat d) - (s t : Mat d) * loc c far‖ ≤ ε)
    (a3 : ‖loc c low * (τ : Mat d) - (τ : Mat d) * loc c (fun t => low (dbl t))‖ ≤ ε)
    (a4 : ∀ t v, mnorm (conjLin (s t) (conjLin τ v) - conjLin τ (conjLin (s t) v)) ≤ ε * mnorm v) {w : Mat d}
    (h : esqOne s w + msq (loc c low * w) ≤ l / 3 * msq w)
    (h1 : l * msq (loc c mid * w)
      ≤ esqOne s (conjLin τ (loc c mid * w)) + 500 ^ 2 * msq (loc c low * conjLin τ (loc c mid * w)))
    (h2 : l * msq (loc c far * w) ≤ esqOne s (loc c far * w) + 500 ^ 2 * msq (loc c low * (loc c far * w))) :
    msq w = 0 := by
  have hw := msq_nonneg w
  -- the far piece has no part near `1`
  have b1 : loc c low * (loc c far * w) = 0 := by
    rw [← Matrix.mul_assoc, low_mul_far_loc, Matrix.zero_mul]
  have z0 : msq (0 : Mat d) = 0 := by rw [← mnorm_sq, mnorm_zero, zero_pow two_ne_zero]
  rw [b1, z0] at h2
  -- after the doubling, the middle piece has hardly a part near `1`
  obtain ⟨y, hy⟩ : ∃ y, y = loc c mid * w := ⟨_, rfl⟩
  have hy1 : msq y ≤ msq w := by rw [hy]; exact msq_loc_mul_le c (fun _ => mid_nonneg) (fun _ => mid_le_one) w
  have b2 : loc c (fun t => low (dbl t)) * y = 0 := by
    rw [hy, ← Matrix.mul_assoc, low_dbl_mul_mid_loc, Matrix.zero_mul]
  have b3 := mnorm_fac_conj_le (loc c low) (loc c fun t => low (dbl t)) τ y
  rw [b2, map_zero, sub_zero] at b3
  have b4 : msq (loc c low * conjLin τ y) ≤ ε * msq w := by
    have b5 := pow_le_pow_left₀ (mnorm_nonneg _) (b3.trans (mul_le_mul_of_nonneg_right a3 (mnorm_nonneg y))) 2
    rw [mul_pow, mnorm_sq, mnorm_sq] at b5
    have b6 : ε ^ 2 * msq y ≤ ε * msq w := mul_le_mul (by nlinarith) hy1 (msq_nonneg _) hε
    exact b5.trans b6
  -- the energies
  have b7 := esqOne_look_le s s τ hε hε1 a4 y
  have b8 := esqOne_pieces_le s c hε hε1 a1 a2 w
  have b9 := half_msq_le c w
  rw [← hy] at h1 b8 b9
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Fintype.card σ * ε := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact mul_nonneg (Nat.cast_nonneg _) hε
  have b10 : C * msq y ≤ C * msq w := mul_le_mul_of_nonneg_left hy1 hC0
  have b11 := mul_le_mul_of_nonneg_right hεl hw
  have b12 : (15 * Fintype.card σ + 500 ^ 2) * ε * msq w = 15 * (C * msq w) + 500 ^ 2 * (ε * msq w) := by
    rw [hC]
    ring
  rw [b12] at b11
  rw [← hC] at b7 b8
  have b13 := mul_le_mul_of_nonneg_left b9 hl.le
  have b14 : l * msq (loc c low * w) ≤ msq (loc c low * w) := mul_le_of_le_one_left (msq_nonneg _) hl1
  have b15 : l * msq w ≤ 0 := by linarith
  have b16 : msq w ≤ 0 := by
    by_contra hlt
    exact absurd b15 (not_le.2 (mul_pos hl (not_le.1 hlt)))
  exact le_antisymm b16 hw

/-! ### A quiet matrix -/

/-- **If `c` is not close to `1`, some eigenvalue of `gap c` is large.** -/
theorem exists_far {c τ : UMat d} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ‖gap c * (τ : Mat d) - (τ : Mat d) * loc c dbl‖ ≤ ε) (hc : √ε < ‖(c : Mat d) - 1‖) :
    ∃ i, 9 / 10 < pos c i := by
  by_contra hcon
  have hle : ∀ i, pos c i ≤ 9 / 10 := fun i => not_lt.1 fun h1 => hcon ⟨i, h1⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖gap c‖ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
  -- the doubled matrix is hardly longer
  have h1 : ‖loc c dbl‖ ≤ κ + ε := by
    have e : loc c dbl = (τ : Mat d)ᴴ * (gap c * (τ : Mat d) - (gap c * (τ : Mat d) - (τ : Mat d) * loc c dbl)) := by
      rw [sub_sub_cancel, star_mul_cancel]
    have h2 : ‖gap c * (τ : Mat d)‖ ≤ κ * 1 := nmul_le hκ.ge (norm_coe_le τ)
    have h3 := norm_sub_le (gap c * (τ : Mat d)) (gap c * (τ : Mat d) - (τ : Mat d) * loc c dbl)
    have h4 := nmul_le (norm_star_le τ) le_rfl (Y := gap c * (τ : Mat d) - (gap c * (τ : Mat d) - (τ : Mat d) * loc c dbl))
    rw [← e] at h4
    linarith
  -- so all eigenvalues are at most a third of the largest one
  have h2 : ∀ i, pos c i ≤ (κ + ε) / 3 := fun i => by
    have h3 : |dbl (pos c i)| ≤ ‖loc c dbl‖ := abs_le_norm_fn (axes c) (pos c) dbl i
    have h4 := (le_abs_self _).trans (h3.trans h1)
    have h5 : dbl (pos c i) = pos c i * (4 - pos c i) := rfl
    rw [h5] at h4
    have h6 := mul_nonneg (pos_mem c i).1 (sub_nonneg.2 (hle i))
    have h7 := (pos_mem c i).1
    linarith
  have h3 : κ ≤ (κ + ε) / 3 := by
    have h4 : ‖fn (axes c) (pos c) fun t => t‖ ≤ (κ + ε) / 3 := norm_fn_le _ _ (by linarith) fun i => by
      show |pos c i| ≤ (κ + ε) / 3
      rw [abs_of_nonneg (pos_mem c i).1]
      exact h2 i
    rw [← gap_eq_fn, ← hκ] at h4
    exact h4
  have h4 := norm_sub_one_le hε fun i => (h2 i).trans (by linarith)
  exact absurd hc (not_lt.2 h4)

theorem mnorm_mul_norm_le (X E : Mat d) : mnorm (X * E) ≤ ‖E‖ * mnorm X := by
  have h := msq_mul_norm_le Eᴴ X
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (mnorm_nonneg _), ?_⟩
  rw [mul_pow, mnorm_sq]
  exact h

/-- The part of `c` away from `1` is at most three times as long as the part `top`. -/
theorem mnorm_off_le {c τ : UMat d} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (h : ‖loc c top * (τ : Mat d) - (τ : Mat d) * loc c (fun t => top (dbl t))‖ ≤ ε) :
    mnorm (loc c off) ≤ 3 * mnorm (loc c top) := by
  obtain ⟨E, hE⟩ : ∃ E, E = loc c top * (τ : Mat d) - (τ : Mat d) * loc c (fun t => top (dbl t)) := ⟨_, rfl⟩
  rw [← hE] at h
  -- the middle piece
  have h1 : mnorm (loc c mid) ≤ 2 * mnorm (loc c top) := by
    have e1 := top_dbl_mul_mid_loc c
    have e2 : (τ : Mat d) * loc c mid = loc c top * ((τ : Mat d) * loc c mid) - E * loc c mid := by
      rw [hE, Matrix.sub_mul, Matrix.mul_assoc (τ : Mat d), e1, Matrix.mul_assoc]
      abel
    have b1 := mnorm_sub_le_add (loc c top * ((τ : Mat d) * loc c mid)) (E * loc c mid)
    rw [← e2, mnorm_unitary_mul] at b1
    have b2 := mnorm_mul_norm_le (loc c top) ((τ : Mat d) * loc c mid)
    have b3 : ‖(τ : Mat d) * loc c mid‖ ≤ 1 * 1 :=
      nmul_le (norm_coe_le τ) (norm_loc_le_one c (fun _ => mid_nonneg) fun _ => mid_le_one)
    have b4 := mul_le_mul_of_nonneg_right b3 (mnorm_nonneg (loc c top))
    have b5 := mnorm_norm_mul_le E (loc c mid)
    have b6 := mul_le_mul_of_nonneg_right (h.trans hε) (mnorm_nonneg (loc c mid))
    linarith
  -- the far piece
  have h2 : mnorm (loc c far) ≤ mnorm (loc c top) := by
    refine Real.sqrt_le_sqrt ?_
    have b1 : msq (loc c far) = ∑ i, far (pos c i) ^ 2 * wgt (axes c) 1 i := msq_fn _ _ far
    have b2 : msq (loc c top) = ∑ i, top (pos c i) ^ 2 * wgt (axes c) 1 i := msq_fn _ _ top
    rw [b1, b2]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ far_nonneg far_le_top 2) (wgt_nonneg _ _ _)
  have h3 : loc c off = loc c mid + loc c far := by
    have b1 : loc c mid + loc c far = loc c fun t => mid t + far t := fn_add _ _ mid far
    rw [b1]
    exact loc_congr c fun _ => off_eq
  have h4 := mnorm_add_le (loc c mid) (loc c far)
  rw [← h3] at h4
  linarith

/-- **The matrix `loc c top` is quiet**, if `gap c` has an eigenvalue greater than `9/10`. -/
theorem quiet_top (s : σ → UMat d) {c τ : UMat d} {ε l : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hεl : 16 * (Fintype.card σ * ε) < l)
    (a1 : ∀ t, ‖loc c top * (s t : Mat d) - (s t : Mat d) * loc c top‖ ≤ ε)
    (a2 : ∀ t, ‖loc c off * (s t : Mat d) - (s t : Mat d) * loc c off‖ ≤ ε)
    (a3 : ‖loc c top * (τ : Mat d) - (τ : Mat d) * loc c (fun t => top (dbl t))‖ ≤ ε) {i : Fin d}
    (hi : 9 / 10 < pos c i) :
    esqOne s (loc c top) + 500 ^ 2 * msq (loc c low * loc c top) < l * msq (loc c top) := by
  obtain ⟨F, hF⟩ : ∃ F, F = loc c top := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = loc c off := ⟨_, rfl⟩
  have b0 := mnorm_off_le hε1 a3
  -- it is not `0`
  have b1 : 0 < msq F := by
    rcases (msq_nonneg F).eq_or_lt with h0 | h0
    · have h1 : F = 0 := eq_zero_of_mnorm (by rw [mnorm, ← h0, Real.sqrt_zero])
      have h2 : |top (pos c i)| ≤ ‖F‖ := by rw [hF]; exact abs_le_norm_fn (axes c) (pos c) top i
      rw [h1, norm_zero] at h2
      exact absurd (h2.trans' (le_abs_self _)) (not_le.2 (top_pos hi))
    · exact h0
  -- it has no part near `1`
  have b2 : loc c low * F = 0 := by rw [hF, low_mul_top_loc]
  have z0 : msq (0 : Mat d) = 0 := by rw [← mnorm_sq, mnorm_zero, zero_pow two_ne_zero]
  -- it hardly moves
  have b3 : F * O = F := by
    rw [hF, hO, top_mul_off_loc]
  rw [← hF] at a1 b0
  rw [← hO] at a2 b0
  have b4 : ∀ t, msq (conjLin (s t) F - F) ≤ 16 * ε * msq F := fun t => by
    obtain ⟨u, hu⟩ : ∃ u : Mat d, u = (s t : Mat d) := ⟨_, rfl⟩
    have e1 : conjLin (s t) F - F = (u * F - F * u) * (s t : Mat d)ᴴ := by
      show (s t : Mat d) * F * (s t : Mat d)ᴴ - F = (u * F - F * u) * (s t : Mat d)ᴴ
      rw [hu, Matrix.sub_mul, Matrix.mul_assoc F, coe_mul_conjTranspose, Matrix.mul_one]
    have e2 : u * F - F * u = -((F * u - u * F) * O) + -(F * (O * u - u * O)) := by
      have e3 : F * u * O = F * (u * O) := Matrix.mul_assoc _ _ _
      have e4 : u * F * O = u * F := by rw [Matrix.mul_assoc, b3]
      have e5 : F * (O * u) = F * u := by rw [← Matrix.mul_assoc, b3]
      rw [Matrix.sub_mul, Matrix.mul_sub, e3, e4, e5]
      abel
    have c1 := mnorm_add_le (-((F * u - u * F) * O)) (-(F * (O * u - u * O)))
    rw [← e2, mnorm_neg, mnorm_neg] at c1
    have c2 := mnorm_norm_mul_le (F * u - u * F) O
    have c3 := mnorm_mul_norm_le F (O * u - u * O)
    have c4 : ‖F * u - u * F‖ * mnorm O ≤ ε * (3 * mnorm F) := by
      rw [hu]
      exact mul_le_mul (a1 t) b0 (mnorm_nonneg _) hε
    have c5 : ‖O * u - u * O‖ * mnorm F ≤ ε * mnorm F := by
      rw [hu]
      exact mul_le_mul_of_nonneg_right (a2 t) (mnorm_nonneg _)
    have c6 : mnorm (u * F - F * u) ≤ 4 * ε * mnorm F := by linarith
    have c7 := pow_le_pow_left₀ (mnorm_nonneg _) c6 2
    rw [mul_pow, mnorm_sq F] at c7
    rw [e1, ← mnorm_sq ((u * F - F * u) * (s t : Mat d)ᴴ), mnorm_mul_star]
    refine c7.trans (mul_le_mul_of_nonneg_right ?_ (msq_nonneg F))
    nlinarith
  have b5 : esqOne s F ≤ 16 * (Fintype.card σ * ε) * msq F := by
    calc esqOne s F ≤ ∑ _t : σ, 16 * ε * msq F := Finset.sum_le_sum fun t _ => b4 t
      _ = 16 * (Fintype.card σ * ε) * msq F := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have b6 := mul_lt_mul_of_pos_right hεl b1
  rw [← hF, b2, z0]
  linarith

end

end GroupApproximation.TwoTapes.Cheap
