import GroupApproximation.TwoTapes.Lamps.Round

/-!
# The part of a unitary near `-1`

For a unitary `U` let `J` have as columns the eigenvectors of `U + U*` with eigenvalue at most `0`.
Then `1 - 2 J J*` is a reflection, and it is as close to `U` as `U²` is to `1`.  The estimate is stated for
the products with an arbitrary matrix `Y`; so it serves the normalised Hilbert--Schmidt norm and the operator
norm at the same time.

* `exists_reflection`: the statement above;
* `fsq_mul_iso_le`: multiplying on the right by an isometry does not increase the Frobenius norm.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem fsq_unit_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq ((U : Matrix n n ℂ) * M) = fsq M := fsq_iso_mul (unit_left U) M

theorem fsq_star_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq ((U : Matrix n n ℂ)ᴴ * M) = fsq M :=
  fsq_iso_mul (by rw [conjTranspose_conjTranspose]; exact unit_right U) M

theorem fsq_double {k h : Type*} [Fintype k] [Fintype h] (M : Matrix k h ℂ) : fsq (M + M) = 4 * fsq M := by
  rw [fsq_add, ← fsq_eq_ip]; ring

/-- Multiplying on the right by an isometry does not increase the Frobenius norm. -/
theorem fsq_mul_iso_le {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ} (hY : Yᴴ * Y = 1)
    (E : Matrix k n ℂ) : fsq (E * Y) ≤ fsq E := by
  have h1 : ip E (E * Y * Yᴴ) = fsq (E * Y) := by
    have h2 : (Eᴴ * (E * Y * Yᴴ)).trace = ((E * Y)ᴴ * (E * Y)).trace := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [fsq_eq_ip, ip, ip, h2]
  have h2 : fsq (E * Y * Yᴴ) = fsq (E * Y) := fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact hY) _
  have h3 := fsq_nonneg (E - E * Y * Yᴴ)
  rw [fsq_sub, h1, h2] at h3
  linarith

theorem fsq_iso_star_mul_le {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ}
    (hY : Yᴴ * Y = 1) (E : Matrix n k ℂ) : fsq (Yᴴ * E) ≤ fsq E := by
  rw [← fsq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, ← fsq_conjTranspose E]
  exact fsq_mul_iso_le hY Eᴴ

/-- `U - U*` and `U² - 1` have the same size on every matrix. -/
theorem fsq_sub_star_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq (((U : Matrix n n ℂ) - (U : Matrix n n ℂ)ᴴ) * M)
      = fsq (((U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1) * M) := by
  rw [← fsq_unit_mul U (((U : Matrix n n ℂ) - (U : Matrix n n ℂ)ᴴ) * M), ← Matrix.mul_assoc, Matrix.mul_sub,
    unit_right]

/-- **The part near `-1`.** -/
theorem exists_reflection (U : unitaryGroup n ℂ) : ∃ (k : ℕ) (J : Matrix n (Fin k) ℂ), Jᴴ * J = 1 ∧
    ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ), fsq ((1 - J * Jᴴ - J * Jᴴ - (U : Matrix n n ℂ)) * Y)
      ≤ fsq (((U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1) * Y) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Matrix n n ℂ, K = (U : Matrix n n ℂ) + (U : Matrix n n ℂ)ᴴ := ⟨_, rfl⟩
  have hKh : K.IsHermitian := by
    rw [hK, IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  obtain ⟨W, κ, hW⟩ := exists_diag hKh
  let e := Fintype.equivFin {i : n // κ i ≤ 0}
  let g : Fin (Fintype.card {i : n // κ i ≤ 0}) → n := fun a => (e.symm a).1
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  obtain ⟨J, hJ⟩ : ∃ J : Matrix n (Fin (Fintype.card {i : n // κ i ≤ 0})) ℂ,
      J = (W : Matrix n n ℂ).submatrix id g := ⟨_, rfl⟩
  have hJJ : Jᴴ * J = 1 := by
    have h1 : Jᴴ * J = ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)).submatrix g g := by
      rw [hJ]; ext a b; rfl
    rw [h1, unit_left, submatrix_one g hg]
  let q : n → ℂ := fun i => if κ i ≤ 0 then 1 else 0
  let s : n → ℝ := fun i => if κ i ≤ 0 then -1 else 1
  -- the projection `J J*`, in the basis `W`
  have hP : J * Jᴴ = (W : Matrix n n ℂ) * diagonal q * (W : Matrix n n ℂ)ᴴ := by
    ext i j
    have h1 : (J * Jᴴ) i j = ∑ t : {i : n // κ i ≤ 0}, (W : Matrix n n ℂ) i t.1 * star ((W : Matrix n n ℂ) j t.1) := by
      rw [hJ, Matrix.mul_apply]
      exact e.symm.sum_comp fun t : {i : n // κ i ≤ 0} => (W : Matrix n n ℂ) i t.1 * star ((W : Matrix n n ℂ) j t.1)
    have h2 : ∑ l ∈ Finset.univ.filter (fun l => κ l ≤ 0), (W : Matrix n n ℂ) i l * star ((W : Matrix n n ℂ) j l)
        = ∑ t : {i : n // κ i ≤ 0}, (W : Matrix n n ℂ) i t.1 * star ((W : Matrix n n ℂ) j t.1) :=
      Finset.sum_subtype _ (fun l => by simp) fun l => (W : Matrix n n ℂ) i l * star ((W : Matrix n n ℂ) j l)
    rw [h1, ← h2, Finset.sum_filter, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
    by_cases hl : κ l ≤ 0
    · simp [q, hl]
    · simp [q, hl]
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℂ, V = 1 - J * Jᴴ - J * Jᴴ := ⟨_, rfl⟩
  have hVW : V * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal fun i => (s i : ℂ) := by
    have h1 : (diagonal fun i => (s i : ℂ)) = (1 : Matrix n n ℂ) - diagonal q - diagonal q := by
      rw [← diagonal_one, diagonal_sub, diagonal_sub]
      congr 1; ext i
      show ((s i : ℝ) : ℂ) = 1 - q i - q i
      by_cases hi : κ i ≤ 0
      · simp only [s, q, if_pos hi]; push_cast; ring
      · simp only [s, q, if_neg hi]; push_cast; ring
    have h2 : J * Jᴴ * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal q := by
      rw [hP, Matrix.mul_assoc, unit_left, Matrix.mul_one]
    rw [hV, h1, Matrix.sub_mul, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
  refine ⟨_, J, hJJ, fun {h} _ Y => ?_⟩
  rw [← hV]
  obtain ⟨D, hD⟩ : ∃ D : Matrix n n ℂ, D = (U : Matrix n n ℂ) - (U : Matrix n n ℂ)ᴴ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = fsq (((U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1) * Y) := ⟨_, rfl⟩
  have hDY : fsq (D * Y) = z := by rw [hD, hz, fsq_sub_star_mul]
  -- the first difference, in the basis `W`
  have hfirst : 4 * fsq ((V + V - K) * Y) ≤ 4 * z := by
    have h1 : (V + V - K + (V + V - K)) * (W : Matrix n n ℂ)
        = (W : Matrix n n ℂ) * diagonal fun i => ((2 * (2 * s i - κ i) : ℝ) : ℂ) := by
      have h2 : (diagonal fun i => ((2 * (2 * s i - κ i) : ℝ) : ℂ))
          = (diagonal fun i => (s i : ℂ)) + (diagonal fun i => (s i : ℂ)) - (diagonal fun i => (κ i : ℂ))
            + ((diagonal fun i => (s i : ℂ)) + (diagonal fun i => (s i : ℂ)) - (diagonal fun i => (κ i : ℂ))) := by
        rw [diagonal_add, diagonal_sub, diagonal_add]
        congr 1; ext i
        show ((2 * (2 * s i - κ i) : ℝ) : ℂ)
          = (s i : ℂ) + (s i : ℂ) - (κ i : ℂ) + ((s i : ℂ) + (s i : ℂ) - (κ i : ℂ))
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [h2, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul, hVW, hW]
      simp only [Matrix.mul_add, Matrix.mul_sub]
    have h3 : (1 + 1 + 1 + 1 - K * K) * (W : Matrix n n ℂ)
        = (W : Matrix n n ℂ) * diagonal fun i => ((4 - κ i * κ i : ℝ) : ℂ) := by
      have h2 : (diagonal fun i => ((4 - κ i * κ i : ℝ) : ℂ))
          = (1 : Matrix n n ℂ) + 1 + 1 + 1 - (diagonal fun i => (κ i : ℂ)) * (diagonal fun i => (κ i : ℂ)) := by
        rw [← diagonal_one, diagonal_add, diagonal_add, diagonal_add, diagonal_mul_diagonal, diagonal_sub]
        congr 1; ext i
        show ((4 - κ i * κ i : ℝ) : ℂ) = 1 + 1 + 1 + 1 - (κ i : ℂ) * (κ i : ℂ)
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have h4 : K * K * (W : Matrix n n ℂ)
          = (W : Matrix n n ℂ) * ((diagonal fun i => (κ i : ℂ)) * (diagonal fun i => (κ i : ℂ))) := by
        rw [Matrix.mul_assoc, hW, ← Matrix.mul_assoc, hW, Matrix.mul_assoc]
      rw [h2, Matrix.sub_mul, h4]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    have hY : Y = (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * Y) := by
      rw [← Matrix.mul_assoc, unit_right, Matrix.one_mul]
    have h5 : fsq ((V + V - K + (V + V - K)) * Y) ≤ fsq ((1 + 1 + 1 + 1 - K * K) * Y) := by
      rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc (1 + 1 + 1 + 1 - K * K), h1, h3, Matrix.mul_assoc,
        Matrix.mul_assoc, fsq_unit_mul, fsq_unit_mul]
      refine fsq_diag_mul_le (fun i => ?_) _
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hi : κ i ≤ 0
      · have h6 : s i = -1 := if_pos hi
        rw [h6, show (4 - κ i * κ i : ℝ) = (2 - κ i) * (2 + κ i) by ring,
          show (2 * (2 * (-1) - κ i) : ℝ) = (-2) * (2 + κ i) by ring, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_neg, abs_two, abs_of_nonneg (by linarith)]; linarith
      · have h6 : s i = 1 := if_neg hi
        have h7 : 0 < κ i := not_le.1 hi
        rw [h6, show (4 - κ i * κ i : ℝ) = (2 + κ i) * (2 - κ i) by ring,
          show (2 * (2 * 1 - κ i) : ℝ) = 2 * (2 - κ i) by ring, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_two, abs_of_nonneg (by linarith)]; linarith
    -- `4 - K²` is minus the square of `U - U*`
    have h8 : (1 + 1 + 1 + 1 - K * K) * Y = -(D * (D * Y)) := by
      have h9 : (1 + 1 + 1 + 1 - K * K : Matrix n n ℂ) = -(D * D) := by
        rw [hK, hD]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, unit_left, unit_right]
        abel
      rw [h9, Matrix.neg_mul, Matrix.mul_assoc]
    have h10 : fsq (D * (D * Y)) ≤ 4 * fsq (D * Y) := by
      conv_lhs => rw [hD, Matrix.sub_mul]
      refine (fsq_sub_le _ _).trans_eq ?_
      rw [fsq_unit_mul, fsq_star_mul, hD]; ring
    rw [Matrix.add_mul, fsq_double, h8, fsq_neg] at h5
    rw [hDY] at h10
    exact h5.trans h10
  -- the second difference
  have h1 : (V - (U : Matrix n n ℂ)) * Y + (V - (U : Matrix n n ℂ)) * Y = (V + V - K) * Y - D * Y := by
    rw [hK, hD]; simp only [Matrix.sub_mul, Matrix.add_mul]; abel
  have h2 := fsq_sub_le ((V + V - K) * Y) (D * Y)
  rw [← h1, fsq_double, hDY] at h2
  rw [← hz]
  linarith

end

end GroupApproximation.TwoTapes.Lamps
