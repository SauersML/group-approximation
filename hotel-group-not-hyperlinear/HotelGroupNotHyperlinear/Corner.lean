/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices

/-!
# The part near `-1`

Let `c` be a central element with square `1`, and let `φ` give a unitary matrix for each group element, with small errors in the
products.  Then `φ c` is close to a reflection.  Its eigenspace for `-1` is nearly kept by all `φ g`, so the compressions to this
space can be rounded to unitary matrices.  They form a model in which the matrix of `c` is near `-1`.

* `Lamps.exists_round`: a square matrix `x` is close to a unitary one if `x* x` is close to `1`;
* `Lamps.exists_model`: the model on the part near `-1`, for errors that are small on average;
* `Lamps.exists_model_op`: the same for the operator norm;
* `Lamps.AwayOp.center`: if no good enough model for the operator norm has the matrix of `c` near `-1`, then in every good enough
  model the matrices of `c` and `1` are close.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## Rounding -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Matrix

open scoped ComplexOrder

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem unit_left (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.1 U.2

theorem unit_right (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 U.2

/-- A Hermitian matrix is diagonal in a unitary basis. -/
theorem exists_diag {K : Matrix n n ℂ} (hK : K.IsHermitian) : ∃ (W : unitaryGroup n ℂ) (κ : n → ℝ),
    K * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal fun i => (κ i : ℂ) := by
  obtain ⟨W, hW⟩ : ∃ W : unitaryGroup n ℂ, W = hK.eigenvectorUnitary := ⟨_, rfl⟩
  have h1 : K = (W : Matrix n n ℂ) * (diagonal fun i => (hK.eigenvalues i : ℂ)) * (W : Matrix n n ℂ)ᴴ := by
    rw [hW]; exact hK.spectral_theorem
  refine ⟨W, hK.eigenvalues, ?_⟩
  calc K * (W : Matrix n n ℂ)
      = (W : Matrix n n ℂ) * (diagonal fun i => (hK.eigenvalues i : ℂ)) * (W : Matrix n n ℂ)ᴴ
          * (W : Matrix n n ℂ) := congrArg (· * (W : Matrix n n ℂ)) h1
    _ = _ := by rw [Matrix.mul_assoc, unit_left, Matrix.mul_one]

/-- A diagonal matrix with smaller entries gives a smaller product. -/
theorem fsq_diag_mul_le {h : Type*} [Fintype h] {a b : n → ℂ} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (M : Matrix n h ℂ) :
    fsq (diagonal a * M) ≤ fsq (diagonal b * M) := by
  unfold fsq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [diagonal_mul, diagonal_mul, norm_mul, norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hab i) (norm_nonneg _)) 2

/-- An invertible matrix is as close to a unitary as `x* x` is to `1`, on every matrix `Y`. -/
theorem round_det_mul (x : Matrix n n ℂ) (hx : x.det ≠ 0) : ∃ w : unitaryGroup n ℂ,
    ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ), fsq (((w : Matrix n n ℂ) - x) * Y) ≤ fsq ((xᴴ * x - 1) * Y) := by
  obtain ⟨W, μ, hW⟩ := exists_diag (isHermitian_conjTranspose_mul_self x)
  obtain ⟨y, hy⟩ : ∃ y : Matrix n n ℂ, y = x * (W : Matrix n n ℂ) := ⟨_, rfl⟩
  have hyy : yᴴ * y = diagonal fun i => (μ i : ℂ) := by
    rw [hy, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hW, ← Matrix.mul_assoc, unit_left,
      Matrix.one_mul]
  have hydet : y.det ≠ 0 := by
    have h1 := congrArg det (unit_left W)
    rw [det_mul, det_one] at h1
    rw [hy, det_mul]
    exact mul_ne_zero hx (right_ne_zero_of_mul_eq_one h1)
  have hμ : ∀ i, 0 < μ i := by
    intro i
    have h1 := posSemidef_conjTranspose_mul_self y
    rw [hyy] at h1
    have h2 : (0 : ℝ) ≤ μ i := by exact_mod_cast posSemidef_diagonal_iff.1 h1 i
    have h3 : ∏ i, (μ i : ℂ) ≠ 0 := by
      rw [← det_diagonal, ← hyy, det_mul, det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.2 hydet) hydet
    have h4 : (μ i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.1 h3 i (Finset.mem_univ i)
    exact lt_of_le_of_ne h2 fun h5 => h4 (by rw [← h5]; exact Complex.ofReal_zero)
  have hs : ∀ i, √(μ i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hμ i)).ne'
  -- the unitary factor, in the basis `W`
  obtain ⟨v, hv⟩ : ∃ v : Matrix n n ℂ, v = y * diagonal fun i => (((√(μ i))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hvv : vᴴ * v = 1 := by
    rw [hv, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, hyy, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    have h1 : (√(μ i))⁻¹ * (μ i * (√(μ i))⁻¹) = 1 := by
      have h2 := Real.mul_self_sqrt (hμ i).le
      calc (√(μ i))⁻¹ * (μ i * (√(μ i))⁻¹) = (√(μ i))⁻¹ * (√(μ i) * √(μ i) * (√(μ i))⁻¹) := by rw [h2]
        _ = 1 := by have := hs i; field_simp
    show star (((√(μ i))⁻¹ : ℝ) : ℂ) * ((μ i : ℂ) * (((√(μ i))⁻¹ : ℝ) : ℂ)) = 1
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast h1
  have hyv : y = v * diagonal fun i => ((√(μ i) : ℝ) : ℂ) := by
    rw [hv, Matrix.mul_assoc, diagonal_mul_diagonal]
    have h1 : (fun i => (((√(μ i))⁻¹ : ℝ) : ℂ) * ((√(μ i) : ℝ) : ℂ)) = fun _ => 1 := by
      ext i
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hs i), Complex.ofReal_one]
    rw [h1, diagonal_one, Matrix.mul_one]
  refine ⟨⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹, ?_⟩
  have h1 : (((⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) - x)
      * (W : Matrix n n ℂ) = v * diagonal fun i => ((1 - √(μ i) : ℝ) : ℂ) := by
    have h2 : ((⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ)
        = v * (W : Matrix n n ℂ)ᴴ := rfl
    have h3 : (diagonal fun i => ((1 - √(μ i) : ℝ) : ℂ))
        = (1 : Matrix n n ℂ) - diagonal fun i => ((√(μ i) : ℝ) : ℂ) := by
      rw [← diagonal_one, diagonal_sub]
      congr 1; ext i
      show ((1 - √(μ i) : ℝ) : ℂ) = 1 - ((√(μ i) : ℝ) : ℂ)
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [h2, Matrix.sub_mul, Matrix.mul_assoc, unit_left, Matrix.mul_one, ← hy, h3, Matrix.mul_sub, Matrix.mul_one,
      ← hyv]
  have h4 : (W : Matrix n n ℂ)ᴴ * (xᴴ * x - 1) * (W : Matrix n n ℂ) = diagonal fun i => ((μ i - 1 : ℝ) : ℂ) := by
    have h3 : (diagonal fun i => ((μ i - 1 : ℝ) : ℂ))
        = (diagonal fun i => (μ i : ℂ)) - (1 : Matrix n n ℂ) := by
      rw [← diagonal_one, diagonal_sub]
      congr 1; ext i
      show ((μ i - 1 : ℝ) : ℂ) = (μ i : ℂ) - 1
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [Matrix.mul_assoc, Matrix.sub_mul, hW, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, unit_left,
      Matrix.one_mul, h3]
  have h5 : ∀ i, ‖((1 - √(μ i) : ℝ) : ℂ)‖ ≤ ‖((μ i - 1 : ℝ) : ℂ)‖ := fun i => by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h6 : 0 ≤ √(μ i) := Real.sqrt_nonneg _
    have h7 : μ i - 1 = (√(μ i) - 1) * (√(μ i) + 1) := by
      have := Real.mul_self_sqrt (hμ i).le
      linarith
    rw [h7, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ √(μ i) + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  intro h _ Y
  have hY : Y = (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * Y) := by
    rw [← Matrix.mul_assoc, unit_right, Matrix.one_mul]
  have h6 : (((⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) - x) * Y
      = v * ((diagonal fun i => ((1 - √(μ i) : ℝ) : ℂ)) * ((W : Matrix n n ℂ)ᴴ * Y)) := by
    rw [← Matrix.mul_assoc v, ← h1, Matrix.mul_assoc _ (W : Matrix n n ℂ), ← hY]
  have h7 : (W : Matrix n n ℂ)ᴴ * ((xᴴ * x - 1) * Y)
      = (diagonal fun i => ((μ i - 1 : ℝ) : ℂ)) * ((W : Matrix n n ℂ)ᴴ * Y) := by
    rw [← h4, Matrix.mul_assoc _ (W : Matrix n n ℂ), ← hY, Matrix.mul_assoc]
  rw [h6, fsq_iso_mul hvv, ← fsq_iso_mul (L := (W : Matrix n n ℂ)ᴴ)
    (by rw [conjTranspose_conjTranspose]; exact unit_right W) ((xᴴ * x - 1) * Y), h7]
  exact fsq_diag_mul_le h5 _

/-- An invertible matrix is as close to a unitary as `x* x` is to `1`. -/
theorem round_det (x : Matrix n n ℂ) (hx : x.det ≠ 0) :
    ∃ w : unitaryGroup n ℂ, fsq ((w : Matrix n n ℂ) - x) ≤ fsq (xᴴ * x - 1) := by
  obtain ⟨w, hw⟩ := round_det_mul x hx
  have h := hw (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.mul_one] at h
  exact ⟨w, h⟩

omit [DecidableEq n] in
theorem continuous_fsq : Continuous fun M : Matrix n n ℂ => fsq M := by
  unfold fsq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).norm).pow 2

/-- **Rounding.**  Every square matrix is close to a unitary one if `x* x` is close to `1`. -/
theorem exists_round (x : Matrix n n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : unitaryGroup n ℂ, fsq ((w : Matrix n n ℂ) - x) ≤ 2 * fsq (xᴴ * x - 1) + δ := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Matrix n n ℂ, X = fun t : ℝ => x + (t : ℂ) • (1 : Matrix n n ℂ) := ⟨_, rfl⟩
  have hXc : Continuous X := by
    rw [hX]; exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t : ℝ => 2 * fsq ((X t)ᴴ * X t - 1) + 2 * fsq ((t : ℂ) • (1 : Matrix n n ℂ)) :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact (continuous_const.mul (continuous_fsq.comp ((hXc.matrix_conjTranspose.matrix_mul hXc).sub
      continuous_const))).add (continuous_const.mul (continuous_fsq.comp
        (Complex.continuous_ofReal.smul continuous_const)))
  have hf0 : f 0 < 2 * fsq (xᴴ * x - 1) + δ := by
    have h1 : f 0 = 2 * fsq (xᴴ * x - 1) := by simp [hf, hX, fsq]
    rw [h1]; linarith
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hfc.tendsto 0).eventually (gt_mem_nhds hf0))
  -- only finitely many `t` are bad
  have hfin : {t : ℝ | (X t).det = 0}.Finite := by
    have h1 : ((-x).charpoly.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    refine (h1.preimage Complex.ofReal_injective.injOn).subset fun t ht => ?_
    have h2 : (-x).charpoly.eval (t : ℂ) = 0 := by
      rw [eval_charpoly, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal, add_comm]
      rw [Set.mem_setOf_eq, hX] at ht
      exact ht
    show (t : ℂ) ∈ ((-x).charpoly.roots.toFinset : Set ℂ)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic (-x)).ne_zero]
    exact h2
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((Set.Ioo_infinite hη).sdiff hfin).nonempty
  obtain ⟨w, hw⟩ := round_det (X t) ht3
  refine ⟨w, ?_⟩
  have h1 : f t < 2 * fsq (xᴴ * x - 1) + δ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1]; exact ht2)
  have h2 : (w : Matrix n n ℂ) - x = ((w : Matrix n n ℂ) - X t) + (t : ℂ) • (1 : Matrix n n ℂ) := by
    rw [hX]
    show (w : Matrix n n ℂ) - x = (w : Matrix n n ℂ) - (x + (t : ℂ) • 1) + (t : ℂ) • 1
    rw [← sub_sub, sub_add_cancel]
  rw [h2]
  refine (fsq_add_le _ _).trans ?_
  rw [hf] at h1
  dsimp only at h1
  linarith

end

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## Reflections -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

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

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## The cut, for the average -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Matrix

open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `E` is small on every isometric copy of the space of dimension `k`. -/
def Small (k : ℕ) (r : ℝ) (E : Matrix n n ℂ) : Prop :=
  ∀ Y : Matrix n (Fin k) ℂ, Yᴴ * Y = 1 → fsq (E * Y) ≤ r * k

theorem small_of_fsq {k : ℕ} {r : ℝ} {E : Matrix n n ℂ} (h : fsq E ≤ r * k) : Small k r E :=
  fun _ hY => (fsq_mul_iso_le hY E).trans h

variable {G : Type} [Group G]

/-- The error of `φ` at the product of `a` and `b`. -/
def err (φ : G → unitaryGroup n ℂ) (a b : G) : Matrix n n ℂ :=
  (φ (a * b) : Matrix n n ℂ) - (φ a : Matrix n n ℂ) * (φ b : Matrix n n ℂ)

theorem unit_mul_iso (U : unitaryGroup n ℂ) {m : Type*} [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ}
    (hY : Yᴴ * Y = 1) : ((U : Matrix n n ℂ) * Y)ᴴ * ((U : Matrix n n ℂ) * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, unit_left, Matrix.one_mul, hY]

/-- The distance of `φ 1` from the identity is the error at `1 * 1`. -/
theorem fsq_one_sub_mul (φ : G → unitaryGroup n ℂ) {h : Type*} [Fintype h] (Y : Matrix n h ℂ) :
    fsq (((φ 1 : Matrix n n ℂ) - 1) * Y) = fsq (err φ 1 1 * Y) := by
  have h1 : err φ 1 1 = -((φ 1 : Matrix n n ℂ) * ((φ 1 : Matrix n n ℂ) - 1)) := by
    rw [err, mul_one, Matrix.mul_sub, Matrix.mul_one, neg_sub]
  rw [h1, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, fsq_unit_mul]

/-- The square of the matrix of an involution is close to `1`. -/
theorem fsq_sq_sub_mul (φ : G → unitaryGroup n ℂ) {c : G} (hc : c * c = 1) {h : Type*} [Fintype h]
    (Y : Matrix n h ℂ) : fsq (((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y)
      ≤ 2 * fsq (err φ 1 1 * Y) + 2 * fsq (err φ c c * Y) := by
  have h1 : ((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y
      = ((φ 1 : Matrix n n ℂ) - 1) * Y - err φ c c * Y := by
    rw [← Matrix.sub_mul, err, hc]; congr 1; abel
  rw [h1, ← fsq_one_sub_mul]
  exact fsq_sub_le _ _

/-- The columns of `J` are an orthonormal basis of a space on which `φ c` is near `-1`, and `φ c` is near `1`
on the complement. -/
structure Cut (φ : G → unitaryGroup n ℂ) (c : G) {k : ℕ} (J : Matrix n (Fin k) ℂ) : Prop where
  iso : Jᴴ * J = 1
  near : ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ),
    fsq ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * Y)
      ≤ fsq (((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y)

theorem exists_cut (φ : G → unitaryGroup n ℂ) (c : G) : ∃ (k : ℕ) (J : Matrix n (Fin k) ℂ), Cut φ c J := by
  obtain ⟨k, J, h1, h2⟩ := exists_reflection (φ c)
  exact ⟨k, J, h1, h2⟩

namespace Cut

variable {φ : G → unitaryGroup n ℂ} {c : G} {k : ℕ} {J : Matrix n (Fin k) ℂ} {r : ℝ}

/-- The compression of `φ g`. -/
def comp (_ : Cut φ c J) (g : G) : Matrix (Fin k) (Fin k) ℂ := Jᴴ * ((φ g : Matrix n n ℂ) * J)

/-- What `φ g` moves out of the part. -/
def leak (_ : Cut φ c J) (g : G) : Matrix n (Fin k) ℂ :=
  (φ g : Matrix n n ℂ) * J - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J))

/-- The reflection is close to `φ c`. -/
theorem near_le (C : Cut φ c J) (hc : c * c = 1) (h1 : Small k r (err φ 1 1)) (h2 : Small k r (err φ c c))
    {Y : Matrix n (Fin k) ℂ} (hY : Yᴴ * Y = 1) :
    fsq ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * Y) ≤ 4 * (r * k) := by
  have h3 := (C.near Y).trans (fsq_sq_sub_mul φ hc Y)
  linarith [h1 Y hY, h2 Y hY]

theorem reflect (C : Cut φ c J) : (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J
    = -J - (φ c : Matrix n n ℂ) * J := by
  have h1 : J * Jᴴ * J = J := by rw [Matrix.mul_assoc, C.iso, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, h1, Matrix.one_mul]; abel

/-- Twice the leak, as a sum of three errors; here `c` commutes with `g`. -/
theorem leak_double (C : Cut φ c J) {g : G} (hg : c * g = g * c) :
    C.leak g + C.leak g = (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
        - (φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)
          + (err φ g c - err φ c g) * J := by
  have e1 : (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
      = (φ g : Matrix n n ℂ) * J - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J)) - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J))
        - (φ c : Matrix n n ℂ) * ((φ g : Matrix n n ℂ) * J) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have e2 : (err φ g c - err φ c g) * J = (φ c : Matrix n n ℂ) * ((φ g : Matrix n n ℂ) * J)
      - (φ g : Matrix n n ℂ) * ((φ c : Matrix n n ℂ) * J) := by
    rw [err, err, hg]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e1, e2, C.reflect, leak, Matrix.mul_sub, Matrix.mul_neg]
  abel

/-- Because `c` is central, little is moved out of the part. -/
theorem leak_le (C : Cut φ c J) (hc : c * c = 1) {g : G} (hg : c * g = g * c) (h1 : Small k r (err φ 1 1))
    (h2 : Small k r (err φ c c)) (h3 : Small k r (err φ c g)) (h4 : Small k r (err φ g c)) :
    fsq (C.leak g) ≤ 10 * (r * k) := by
  have e3 := C.leak_double hg
  have b1 := C.near_le hc h1 h2 (unit_mul_iso (φ g) C.iso)
  have b2 := C.near_le hc h1 h2 C.iso
  have b3 : fsq ((err φ g c - err φ c g) * J) ≤ 4 * (r * k) := by
    rw [Matrix.sub_mul]
    linarith [fsq_sub_le (err φ g c * J) (err φ c g * J), h4 J C.iso, h3 J C.iso]
  have b4 := fsq_add_le ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
      - (φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)) ((err φ g c - err φ c g) * J)
  have b5 := fsq_sub_le ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J))
    ((φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J))
  rw [fsq_unit_mul] at b5
  rw [← e3, fsq_double] at b4
  linarith

theorem gram_eq (C : Cut φ c J) (g : G) :
    (C.comp g)ᴴ * C.comp g - 1 = -(Jᴴ * ((φ g : Matrix n n ℂ)ᴴ * C.leak g)) := by
  have h2 : Jᴴ * ((φ g : Matrix n n ℂ)ᴴ * ((φ g : Matrix n n ℂ) * J)) = 1 := by
    rw [← Matrix.mul_assoc (φ g : Matrix n n ℂ)ᴴ, unit_left, Matrix.one_mul, C.iso]
  rw [leak, Matrix.mul_sub, Matrix.mul_sub, h2, neg_sub, comp, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The compressions are nearly unitary. -/
theorem gram_le (C : Cut φ c J) (g : G) : fsq ((C.comp g)ᴴ * C.comp g - 1) ≤ fsq (C.leak g) := by
  rw [C.gram_eq g, fsq_neg]
  exact (fsq_iso_star_mul_le C.iso _).trans_eq (fsq_star_mul _ _)

theorem comp_mul_eq (C : Cut φ c J) (g h : G) : C.comp (g * h) - C.comp g * C.comp h
    = Jᴴ * (err φ g h * J) + Jᴴ * ((φ g : Matrix n n ℂ) * C.leak h) := by
  rw [comp, comp, comp, leak, err]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- The compressions are nearly multiplicative. -/
theorem comp_mul_le (C : Cut φ c J) (g h : G) : fsq (C.comp (g * h) - C.comp g * C.comp h)
    ≤ 2 * fsq (err φ g h * J) + 2 * fsq (C.leak h) := by
  rw [C.comp_mul_eq g h]
  refine (fsq_add_le _ _).trans ?_
  have h2 := fsq_iso_star_mul_le C.iso (err φ g h * J)
  have h3 := fsq_iso_star_mul_le C.iso ((φ g : Matrix n n ℂ) * C.leak h)
  rw [fsq_unit_mul] at h3
  linarith

/-- Multiplying on the right by a compression does not increase the norm. -/
theorem mul_comp_le (C : Cut φ c J) (g : G) (M : Matrix (Fin k) (Fin k) ℂ) : fsq (M * C.comp g) ≤ fsq M := by
  have h1 : M * C.comp g = M * Jᴴ * (φ g : Matrix n n ℂ) * J := by
    rw [comp]; simp only [Matrix.mul_assoc]
  rw [h1]
  refine (fsq_mul_iso_le C.iso _).trans_eq ?_
  rw [fsq_mul_coiso (unit_right (φ g)), fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso)]

theorem comp_center_eq (C : Cut φ c J) :
    C.comp c + 1 = -(Jᴴ * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)) := by
  rw [C.reflect, comp, Matrix.mul_sub, Matrix.mul_neg, C.iso]; abel

/-- On the part, `c` is near `-1`. -/
theorem comp_center_le (C : Cut φ c J) (hc : c * c = 1) (h1 : Small k r (err φ 1 1))
    (h2 : Small k r (err φ c c)) : fsq (C.comp c + 1) ≤ 4 * (r * k) := by
  rw [C.comp_center_eq, fsq_neg]
  exact (fsq_iso_star_mul_le C.iso _).trans (C.near_le hc h1 h2 C.iso)

/-- **The cut.**  One map `ψ` into the unitaries of the part serves all finite sets of products. -/
theorem exists_model (C : Cut φ c J) (hc : c * c = 1) (hcen : ∀ g, c * g = g * c) (hr : 0 < r) (hk : 0 < k) :
    ∃ ψ : G → unitaryGroup (Fin k) ℂ, ∀ F : Finset G, 1 ∈ F → c ∈ F →
      (∀ a ∈ F, ∀ b ∈ F, Small k r (err φ a b)) →
        (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → fsq (err ψ g h) ≤ 340 * (r * k)) ∧
          fsq ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) ≤ 50 * (r * k) := by
  have hrk : 0 < r * k := mul_pos hr (Nat.cast_pos.2 hk)
  choose ψ hψ using fun g => exists_round (C.comp g) hrk
  refine ⟨ψ, fun F h1 hcF hF => ?_⟩
  have hround : ∀ g ∈ F, fsq ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) ≤ 21 * (r * k) := fun g hg => by
    have h2 := C.leak_le hc (hcen g) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF g hg) (hF g hg c hcF)
    linarith [hψ g, C.gram_le g]
  constructor
  · intro g hg h hh hgh
    have h2 := C.leak_le hc (hcen h) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF h hh) (hF h hh c hcF)
    have h3 := (C.comp_mul_le g h).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hF g hg h hh J C.iso) zero_le_two)
        (mul_le_mul_of_nonneg_left h2 zero_le_two))
    have e : err ψ g h = ((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)
          + (C.comp (g * h) - C.comp g * C.comp h))
        - (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * C.comp h
          + (ψ g : Matrix (Fin k) (Fin k) ℂ) * ((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h)) := by
      rw [err, Matrix.sub_mul, Matrix.mul_sub]; abel
    have h4 := fsq_add_le ((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h))
      (C.comp (g * h) - C.comp g * C.comp h)
    have h5 := fsq_add_le (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * C.comp h)
      ((ψ g : Matrix (Fin k) (Fin k) ℂ) * ((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h))
    have h6 := C.mul_comp_le h ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g)
    rw [fsq_unit_mul] at h5
    rw [e]
    refine (fsq_sub_le _ _).trans ?_
    linarith [hround g hg, hround h hh, hround (g * h) hgh]
  · have h2 : (ψ c : Matrix (Fin k) (Fin k) ℂ) + 1
        = ((ψ c : Matrix (Fin k) (Fin k) ℂ) - C.comp c) + (C.comp c + 1) := by abel
    rw [h2]
    refine (fsq_add_le _ _).trans ?_
    linarith [hround c hcF, C.comp_center_le hc (hF 1 h1 1 h1) (hF c hcF c hcF)]

end Cut

end

end HotelGroupNotHyperlinear.Proof.Lamps

end

/-! ## The cut, for the operator norm -/

section

namespace HotelGroupNotHyperlinear.Proof.Lamps

open Matrix Filter

open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The operator norm, by columns -/

section Columns

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sum_norm_mulVec_le (E : Matrix n n ℂ) (v : n → ℂ) :
    ∑ i, ‖(E *ᵥ v) i‖ ^ 2 ≤ ‖E‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := E.l2_opNorm_mulVec v
  have h1 : ∑ i, ‖(E *ᵥ v) i‖ ^ 2 = ‖(WithLp.toLp 2 (E *ᵥ v) : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have h2 : ∑ i, ‖v i‖ ^ 2 = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem fsq_mul_le_norm {m : Type} [Fintype m] (E : Matrix n n ℂ) (Y : Matrix n m ℂ) :
    fsq (E * Y) ≤ ‖E‖ ^ 2 * fsq Y := by
  unfold fsq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖Y i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sum_norm_mulVec_le E fun i => Y i j

/-- An estimate for all columns is an estimate for the operator norm. -/
theorem norm_le_of_fsq {A : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ Y : Matrix n Unit ℂ, fsq (A * Y) ≤ t ^ 2 * fsq Y) : ‖A‖ ≤ t := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n Unit ℂ, Y = Matrix.of fun i _ => x i := ⟨_, rfl⟩
  have h1 := h Y
  have h2 : fsq (A * Y) = ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ fun i => x i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, fsq, hY]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  have h3 : fsq Y = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, fsq, hY]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [h2, h3, ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg ht (norm_nonneg _))

/-- `|E Y|² ≤ r |Y|²` for every column `Y`. -/
def OpSmall {m l : Type} [Fintype m] [Fintype l] (r : ℝ) (E : Matrix m l ℂ) : Prop :=
  ∀ Y : Matrix l Unit ℂ, fsq (E * Y) ≤ r * fsq Y

theorem opSmall_of_norm {t : ℝ} {E : Matrix n n ℂ} (h : ‖E‖ ≤ t) : OpSmall (t ^ 2) E := fun Y =>
  (fsq_mul_le_norm E Y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (fsq_nonneg Y))

theorem OpSmall.norm_le {r t : ℝ} (ht : 0 ≤ t) (hr : r ≤ t ^ 2) {E : Matrix n n ℂ} (h : OpSmall r E) : ‖E‖ ≤ t :=
  norm_le_of_fsq ht fun Y => (h Y).trans (mul_le_mul_of_nonneg_right hr (fsq_nonneg Y))

/-- If `x* x` is close to `1` in the operator norm, then `x` is invertible. -/
theorem det_ne_zero_of_gram {x : Matrix n n ℂ} {r : ℝ} (hr : r < 1) (h : OpSmall r (xᴴ * x - 1)) : x.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hxv⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n Unit ℂ, Y = Matrix.of fun i _ => v i := ⟨_, rfl⟩
  have h1 : x * Y = 0 := by
    ext i j
    rw [hY]
    exact congrFun hxv i
  have h2 := h Y
  rw [Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, Matrix.one_mul, zero_sub, fsq_neg] at h2
  have h3 : 0 < fsq Y := by
    refine lt_of_le_of_ne (fsq_nonneg Y) fun h4 => hv ?_
    ext i
    have h5 : ‖Y i ()‖ ^ 2 ≤ fsq Y := by
      have h6 : ‖Y i ()‖ ^ 2 = ∑ b : Unit, ‖Y i b‖ ^ 2 := by
        rw [Finset.univ_unique, Finset.sum_singleton]
      rw [h6]
      exact Finset.single_le_sum (f := fun a => ∑ b : Unit, ‖Y a b‖ ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← h4] at h5
    have h7 : Y i () = 0 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)
      |>.1 (le_antisymm h5 (sq_nonneg _)))
    rw [hY] at h7
    exact h7
  have h4 := mul_lt_mul_of_pos_right hr h3
  linarith

end Columns

/-! ### The cut -/

variable {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G]

namespace Cut

variable {φ : G → unitaryGroup n ℂ} {c : G} {k : ℕ} {J : Matrix n (Fin k) ℂ} {r : ℝ}

/-- The reflection is close to `φ c`. -/
theorem near_col (C : Cut φ c J) (hc : c * c = 1) (h1 : OpSmall r (err φ 1 1)) (h2 : OpSmall r (err φ c c)) :
    OpSmall (4 * r) (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) := fun Y => by
  have h3 := (C.near Y).trans (fsq_sq_sub_mul φ hc Y)
  linarith [h1 Y, h2 Y]

/-- Because `c` is central, little is moved out of the part. -/
theorem leak_col (C : Cut φ c J) (hc : c * c = 1) {g : G} (hg : c * g = g * c) (h1 : OpSmall r (err φ 1 1))
    (h2 : OpSmall r (err φ c c)) (h3 : OpSmall r (err φ c g)) (h4 : OpSmall r (err φ g c)) :
    OpSmall (10 * r) (C.leak g) := fun Y => by
  have hJ : fsq (J * Y) = fsq Y := fsq_iso_mul C.iso Y
  have hV := C.near_col hc h1 h2
  have e := C.leak_double hg
  obtain ⟨V, hVe⟩ : ∃ V : Matrix n n ℂ, V = 1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ) := ⟨_, rfl⟩
  rw [← hVe] at hV e
  have e1 : C.leak g * Y + C.leak g * Y = V * ((φ g : Matrix n n ℂ) * (J * Y))
      - (φ g : Matrix n n ℂ) * (V * (J * Y)) + (err φ g c * (J * Y) - err φ c g * (J * Y)) := by
    rw [← Matrix.add_mul, e]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
  have b1 := hV ((φ g : Matrix n n ℂ) * (J * Y))
  rw [fsq_unit_mul (φ g), hJ] at b1
  have b2 := hV (J * Y)
  rw [hJ] at b2
  have b3 := h4 (J * Y)
  rw [hJ] at b3
  have b4 := h3 (J * Y)
  rw [hJ] at b4
  have c1 := fsq_add_le (V * ((φ g : Matrix n n ℂ) * (J * Y)) - (φ g : Matrix n n ℂ) * (V * (J * Y)))
    (err φ g c * (J * Y) - err φ c g * (J * Y))
  rw [← e1, fsq_double] at c1
  have c2 := fsq_sub_le (V * ((φ g : Matrix n n ℂ) * (J * Y))) ((φ g : Matrix n n ℂ) * (V * (J * Y)))
  rw [fsq_unit_mul (φ g) (V * (J * Y))] at c2
  have c3 := fsq_sub_le (err φ g c * (J * Y)) (err φ c g * (J * Y))
  linarith

/-- The compressions are nearly unitary. -/
theorem gram_col (C : Cut φ c J) {g : G} (h : OpSmall r (C.leak g)) : OpSmall r ((C.comp g)ᴴ * C.comp g - 1) :=
  fun Y => by
    rw [C.gram_eq g, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, Matrix.mul_assoc]
    exact ((fsq_iso_star_mul_le C.iso _).trans_eq (fsq_star_mul _ _)).trans (h Y)

/-- The compressions do not increase lengths. -/
theorem comp_col_le (C : Cut φ c J) (g : G) (Y : Matrix (Fin k) Unit ℂ) : fsq (C.comp g * Y) ≤ fsq Y := by
  have h1 : C.comp g * Y = Jᴴ * ((φ g : Matrix n n ℂ) * (J * Y)) := by
    rw [comp]; simp only [Matrix.mul_assoc]
  rw [h1]
  refine (fsq_iso_star_mul_le C.iso _).trans_eq ?_
  rw [fsq_unit_mul, fsq_iso_mul C.iso]

/-- The compressions are nearly multiplicative. -/
theorem comp_mul_col (C : Cut φ c J) {g h : G} (h1 : OpSmall r (err φ g h)) (h2 : OpSmall (10 * r) (C.leak h)) :
    OpSmall (22 * r) (C.comp (g * h) - C.comp g * C.comp h) := fun Y => by
  have e : (C.comp (g * h) - C.comp g * C.comp h) * Y
      = Jᴴ * (err φ g h * (J * Y)) + Jᴴ * ((φ g : Matrix n n ℂ) * (C.leak h * Y)) := by
    rw [C.comp_mul_eq g h]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  have b1 := (fsq_iso_star_mul_le C.iso (err φ g h * (J * Y))).trans (h1 (J * Y))
  rw [fsq_iso_mul C.iso] at b1
  have b2 := fsq_iso_star_mul_le C.iso ((φ g : Matrix n n ℂ) * (C.leak h * Y))
  rw [fsq_unit_mul] at b2
  have b3 := fsq_add_le (Jᴴ * (err φ g h * (J * Y))) (Jᴴ * ((φ g : Matrix n n ℂ) * (C.leak h * Y)))
  rw [e]
  linarith [h2 Y]

/-- On the part, `c` is near `-1`. -/
theorem comp_center_col (C : Cut φ c J) (hc : c * c = 1) (h1 : OpSmall r (err φ 1 1))
    (h2 : OpSmall r (err φ c c)) : OpSmall (4 * r) (C.comp c + 1) := fun Y => by
  rw [C.comp_center_eq, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, Matrix.mul_assoc]
  have h3 := (fsq_iso_star_mul_le C.iso _).trans (C.near_col hc h1 h2 (J * Y))
  rwa [fsq_iso_mul C.iso] at h3

/-- **The cut, for the operator norm.**  One map `ψ` into the unitaries of the part serves all finite sets of
products. -/
theorem exists_model_op (C : Cut φ c J) (hc : c * c = 1) (hcen : ∀ g, c * g = g * c) (hr : 0 ≤ r) (hr1 : r ≤ 1 / 20) :
    ∃ ψ : G → unitaryGroup (Fin k) ℂ, ∀ F : Finset G, 1 ∈ F → c ∈ F →
      (∀ a ∈ F, ∀ b ∈ F, OpSmall r (err φ a b)) →
        (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → OpSmall (208 * r) (err ψ g h)) ∧
          OpSmall (28 * r) ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) := by
  have hex : ∀ g, ∃ w : unitaryGroup (Fin k) ℂ, (C.comp g).det ≠ 0 → ∀ Y : Matrix (Fin k) Unit ℂ,
      fsq (((w : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * Y) ≤ fsq (((C.comp g)ᴴ * C.comp g - 1) * Y) := by
    intro g
    by_cases h : (C.comp g).det = 0
    · exact ⟨1, fun h' => absurd h h'⟩
    · obtain ⟨w, hw⟩ := round_det_mul (C.comp g) h
      exact ⟨w, fun _ Y => hw Y⟩
  choose ψ hψ using hex
  refine ⟨ψ, fun F h1 hcF hF => ?_⟩
  have hleak : ∀ g ∈ F, OpSmall (10 * r) (C.leak g) := fun g hg =>
    C.leak_col hc (hcen g) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF g hg) (hF g hg c hcF)
  have hround : ∀ g ∈ F, OpSmall (10 * r) ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) := fun g hg Y =>
    (hψ g (det_ne_zero_of_gram (by linarith) (C.gram_col (hleak g hg))) Y).trans (C.gram_col (hleak g hg) Y)
  constructor
  · intro g hg h hh hgh Y
    have e : err ψ g h * Y = (((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)) * Y
          + (C.comp (g * h) - C.comp g * C.comp h) * Y)
        - (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * (C.comp h * Y)
          + (ψ g : Matrix (Fin k) (Fin k) ℂ) * (((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h) * Y)) := by
      rw [err]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have b1 := hround (g * h) hgh Y
    have b2 := C.comp_mul_col (hF g hg h hh) (hleak h hh) Y
    have b3 := (hround g hg (C.comp h * Y)).trans
      (mul_le_mul_of_nonneg_left (C.comp_col_le h Y) (by linarith : (0 : ℝ) ≤ 10 * r))
    have b4 := hround h hh Y
    have c1 := fsq_add_le (((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)) * Y)
      ((C.comp (g * h) - C.comp g * C.comp h) * Y)
    have c2 := fsq_add_le (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * (C.comp h * Y))
      ((ψ g : Matrix (Fin k) (Fin k) ℂ) * (((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h) * Y))
    rw [fsq_unit_mul] at c2
    rw [e]
    refine (fsq_sub_le _ _).trans ?_
    linarith
  · intro Y
    have e : ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) * Y
        = ((ψ c : Matrix (Fin k) (Fin k) ℂ) - C.comp c) * Y + (C.comp c + 1) * Y := by
      rw [← Matrix.add_mul]
      congr 1
      abel
    rw [e]
    refine (fsq_add_le _ _).trans ?_
    linarith [hround c hcF Y, C.comp_center_col hc (hF 1 h1 1 h1) (hF c hcF c hcF) Y]

end Cut

/-! ### An element that stays away from `-1` -/

/-- `c` is central, has square `1`, and no unitary matrices obey a certain finite part of the multiplication table,
up to a certain error in the operator norm, with the matrix of `c` as close to `-1`. -/
structure AwayOp (c : G) : Prop where
  sq : c * c = 1
  comm : ∀ g, c * g = g * c
  away : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ d : ℕ, d ≠ 0 → ∀ φ : G → unitaryGroup (Fin d) ℂ,
    (∀ a ∈ F, ∀ b ∈ F, ‖(φ (a * b) : Matrix (Fin d) (Fin d) ℂ)
      - (φ a : Matrix (Fin d) (Fin d) ℂ) * (φ b : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ) →
        ¬ ‖(φ c : Matrix (Fin d) (Fin d) ℂ) + 1‖ ≤ δ

variable {c : G}

/-- **The part near `-1` is zero** as soon as finitely many errors are small. -/
theorem AwayOp.no_cut (A : AwayOp c) : ∃ (F : Finset G) (r : ℝ), 0 < r ∧ 1 ∈ F ∧ c ∈ F ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ) {k : ℕ} {J : Matrix n (Fin k) ℂ},
      Cut φ c J → (∀ a ∈ F, ∀ b ∈ F, OpSmall r (err φ a b)) → k = 0 := by
  classical
  obtain ⟨F₀, δ, hδ, h⟩ := A.away
  have hF₀ : ∀ g ∈ F₀, g ∈ insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)) := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  have hr : 0 < min (1 / 20) (δ ^ 2 / 208) := lt_min (by norm_num) (by positivity)
  refine ⟨insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)), min (1 / 20) (δ ^ 2 / 208), hr,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  intro n _ _ φ k J C hF
  by_contra hk
  obtain ⟨ψ, hψ⟩ := C.exists_model_op A.sq A.comm hr.le (min_le_left _ _)
  obtain ⟨h1, h2⟩ := hψ _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hF
  have h3 : min (1 / 20) (δ ^ 2 / 208) ≤ δ ^ 2 / 208 := min_le_right _ _
  have h4 := sq_nonneg δ
  refine h k hk ψ (fun g hg g' hg' => ?_) (h2.norm_le hδ.le (by linarith))
  exact (h1 g (hF₀ g hg) g' (hF₀ g' hg') (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg'))))).norm_le hδ.le (by linarith)

/-- In operator norm the matrices of `c` and `1` are close. -/
theorem AwayOp.center (A : AwayOp c) {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, ‖err φ a b‖ ≤ δ) → ‖(φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)‖ ≤ ε := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := A.no_cut
  refine ⟨F, min √r (ε / 3), lt_min (Real.sqrt_pos.2 hr) (by positivity), ?_⟩
  intro n _ _ φ hφ
  obtain ⟨k, J, C⟩ := exists_cut φ c
  -- there is no part near `-1`
  have hk : k = 0 := h φ C fun a ha b hb => by
    have h1 := opSmall_of_norm ((hφ a ha b hb).trans (min_le_left _ _))
    rwa [Real.sq_sqrt hr.le] at h1
  subst hk
  have hJ : J * Jᴴ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  have b1 := opSmall_of_norm ((hφ 1 h1F 1 h1F).trans (min_le_right _ _))
  have b2 := opSmall_of_norm ((hφ _ hcF _ hcF).trans (min_le_right _ _))
  have h1 : ‖(φ 1 : Matrix n n ℂ) - 1‖ ≤ ε / 3 :=
    norm_le_of_fsq (by positivity) fun Y => (fsq_one_sub_mul φ Y).trans_le (b1 Y)
  have h2 : ‖1 - (φ c : Matrix n n ℂ)‖ ≤ 2 * (ε / 3) :=
    norm_le_of_fsq (by positivity) fun Y => by
      have h3 := (C.near Y).trans (fsq_sq_sub_mul φ A.sq Y)
      rw [hJ, sub_zero, sub_zero] at h3
      have h4 : (2 * (ε / 3)) ^ 2 * fsq Y = 4 * ((ε / 3) ^ 2 * fsq Y) := by ring
      rw [h4]
      linarith [b1 Y, b2 Y]
  have h3 : (φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)
      = -(1 - (φ c : Matrix n n ℂ)) - ((φ 1 : Matrix n n ℂ) - 1) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

end

end HotelGroupNotHyperlinear.Proof.Lamps

end
