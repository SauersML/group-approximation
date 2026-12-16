import GroupApproximation.TwoTapes.Frob
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Rounding a matrix to a unitary

If `x* x` is close to `1`, then `x` is close to a unitary matrix, with the errors measured in the plain
Frobenius norm and without any condition on `x`.

* `exists_diag`: a Hermitian matrix is diagonal in a unitary basis;
* `round_det_mul`, `round_det`: for invertible `x` there is a unitary `w` with `|w - x| ≤ |x* x - 1|`, also after
  multiplying both sides by any matrix; so the same holds for the operator norm;
* `exists_round`: for every `x`, with an arbitrarily small additional error.
-/

namespace GroupApproximation.TwoTapes.Lamps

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
    have h1 : f 0 = 2 * fsq (xᴴ * x - 1) := by simp [hf, hX]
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

end GroupApproximation.TwoTapes.Lamps
