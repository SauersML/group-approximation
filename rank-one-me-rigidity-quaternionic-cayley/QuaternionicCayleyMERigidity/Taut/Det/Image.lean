/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Det.Statement
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The determinant inequality for barycentres: the image of a matrix

Let `T` be a linear map on real square matrices that keeps positivity, the trace and the identity.
In orthonormal bases of eigenvectors of `A` and of `B` the map `T` is given by a doubly stochastic
matrix `weight T V W`. With the concavity of the logarithm this gives `det A ≤ det B` whenever
`B - T A` is positive semidefinite (`det_le_of_sub_posSemidef`). For `B = T A` this is
`DetOfImage`, and for `T = 1` it says that the determinant is monotone.

`DetOfImage` is known: it is the case of matrices of S. Nayak, *The Hadamard determinant
inequality - extensions to operators on a Hilbert space*, J. Funct. Anal. 274 (2018), 2978-3002
(arXiv:1704.05421), Corollary 4.16, on positive maps of finite von Neumann algebras that keep the
trace and the identity. For real matrices apply it to `X ↦ T ((X + Xᵀ) / 2)`.

Whether `det (T H) ≥ det H` holds for the map `T` of the Cayley plane is left undecided by Y. Ruan
(arXiv:2203.14418, (15) and p. 13); there the inequality for the mean Hessian is proved by
another way.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

universe u

/-- A mean of positive numbers is positive. -/
theorem mean_pos {n : Type u} [Fintype n] {D x : n → ℝ} (h0 : ∀ j, 0 ≤ D j)
    (h1 : ∑ j, D j = 1) (hx : ∀ j, 0 < x j) : 0 < ∑ j, D j * x j := by
  refine Finset.sum_pos' (fun j _ => mul_nonneg (h0 j) (hx j).le) ?_
  by_contra hne
  have h : ∀ j ∈ (Finset.univ : Finset n), D j = 0 := by
    intro j hj
    by_contra hj0
    exact hne ⟨j, hj, mul_pos (lt_of_le_of_ne (h0 j) (Ne.symm hj0)) (hx j)⟩
  rw [Finset.sum_eq_zero h] at h1
  exact zero_ne_one h1

/-- The inequality of Jensen for a doubly stochastic matrix and the logarithm. -/
theorem sum_log_le_sum_log {n : Type u} [Fintype n] {D : n → n → ℝ} (h0 : ∀ i j, 0 ≤ D i j)
    (hr : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) {x : n → ℝ} (hx : ∀ j, 0 < x j) :
    ∑ j, Real.log (x j) ≤ ∑ i, Real.log (∑ j, D i j * x j) := by
  have e : ∑ j, Real.log (x j) = ∑ i, ∑ j, D i j * Real.log (x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hc j, one_mul]
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := D i) (p := x)
    (fun j _ => h0 i j) (hr i) (fun j _ => hx j)
  simpa only [smul_eq_mul] using h

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- A real positive semidefinite matrix is diagonal in an orthonormal basis, with nonnegative
entries. -/
theorem exists_diagonal {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∃ (V : Matrix n n ℝ) (l : n → ℝ), Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (∀ j, 0 ≤ l j) ∧
      A = V * diagonal l * Vᵀ := by
  have hs : star (hA.1.eigenvectorUnitary : Matrix n n ℝ) =
      (hA.1.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, ?_, ?_, hA.eigenvalues_nonneg, ?_⟩
  · rw [← hs]
    exact mem_unitaryGroup_iff'.1 hA.1.eigenvectorUnitary.2
  · rw [← hs]
    exact mem_unitaryGroup_iff.1 hA.1.eigenvectorUnitary.2
  · have e : (RCLike.ofReal ∘ hA.1.eigenvalues : n → ℝ) = hA.1.eigenvalues := by
      rw [RCLike.ofReal_real_eq_id, Function.id_comp]
    have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, e] at h
    rw [← hs]
    exact h

theorem det_of_diagonal {V : Matrix n n ℝ} (h1 : Vᵀ * V = 1) (h2 : V * Vᵀ = 1) (l : n → ℝ) :
    (V * diagonal l * Vᵀ).det = ∏ j, l j := by
  rw [det_conj_of_mul_eq_one h2 h1, det_diagonal]

theorem trace_of_diagonal {V : Matrix n n ℝ} (h1 : Vᵀ * V = 1) (l : n → ℝ) :
    (V * diagonal l * Vᵀ).trace = ∑ j, l j := by
  rw [trace_mul_cycle, h1, one_mul, trace_diagonal]

/-- The projection to the line of the `j`-th column of `V`. -/
def lineProj (V : Matrix n n ℝ) (j : n) : Matrix n n ℝ :=
  V * single j j 1 * Vᵀ

theorem lineProj_posSemidef (V : Matrix n n ℝ) (j : n) : (lineProj V j).PosSemidef := by
  have h : (single j j (1 : ℝ)).PosSemidef := by
    rw [← diagonal_single]
    exact posSemidef_diagonal_iff.2 fun i => by
      rw [Pi.single_apply]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  have h2 := h.mul_mul_conjTranspose_same V
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  exact h2

theorem lineProj_trace {V : Matrix n n ℝ} (h1 : Vᵀ * V = 1) (j : n) :
    (lineProj V j).trace = 1 := by
  rw [lineProj, trace_mul_cycle, h1, one_mul, trace_single_eq_same]

theorem conj_diagonal_eq_sum (V : Matrix n n ℝ) (l : n → ℝ) :
    V * diagonal l * Vᵀ = ∑ j, l j • lineProj V j := by
  rw [← sum_single_eq_diagonal, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : single j j (l j) = l j • single j j (1 : ℝ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [h, Matrix.mul_smul, Matrix.smul_mul, lineProj]

theorem sum_lineProj {V : Matrix n n ℝ} (h2 : V * Vᵀ = 1) : ∑ j, lineProj V j = 1 := by
  have h := conj_diagonal_eq_sum V fun _ => 1
  rw [diagonal_one, Matrix.mul_one, h2] at h
  exact (Finset.sum_congr rfl fun j _ => (one_smul ℝ _).symm).trans h.symm

/-- The matrix of `T` for the bases of the columns of `V` and `W`. -/
def weight (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (V W : Matrix n n ℝ) (i j : n) : ℝ :=
  (Wᵀ * T (lineProj V j) * W) i i

theorem weight_nonneg {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T)
    (V W : Matrix n n ℝ) (i j : n) : 0 ≤ weight T V W i j := by
  have h := (hT.pos _ (lineProj_posSemidef V j)).conjTranspose_mul_mul_same W
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.diag_nonneg

/-- The diagonal entries of `T A` in the basis of `W` are means of the eigenvalues of `A`. -/
theorem diag_image (T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (V W : Matrix n n ℝ) (l : n → ℝ)
    (i : n) :
    (Wᵀ * T (V * diagonal l * Vᵀ) * W) i i = ∑ j, weight T V W i j * l j := by
  rw [conj_diagonal_eq_sum, map_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm,
    weight]

theorem weight_row {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T)
    {V W : Matrix n n ℝ} (hV : V * Vᵀ = 1) (hW : Wᵀ * W = 1) (i : n) :
    ∑ j, weight T V W i j = 1 := by
  have h := diag_image T V W (fun _ => 1) i
  rw [diagonal_one, Matrix.mul_one, hV, hT.one, Matrix.mul_one, hW, one_apply_eq] at h
  exact (Finset.sum_congr rfl fun j _ => (mul_one _).symm).trans h.symm

theorem weight_col {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T)
    {V W : Matrix n n ℝ} (hV : Vᵀ * V = 1) (hW : W * Wᵀ = 1) (j : n) :
    ∑ i, weight T V W i j = 1 := by
  have h : ∑ i, weight T V W i j = (Wᵀ * T (lineProj V j) * W).trace := rfl
  rw [h, trace_mul_cycle, hW, one_mul, hT.trace _ (lineProj_posSemidef V j), lineProj_trace hV]

/-- The diagonal entries in the basis of eigenvectors are the eigenvalues. -/
theorem diag_eigen {W : Matrix n n ℝ} (hW : Wᵀ * W = 1) (b : n → ℝ) (i : n) :
    (Wᵀ * (W * diagonal b * Wᵀ) * W) i i = b i := by
  have h : Wᵀ * (W * diagonal b * Wᵀ) * W = diagonal b := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW,
      Matrix.mul_one]
  rw [h, diagonal_apply_eq]

/-- If `B - T A` is positive semidefinite, then `det A ≤ det B`. -/
theorem det_le_of_sub_posSemidef {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T)
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hBA : (B - T A).PosSemidef) : A.det ≤ B.det := by
  have hB : B.PosSemidef := by
    have h := hBA.add (hT.pos A hA)
    rwa [sub_add_cancel] at h
  rcases hA.det_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hB.det_nonneg
  obtain ⟨V, a, hV1, hV2, ha, hAV⟩ := exists_diagonal hA
  obtain ⟨W, b, hW1, hW2, -, hBW⟩ := exists_diagonal hB
  have hdA : A.det = ∏ j, a j := by
    conv_lhs => rw [hAV]
    exact det_of_diagonal hV1 hV2 a
  have hdB : B.det = ∏ j, b j := by
    conv_lhs => rw [hBW]
    exact det_of_diagonal hW1 hW2 b
  have ha' : ∀ j, 0 < a j := by
    rw [hdA] at hpos
    exact fun j => lt_of_le_of_ne (ha j)
      (Ne.symm (Finset.prod_ne_zero_iff.1 hpos.ne' j (Finset.mem_univ j)))
  have hm : ∀ i, 0 < ∑ j, weight T V W i j * a j := fun i =>
    mean_pos (weight_nonneg hT V W i) (weight_row hT hV2 hW1 i) ha'
  have hle : ∀ i, ∑ j, weight T V W i j * a j ≤ b i := by
    intro i
    have h := hBA.conjTranspose_mul_mul_same W
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at h
    have h2 := h.diag_nonneg (i := i)
    have h3 : (Wᵀ * B * W) i i = b i := by
      rw [hBW, diag_eigen hW1]
    have h5 : (Wᵀ * T A * W) i i = ∑ j, weight T V W i j * a j := by
      rw [← diag_image, ← hAV]
    rw [Matrix.sub_apply, h3, h5] at h2
    linarith
  have hb' : ∀ i, 0 < b i := fun i => lt_of_lt_of_le (hm i) (hle i)
  rw [hdA, hdB, ← Real.log_le_log_iff (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => ha' j)
    (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hb' j),
    Real.log_prod fun j _ => (ha' j).ne', Real.log_prod fun j _ => (hb' j).ne']
  exact (sum_log_le_sum_log (weight_nonneg hT V W) (weight_row hT hV2 hW1)
    (weight_col hT hV1 hW2) ha').trans
    (Finset.sum_le_sum fun i _ => Real.log_le_log (hm i) (hle i))

/-- The identity map keeps positivity, the trace and the identity. -/
theorem bistochastic_id : Bistochastic (LinearMap.id : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) where
  pos _ h := h
  trace _ _ := rfl
  one := rfl

/-- The determinant is monotone on positive semidefinite matrices. -/
theorem det_le_det {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    A.det ≤ B.det :=
  det_le_of_sub_posSemidef bistochastic_id hA hBA

/-- **`T` does not lower the determinant.** -/
theorem detOfImage : DetOfImage.{u} := by
  intro n _ _ T H hT hH
  refine det_le_of_sub_posSemidef hT hH ?_
  rw [sub_self]
  exact PosSemidef.zero

end QuaternionicCayleyMERigidity.Lib.Taut.Det
