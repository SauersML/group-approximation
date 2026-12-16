/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Maps
public import LocallyIndicableNonsofic.Ridge

/-!
# The two scores add up to one bill

For orthogonal Hermitian lists the best predictor is explicit, the score is a weighted sum of
the squared norms of the products, and exchanging the lists exchanges the weights
`a / (a + b)` and `b / (a + b)`. Norms are plain, so the bill is `d`.
-/

@[expose] public section

namespace LocallyIndicableNonsofic

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A full list of nonzero Hermitian matrices, pairwise orthogonal, with plain squared norms `a`. -/
structure IsOrth (v : ι → Mat d) (a : ι → ℝ) : Prop where
  herm : ∀ i, (v i)ᴴ = v i
  pos : ∀ i, 0 < a i
  diag : ∀ i, trace (v i * v i) = (a i : ℂ)
  off : ∀ i j, i ≠ j → trace (v i * v j) = 0
  sq : ∑ i, v i * v i = 1

variable {v : ι → Mat d} {a : ι → ℝ} {w : κ → Mat d} {b : κ → ℝ}

theorem IsOrth.left (hv : IsOrth v a) : ∑ i, (v i)ᴴ * v i = 1 := by
  simp only [hv.herm]; exact hv.sq

theorem IsOrth.right (hv : IsOrth v a) : ∑ i, v i * (v i)ᴴ = 1 := by
  simp only [hv.herm]; exact hv.sq

theorem IsOrth.full (hv : IsOrth v a) : Full v := ⟨hv.left, hv.right⟩

theorem IsOrth.symm (hv : IsOrth v a) : LSym v := by
  have : ladj v = v := funext hv.herm
  rw [LSym, this]

theorem IsOrth.lconj (hv : IsOrth v a) (u : UMat d) : IsOrth (lconj u v) a := by
  have key : ∀ i j, trace (LocallyIndicableNonsofic.lconj u v i * LocallyIndicableNonsofic.lconj u v j) = trace (v i * v j) := by
    intro i j
    have e : LocallyIndicableNonsofic.lconj u v i * LocallyIndicableNonsofic.lconj u v j
        = (u : Mat d) * (v i * v j) * (u : Mat d)ᴴ := by
      simp only [LocallyIndicableNonsofic.lconj, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, coe_conjTranspose_mul, Matrix.one_mul]
  refine ⟨fun i => ?_, hv.pos, fun i => (key i i).trans (hv.diag i),
    fun i j h => (key i j).trans (hv.off i j h), ?_⟩
  · simp only [LocallyIndicableNonsofic.lconj, conjTranspose_mul, conjTranspose_conjTranspose, hv.herm,
      Matrix.mul_assoc]
  · have h1 := (hv.full.lconj u).1
    have h2 : ∀ i, (LocallyIndicableNonsofic.lconj u v i)ᴴ = LocallyIndicableNonsofic.lconj u v i := fun i => by
      simp only [LocallyIndicableNonsofic.lconj, conjTranspose_mul, conjTranspose_conjTranspose, hv.herm,
        Matrix.mul_assoc]
    simpa only [gramR, h2] using h1

/-- the columns of an orthogonal list are orthogonal -/
theorem IsOrth.gram [DecidableEq κ] (hw : IsOrth w b) :
    (colMat w)ᴴ * colMat w = diagonal fun i => (b i : ℂ) := by
  ext i j
  have h0 : ((colMat w)ᴴ * colMat w) i j = trace ((w i)ᴴ * w j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, colMat_apply]
  have h1 : ((colMat w)ᴴ * colMat w) i j = trace (w i * w j) := by rw [h0, hw.herm]
  rw [h1]
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq, hw.diag]
  · rw [diagonal_apply_ne _ h, hw.off i j h]

/-- the score of the orthogonal Hermitian list `v` against the input covariance `Δ` -/
def sc (v : ι → Mat d) (a : ι → ℝ) (Δ : Matrix (Vx d) (Vx d) ℂ) : ℝ :=
  score (fun i => Rm (v i)) a Δ

theorem cov_posSemidef (X : ι → Mat d) : (cov X).PosSemidef := by
  rw [cov_eq]; exact posSemidef_self_mul_conjTranspose _

/-- the explicit best predictor for orthogonal inputs, output `h` -/
def ofit [DecidableEq κ] (v : ι → Mat d) (a : ι → ℝ) (w : κ → Mat d) (b : κ → ℝ) (h : ι) :
    Matrix (Vx d) (Vx d) ℂ :=
  colMat (fun i => w i * v h) * diagonal (fun i => (((a h + b i)⁻¹ : ℝ) : ℂ)) * (colMat w)ᴴ

theorem ofit_apply [DecidableEq κ] (v : ι → Mat d) (a : ι → ℝ) (hw : IsOrth w b) (h : ι) :
    ofit v a w b h * colMat w = colMat fun i => ((b i / (a h + b i) : ℝ) : ℂ) • (w i * v h) := by
  rw [ofit, Matrix.mul_assoc, hw.gram, Matrix.mul_assoc, diagonal_mul_diagonal]
  ext p i
  rw [mul_diagonal, colMat_apply, colMat_apply, Matrix.smul_apply, smul_eq_mul, mul_comm,
    ← Complex.ofReal_mul, div_eq_mul_inv, mul_comm (b i)]

theorem sub_ofit_apply [DecidableEq κ] (hv : IsOrth v a) (hw : IsOrth w b) (h : ι) :
    (Rm (v h) - ofit v a w b h) * colMat w
      = colMat fun i => ((a h / (a h + b i) : ℝ) : ℂ) • (w i * v h) := by
  rw [Matrix.sub_mul, ofit_apply v a hw, Rm_mul_col]
  ext p i
  have h1 : a h + b i ≠ 0 := (add_pos (hv.pos h) (hw.pos i)).ne'
  have h2 : ((a h / (a h + b i) : ℝ) : ℂ) = 1 - ((b i / (a h + b i) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    rw [eq_sub_iff_add_eq, ← add_div, div_self h1]
  rw [Matrix.sub_apply, colMat_apply, colMat_apply, colMat_apply, Matrix.smul_apply,
    Matrix.smul_apply, h2, smul_eq_mul, smul_eq_mul]
  ring

theorem ofit_normal [DecidableEq κ] (hv : IsOrth v a) (hw : IsOrth w b) (h : ι) :
    (Rm (v h) - ofit v a w b h) * cov w = (a h : ℂ) • ofit v a w b h := by
  rw [cov_eq, ← Matrix.mul_assoc, sub_ofit_apply hv hw, ofit, ← Matrix.smul_mul]
  congr 1
  ext p i
  rw [colMat_apply, Matrix.smul_apply, Matrix.smul_apply, mul_diagonal, colMat_apply,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv, Complex.ofReal_mul]
  ring

theorem ip_col (X Y : ι → Mat d) : ip (colMat X) (colMat Y) = ∑ i, ip (X i) (Y i) := by
  rw [ip_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_eq_sum, Fintype.sum_prod_type]
  rfl

theorem ip_smul_left (c : ℝ) (A B : Mat d) : ip ((c : ℂ) • A) B = c * ip A B := by
  rw [ip_comm, ip_smul_right, ip_comm]

/-- the closed form of the score -/
theorem sc_orth (hv : IsOrth v a) (hw : IsOrth w b) :
    sc v a (cov w) = ∑ h, ∑ i, a h / (a h + b i) * fsq (w i * v h) := by
  classical
  rw [sc, score_eq (cov_posSemidef w) hv.pos (F := ofit v a w b) (ofit_normal hv hw)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [rcost_value (cov_posSemidef w).isHermitian (ofit_normal hv hw h)]
  have e : Rm (v h) * cov w * (Rm (v h) - ofit v a w b h)ᴴ
      = (Rm (v h) * colMat w) * ((Rm (v h) - ofit v a w b h) * colMat w)ᴴ := by
    rw [cov_eq, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, ← ip_eq_trace', sub_ofit_apply hv hw, Rm_mul_col, ip_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_smul_left, ← fsq_eq_ip]

theorem fsq_mul_comm_herm {x y : Mat d} (hx : xᴴ = x) (hy : yᴴ = y) : fsq (x * y) = fsq (y * x) := by
  rw [← fsq_conjTranspose, conjTranspose_mul, hx, hy]

/-- Reciprocity: the two scores share a bill of `d`. -/
theorem sc_recip (hv : IsOrth v a) (hw : IsOrth w b) :
    sc v a (cov w) + sc w b (cov v) = d := by
  rw [sc_orth hv hw, sc_orth hw hv, Finset.sum_comm (f := fun h i => b h / (b h + a i) * fsq (v i * w h)),
    ← Finset.sum_add_distrib]
  have h1 : ∀ h, (∑ i, a h / (a h + b i) * fsq (w i * v h))
      + ∑ i, b i / (b i + a h) * fsq (v h * w i) = fsq (v h) := by
    intro h
    rw [← Finset.sum_add_distrib, ← sum_fsq_mul_list hw.left (v h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : a h + b i ≠ 0 := (add_pos (hv.pos h) (hw.pos i)).ne'
    rw [fsq_mul_comm_herm (hv.herm h) (hw.herm i), add_comm (b i), ← add_mul, ← add_div,
      div_self h2, one_mul]
  simp only [h1]
  exact hv.full.sum_fsq

/-- simultaneous conjugation does not change the score -/
theorem sc_lconj (hv : IsOrth v a) (hw : IsOrth w b) (u : UMat d) :
    sc (lconj u v) a (cov (lconj u w)) = sc v a (cov w) := by
  rw [sc_orth (hv.lconj u) (hw.lconj u), sc_orth hv hw]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
  have e : lconj u w i * lconj u v h = (u : Mat d) * (w i * v h) * (u : Mat d)ᴴ := by
    simp only [lconj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
  rw [e, fsq_eq_msq, msq_conj, ← fsq_eq_msq]

end

end LocallyIndicableNonsofic
