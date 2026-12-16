/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Reciprocity
public import LocallyIndicableNonsofic.Energy

/-!
# Every symmetric full list has an orthogonal Hermitian representative

Split the entries into real and imaginary parts, then rotate by the real orthogonal matrix that
diagonalises the real Gram matrix, and drop the zero entries. The covariance never changes.
-/

@[expose] public section


namespace LocallyIndicableNonsofic

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- real and imaginary parts of the entries -/
def parts (X : ι → Mat d) : ι ⊕ ι → Mat d :=
  Sum.elim (fun i => (1 / 2 : ℂ) • (X i + (X i)ᴴ)) fun i => (-Complex.I / 2) • (X i - (X i)ᴴ)

theorem parts_herm (X : ι → Mat d) (o : ι ⊕ ι) : (parts X o)ᴴ = parts X o := by
  rcases o with i | i
  · simp only [parts, Sum.elim_inl, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose]
    rw [add_comm]
    congr 1
    simp
  · simp only [parts, Sum.elim_inr, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose]
    rw [← neg_sub (X i) (X i)ᴴ, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]

/-- one entry of the covariance of the real and imaginary parts -/
theorem parts_entry (x x' y y' : ℂ) :
    (1 / 2 : ℂ) * (x + x') * star ((1 / 2 : ℂ) * (y + y'))
      + (-Complex.I / 2) * (x - x') * star ((-Complex.I / 2) * (y - y'))
      = (1 / 2 : ℂ) * (x * star y + x' * star y') := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [star_mul', star_add, star_sub, star_div₀, star_neg, star_one, star_ofNat, hI]
  linear_combination (-(x - x') * (star y - star y') / 4) * Complex.I_sq

theorem cov_parts {X : ι → Mat d} (h : LSym X) : cov (parts X) = cov X := by
  have h1 : cov (parts X) = (1 / 2 : ℂ) • (cov X + cov (ladj X)) := by
    ext p q
    simp only [parts, cov_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [cov, ladj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact parts_entry (X i p.1 p.2) ((X i)ᴴ p.1 p.2) (X i q.1 q.2) ((X i)ᴴ q.1 q.2)
  have h2 : cov (ladj X) = cov X := h
  rw [h1, h2]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- a real symmetric matrix is diagonal in a real orthogonal basis -/
theorem exists_real_diag [DecidableEq κ] {G : Matrix κ κ ℝ} (hG : G.IsHermitian) :
    ∃ U : Matrix κ κ ℝ, U * Uᵀ = 1 ∧ ∀ k l, k ≠ l → (Uᵀ * G * U) k l = 0 := by
  refine ⟨(hG.eigenvectorUnitary : Matrix κ κ ℝ), ?_, fun k l hkl => ?_⟩
  · have h1 := mem_unitaryGroup_iff.1 hG.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h1 := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h1
    have h2 : (star (hG.eigenvectorUnitary : Matrix κ κ ℝ) * G
        * (hG.eigenvectorUnitary : Matrix κ κ ℝ)) k l = diagonal _ k l :=
      congrFun (congrFun h1 k) l
    rw [diagonal_apply_ne _ hkl, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h2
    exact h2

/-- rotate the labels of a list by a real matrix -/
def rot (U : Matrix κ κ ℝ) (Z : κ → Mat d) : κ → Mat d := fun k => ∑ h, (U h k : ℂ) • Z h

theorem rot_herm (U : Matrix κ κ ℝ) {Z : κ → Mat d} (hZ : ∀ h, (Z h)ᴴ = Z h) (k : κ) :
    (rot U Z k)ᴴ = rot U Z k := by
  rw [rot, conjTranspose_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [conjTranspose_smul, hZ, Complex.star_def, Complex.conj_ofReal]

theorem cov_rot [DecidableEq κ] {U : Matrix κ κ ℝ} (hU : U * Uᵀ = 1) (Z : κ → Mat d) :
    cov (rot U Z) = cov Z := by
  have h1 : colMat (rot U Z) = colMat Z * U.map Complex.ofRealHom := by
    ext p k
    simp only [colMat_apply, rot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, map_apply, Complex.ofRealHom_eq_coe]
    exact Finset.sum_congr rfl fun h _ => mul_comm _ _
  have h2 : (U.map Complex.ofRealHom)ᴴ = Uᵀ.map Complex.ofRealHom := by
    ext i j
    simp [conjTranspose_apply, map_apply]
  rw [cov_eq, cov_eq, h1, conjTranspose_mul, h2, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U.map Complex.ofRealHom), ← Matrix.map_mul, hU, Matrix.map_one Complex.ofRealHom (by simp) (by simp),
    Matrix.one_mul]

theorem trace_herm_real {x y : Mat d} (hx : xᴴ = x) (hy : yᴴ = y) :
    trace (x * y) = ((trace (x * y)).re : ℂ) := by
  have h1 : star (trace (x * y)) = trace (x * y) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hx, hy, trace_mul_comm]
  exact (Complex.conj_eq_iff_re.1 h1).symm

theorem trace_rot (U : Matrix κ κ ℝ) {Z : κ → Mat d} (hZ : ∀ h, (Z h)ᴴ = Z h) (k l : κ) :
    trace (rot U Z k * rot U Z l)
      = (((Uᵀ * (Matrix.of fun h h' => (trace (Z h * Z h')).re) * U) k l : ℝ) : ℂ) := by
  have h1 : ((Uᵀ * (Matrix.of fun h h' => (trace (Z h * Z h')).re) * U) k l : ℝ)
      = ∑ h, ∑ h', U h k * (trace (Z h * Z h')).re * U h' l := by
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1, rot, rot, Finset.sum_mul_sum]
  simp only [trace_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    ← trace_herm_real (hZ h) (hZ h')]
  ring

theorem fsq_eq_zero {x : Mat d} (h : fsq x = 0) : x = 0 := by
  ext i j
  have h1 : ‖x i j‖ ^ 2 ≤ fsq x :=
    (Finset.single_le_sum (f := fun b => ‖x i b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [h] at h1
  have h2 : ‖x i j‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _))
  exact norm_eq_zero.1 h2

/-- The orthogonal Hermitian representative. -/
theorem exists_orth {ι : Type} [Fintype ι] {X : ι → Mat d} (hs : LSym X) (hf : Full X) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → Mat d) (a : μ → ℝ), IsOrth v a ∧ cov v = cov X := by
  classical
  set Z := parts X with hZdef
  have hZ : ∀ h, (Z h)ᴴ = Z h := parts_herm X
  set G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.of fun h h' => (trace (Z h * Z h')).re with hG
  have hGh : G.IsHermitian := by
    refine Matrix.IsHermitian.ext fun h h' => ?_
    simp only [hG, of_apply, star_trivial]
    rw [trace_mul_comm]
  obtain ⟨U, hU, hoff⟩ := exists_real_diag hGh
  set v := rot U Z with hv
  have hvh : ∀ k, (v k)ᴴ = v k := rot_herm U hZ
  have hcov : cov v = cov X := (cov_rot hU Z).trans (cov_parts hs)
  have hcov' : cov (fun k : {k // v k ≠ 0} => v k.1) = cov v := by
    ext p q
    simp only [cov]
    refine Eq.trans ?_ (Fintype.sum_subtype_add_sum_subtype (fun k => v k ≠ 0)
      (fun k => v k p.1 p.2 * star (v k q.1 q.2)))
    refine (add_eq_left.2 (Finset.sum_eq_zero fun k _ => ?_)).symm
    change v k.1 p.1 p.2 * star (v k.1 q.1 q.2) = 0
    rw [not_ne_iff.1 k.2]
    simp
  have hfull : Full fun k : {k // v k ≠ 0} => v k.1 :=
    ⟨(gramR_congr (hcov'.trans hcov)).trans hf.1, (gramL_congr (hcov'.trans hcov)).trans hf.2⟩
  refine ⟨{k // v k ≠ 0}, inferInstance, fun k => v k.1, fun k => fsq (v k.1), ?_,
    hcov'.trans hcov⟩
  refine ⟨fun k => hvh k.1, fun k => ?_, fun k => ?_, fun k l hkl => ?_, ?_⟩
  · exact lt_of_le_of_ne (fsq_nonneg _) fun h => k.2 (fsq_eq_zero h.symm)
  · rw [trace_herm_real (hvh k.1) (hvh k.1), fsq_eq_ip, ip, hvh]
  · have h1 : k.1 ≠ l.1 := fun h => hkl (Subtype.ext h)
    have h2 := trace_rot U hZ k.1 l.1
    rw [← hG, hoff _ _ h1, Complex.ofReal_zero] at h2
    exact h2
  · change ∑ k : {k // v k ≠ 0}, v k.1 * v k.1 = 1
    have h1 := hfull.1
    simpa only [gramR, hvh] using h1

end

end LocallyIndicableNonsofic
