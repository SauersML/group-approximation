import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Order

/-!
# Lists of matrices

A *list* is a function `Z : ι → Mat d` on a finite type.  Its squared norm is the sum of the normalised squared Hilbert--Schmidt norms of the entries.
A list is *bounded* when both marginals `∑ zᵢ* zᵢ` and `∑ zᵢ zᵢ*` are at most `1`, and *full* when both equal `1`.
Everything here is exact and holds in every size `d`, including `d = 0`.
-/

open scoped ComplexOrder Matrix
open Matrix

namespace GroupApproximation.TwoTapes

/-- Square complex matrices of size `d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
/-- Unitary matrices of size `d`. -/
abbrev UMat (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

-- Finiteness of the label types is assumed once for the whole file.
set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ## Definitions -/

/-- Normalised squared Hilbert--Schmidt norm of a matrix. -/
def msq (x : Mat d) : ℝ := (∑ a, ∑ b, ‖x a b‖ ^ 2) / d
/-- Normalised Hilbert--Schmidt norm of a matrix. -/
def mnorm (x : Mat d) : ℝ := √(msq x)
/-- Real part of the normalised trace. -/
def ntr : Mat d →ₗ[ℝ] ℝ where
  toFun x := (trace x).re / d
  map_add' x y := by simp [add_div]
  map_smul' c x := by simp [mul_div_assoc]
/-- Squared norm of a list. -/
def lsq (Z : ι → Mat d) : ℝ := ∑ i, msq (Z i)
/-- Norm of a list. -/
def lnorm (Z : ι → Mat d) : ℝ := √(lsq Z)
/-- The marginal `∑ zᵢ* zᵢ`. -/
def gramR (Z : ι → Mat d) : Mat d := ∑ i, (Z i)ᴴ * Z i
/-- The marginal `∑ zᵢ zᵢ*`. -/
def gramL (Z : ι → Mat d) : Mat d := ∑ i, Z i * (Z i)ᴴ
/-- Both marginals are at most `1`. -/
def Bdd (Z : ι → Mat d) : Prop := (1 - gramR Z).PosSemidef ∧ (1 - gramL Z).PosSemidef
/-- Both marginals are `1`. -/
def Full (Z : ι → Mat d) : Prop := gramR Z = 1 ∧ gramL Z = 1
/-- All products `xᵢ yⱼ`. -/
def lmul (X : ι → Mat d) (Y : κ → Mat d) : ι × κ → Mat d := fun p => X p.1 * Y p.2
/-- Entrywise adjoint. -/
def ladj (X : ι → Mat d) : ι → Mat d := fun i => (X i)ᴴ
/-- Entrywise conjugation by a unitary. -/
def lconj (u : UMat d) (X : ι → Mat d) : ι → Mat d := fun i => (u : Mat d) * X i * (u : Mat d)ᴴ
/-- Concatenation of a finite family of lists of the same shape. -/
def lcat (X : κ → ι → Mat d) : κ × ι → Mat d := fun p => X p.1 p.2
/-- Uniform mixture of a finite family of lists of the same shape. -/
def lavg (X : κ → ι → Mat d) : κ × ι → Mat d := ((√(Fintype.card κ : ℝ))⁻¹ : ℝ) • lcat X

/-! ## Elementary facts about the norms -/

theorem msq_nonneg (x : Mat d) : 0 ≤ msq x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d)
theorem lsq_nonneg (Z : ι → Mat d) : 0 ≤ lsq Z := Finset.sum_nonneg fun _ _ => msq_nonneg _
theorem mnorm_nonneg (x : Mat d) : 0 ≤ mnorm x := Real.sqrt_nonneg _
theorem lnorm_nonneg (Z : ι → Mat d) : 0 ≤ lnorm Z := Real.sqrt_nonneg _
theorem mnorm_sq (x : Mat d) : mnorm x ^ 2 = msq x := Real.sq_sqrt (msq_nonneg x)
theorem lnorm_sq (Z : ι → Mat d) : lnorm Z ^ 2 = lsq Z := Real.sq_sqrt (lsq_nonneg Z)
theorem lnorm_unit (x : Mat d) : lnorm (fun _ : Unit => x) = mnorm x := by simp [lnorm, lsq, mnorm]

/-- A list as a vector in a Hilbert space. -/
def lvec : (ι → Mat d) →ₗ[ℂ] EuclideanSpace ℂ (ι × Fin d × Fin d) where
  toFun Z := WithLp.toLp 2 fun p => (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * Z p.1 p.2.1 p.2.2
  map_add' X Y := by ext p; simp [mul_add]
  map_smul' c X := by ext p; simp [mul_left_comm]

theorem lvec_apply (Z : ι → Mat d) (p : ι × Fin d × Fin d) :
    lvec Z p = (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * Z p.1 p.2.1 p.2.2 := rfl

theorem norm_lvec_sq (Z : ι → Mat d) : ‖lvec Z‖ ^ 2 = lsq Z := by
  have h : ∀ z : ℂ, ‖(((√(d : ℝ))⁻¹ : ℝ) : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 / d := by
    intro z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      div_eq_inv_mul]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [lvec_apply, h, Fintype.sum_prod_type, lsq, msq, Finset.sum_div]

theorem lnorm_eq (Z : ι → Mat d) : lnorm Z = ‖lvec Z‖ := by
  rw [lnorm, ← norm_lvec_sq, Real.sqrt_sq (norm_nonneg _)]

theorem lnorm_add_le (X Y : ι → Mat d) : lnorm (X + Y) ≤ lnorm X + lnorm Y := by
  simp only [lnorm_eq, map_add]; exact norm_add_le _ _
theorem lnorm_neg (X : ι → Mat d) : lnorm (-X) = lnorm X := by simp only [lnorm_eq, map_neg, norm_neg]
theorem lnorm_sub_rev (X Y : ι → Mat d) : lnorm (X - Y) = lnorm (Y - X) := by rw [← lnorm_neg, neg_sub]
theorem lnorm_zero : lnorm (0 : ι → Mat d) = 0 := by simp only [lnorm_eq, map_zero, norm_zero]
theorem lnorm_smul (c : ℂ) (X : ι → Mat d) : lnorm (c • X) = ‖c‖ * lnorm X := by
  simp only [lnorm_eq, map_smul, norm_smul]
theorem lnorm_rsmul (c : ℝ) (X : ι → Mat d) : lnorm (c • X) = |c| * lnorm X := by
  have : c • X = (c : ℂ) • X := by ext; simp
  rw [this, lnorm_smul, Complex.norm_real, Real.norm_eq_abs]
theorem lnorm_sub_le (X Y Z : ι → Mat d) : lnorm (X - Z) ≤ lnorm (X - Y) + lnorm (Y - Z) := by
  simpa using lnorm_add_le (X - Y) (Y - Z)
theorem lnorm_le_add (X Y : ι → Mat d) : lnorm X ≤ lnorm Y + lnorm (X - Y) := by
  simpa using lnorm_add_le Y (X - Y)
theorem lnorm_sum_le {γ : Type*} {s : Finset γ} (X : γ → ι → Mat d) : lnorm (∑ k ∈ s, X k) ≤ ∑ k ∈ s, lnorm (X k) := by
  simp only [lnorm_eq, map_sum]; exact norm_sum_le _ _

/-- Real inner product of two lists. -/
def lip (X Y : ι → Mat d) : ℝ := (inner ℂ (lvec X) (lvec Y)).re

theorem lip_self (X : ι → Mat d) : lip X X = lsq X := by
  rw [← norm_lvec_sq, lip, inner_self_eq_norm_sq_to_K]; norm_cast
theorem lip_comm (X Y : ι → Mat d) : lip X Y = lip Y X := by
  rw [lip, ← inner_conj_symm, Complex.conj_re, lip]
theorem lip_add_left (X Y Z : ι → Mat d) : lip (X + Y) Z = lip X Z + lip Y Z := by
  rw [lip, map_add, inner_add_left, Complex.add_re, lip, lip]
theorem lip_smul_left (c : ℝ) (X Y : ι → Mat d) : lip (c • X) Y = c * lip X Y := by
  have : c • X = (c : ℂ) • X := by ext; simp
  rw [lip, this, map_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, lip]
theorem abs_lip_le (X Y : ι → Mat d) : |lip X Y| ≤ lnorm X * lnorm Y := by
  rw [lnorm_eq, lnorm_eq]; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-! ## Trace formulas and marginals -/

theorem ntr_apply (x : Mat d) : ntr x = (trace x).re / d := rfl
theorem ntr_mul_comm (x y : Mat d) : ntr (x * y) = ntr (y * x) := by rw [ntr_apply, trace_mul_comm, ntr_apply]
theorem ntr_nonneg {x : Mat d} (h : x.PosSemidef) : 0 ≤ ntr x :=
  div_nonneg (Complex.le_def.1 h.trace_nonneg).1 (Nat.cast_nonneg d)
theorem ntr_mono {x y : Mat d} (h : (y - x).PosSemidef) : ntr x ≤ ntr y := by
  have := ntr_nonneg h; rw [map_sub] at this; linarith
theorem ntr_one_le : ntr (1 : Mat d) ≤ 1 := by
  rw [ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]; exact div_self_le_one _

theorem msq_eq_ntr (x : Mat d) : msq x = ntr (xᴴ * x) := by
  rw [ntr_apply, msq, Finset.sum_comm]
  congr 1
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
theorem msq_conjTranspose (x : Mat d) : msq xᴴ = msq x := by
  rw [msq, msq, Finset.sum_comm]; simp only [conjTranspose_apply, norm_star]
theorem msq_eq_ntr' (x : Mat d) : msq x = ntr (x * xᴴ) := by
  rw [← msq_conjTranspose, msq_eq_ntr, conjTranspose_conjTranspose]
theorem mnorm_conjTranspose (x : Mat d) : mnorm xᴴ = mnorm x := by rw [mnorm, msq_conjTranspose, mnorm]

theorem lsq_eq_gramR (Z : ι → Mat d) : lsq Z = ntr (gramR Z) := by simp only [lsq, gramR, map_sum, msq_eq_ntr]
theorem lsq_eq_gramL (Z : ι → Mat d) : lsq Z = ntr (gramL Z) := by simp only [lsq, gramL, map_sum, msq_eq_ntr']
theorem gramR_ladj (Z : ι → Mat d) : gramR (ladj Z) = gramL Z := by simp [gramR, gramL, ladj]
theorem gramL_ladj (Z : ι → Mat d) : gramL (ladj Z) = gramR Z := by simp [gramR, gramL, ladj]
theorem lsq_ladj (Z : ι → Mat d) : lsq (ladj Z) = lsq Z := by simp only [lsq, ladj, msq_conjTranspose]
theorem lnorm_ladj (Z : ι → Mat d) : lnorm (ladj Z) = lnorm Z := by rw [lnorm, lsq_ladj, lnorm]
theorem ladj_sub (X Y : ι → Mat d) : ladj (X - Y) = ladj X - ladj Y := by ext; simp [ladj]

theorem Full.bdd {Z : ι → Mat d} (h : Full Z) : Bdd Z := by
  constructor <;> simp only [h.1, h.2, sub_self] <;> exact PosSemidef.zero
theorem Full.lsq_le {Z : ι → Mat d} (h : Full Z) : lsq Z ≤ 1 := by rw [lsq_eq_gramR, h.1]; exact ntr_one_le
theorem Bdd.lsq_le {Z : ι → Mat d} (h : Bdd Z) : lsq Z ≤ 1 := by
  rw [lsq_eq_gramR]; exact (ntr_mono h.1).trans ntr_one_le
theorem Bdd.lnorm_le {Z : ι → Mat d} (h : Bdd Z) : lnorm Z ≤ 1 := by
  rw [lnorm]; exact Real.sqrt_le_one.2 h.lsq_le
theorem Bdd.ladj {Z : ι → Mat d} (h : Bdd Z) : Bdd (ladj Z) := by
  rw [Bdd, gramR_ladj, gramL_ladj]; exact ⟨h.2, h.1⟩
theorem Bdd.zero : Bdd (0 : ι → Mat d) := by
  constructor <;> simpa [gramR, gramL] using (PosSemidef.one : (1 : Mat d).PosSemidef)

/-! ## Multiplication by bounded lists contracts -/

theorem lsq_mul_left (a : Mat d) (Z : ι → Mat d) : lsq (fun i => a * Z i) = ntr (a * gramL Z * aᴴ) := by
  rw [lsq_eq_gramL]; congr 1
  simp only [gramL, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
theorem lsq_mul_right (a : Mat d) (Z : ι → Mat d) : lsq (fun i => Z i * a) = ntr (aᴴ * gramR Z * a) := by
  rw [lsq_eq_gramR]; congr 1
  simp only [gramR, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem lsq_mul_left_le (a : Mat d) {Z : ι → Mat d} (h : (1 - gramL Z).PosSemidef) :
    lsq (fun i => a * Z i) ≤ msq a := by
  rw [lsq_mul_left, msq_eq_ntr']
  refine ntr_mono ?_
  have := h.mul_mul_conjTranspose_same a
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at this
theorem lsq_mul_right_le (a : Mat d) {Z : ι → Mat d} (h : (1 - gramR Z).PosSemidef) :
    lsq (fun i => Z i * a) ≤ msq a := by
  rw [lsq_mul_right, msq_eq_ntr]
  refine ntr_mono ?_
  have := h.conjTranspose_mul_mul_same a
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at this

theorem lsq_lmul_le_left (X : ι → Mat d) {Y : κ → Mat d} (h : Bdd Y) : lsq (lmul X Y) ≤ lsq X := by
  rw [lsq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => lsq_mul_left_le (X i) h.2
theorem lsq_lmul_le_right {X : ι → Mat d} (Y : κ → Mat d) (h : Bdd X) : lsq (lmul X Y) ≤ lsq Y := by
  rw [lsq, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => lsq_mul_right_le (Y j) h.1
theorem lnorm_lmul_le_left (X : ι → Mat d) {Y : κ → Mat d} (h : Bdd Y) : lnorm (lmul X Y) ≤ lnorm X :=
  Real.sqrt_le_sqrt (lsq_lmul_le_left X h)
theorem lnorm_lmul_le_right {X : ι → Mat d} (Y : κ → Mat d) (h : Bdd X) : lnorm (lmul X Y) ≤ lnorm Y :=
  Real.sqrt_le_sqrt (lsq_lmul_le_right Y h)

/-- Products of bounded lists are Lipschitz in both factors, whatever the number of entries. -/
theorem lnorm_lmul_sub_le {X X' : ι → Mat d} {Y Y' : κ → Mat d} (hX : Bdd X') (hY : Bdd Y) :
    lnorm (lmul X Y - lmul X' Y') ≤ lnorm (X - X') + lnorm (Y - Y') := by
  have : lmul X Y - lmul X' Y' = lmul (X - X') Y + lmul X' (Y - Y') := by
    ext p : 1; simp [lmul, Matrix.sub_mul, Matrix.mul_sub]
  rw [this]
  exact (lnorm_add_le _ _).trans (add_le_add (lnorm_lmul_le_left _ hY) (lnorm_lmul_le_right _ hX))

/-! ## Conjugation -/

theorem coe_mul_conjTranspose (u : UMat d) : (u : Mat d) * (u : Mat d)ᴴ = 1 := mem_unitaryGroup_iff.1 u.2
theorem coe_conjTranspose_mul (u : UMat d) : (u : Mat d)ᴴ * (u : Mat d) = 1 := mem_unitaryGroup_iff'.1 u.2
theorem coe_inv_eq (u : UMat d) : ((u⁻¹ : UMat d) : Mat d) = (u : Mat d)ᴴ := rfl

theorem msq_mul_unitary (x : Mat d) (u : UMat d) : msq (x * (u : Mat d)) = msq x := by
  rw [msq_eq_ntr', msq_eq_ntr', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (u : Mat d),
    coe_mul_conjTranspose, Matrix.one_mul]
theorem msq_unitary_mul (u : UMat d) (x : Mat d) : msq ((u : Mat d) * x) = msq x := by
  rw [msq_eq_ntr, msq_eq_ntr, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (u : Mat d),
    coe_conjTranspose_mul, Matrix.one_mul]
theorem msq_conj (u : UMat d) (x : Mat d) : msq ((u : Mat d) * x * (u : Mat d)ᴴ) = msq x := by
  rw [← coe_inv_eq, msq_mul_unitary, msq_unitary_mul]
theorem lsq_lconj (u : UMat d) (Z : ι → Mat d) : lsq (lconj u Z) = lsq Z := by simp only [lsq, lconj, msq_conj]
theorem lnorm_lconj (u : UMat d) (Z : ι → Mat d) : lnorm (lconj u Z) = lnorm Z := by rw [lnorm, lsq_lconj, lnorm]

theorem lconj_add (u : UMat d) (X Y : ι → Mat d) : lconj u (X + Y) = lconj u X + lconj u Y := by
  ext i : 1; simp [lconj, Matrix.mul_add, Matrix.add_mul]
theorem lconj_sub (u : UMat d) (X Y : ι → Mat d) : lconj u (X - Y) = lconj u X - lconj u Y := by
  ext i : 1; simp [lconj, Matrix.mul_sub, Matrix.sub_mul]
theorem lconj_rsmul (u : UMat d) (c : ℝ) (X : ι → Mat d) : lconj u (c • X) = c • lconj u X := by
  ext i : 1; simp [lconj]
theorem lconj_smul (u : UMat d) (c : ℂ) (X : ι → Mat d) : lconj u (c • X) = c • lconj u X := by
  ext i : 1; simp [lconj]
theorem lconj_zero (u : UMat d) : lconj u (0 : ι → Mat d) = 0 := by ext i : 1; simp [lconj]
theorem lconj_mul (u v : UMat d) (X : ι → Mat d) : lconj (u * v) X = lconj u (lconj v X) := by
  ext i : 1; simp [lconj, Matrix.mul_assoc]
theorem lconj_one (X : ι → Mat d) : lconj 1 X = X := by ext i : 1; simp [lconj]
theorem lconj_inv_lconj (u : UMat d) (X : ι → Mat d) : lconj u⁻¹ (lconj u X) = X := by
  rw [← lconj_mul, inv_mul_cancel, lconj_one]
theorem lconj_ladj (u : UMat d) (X : ι → Mat d) : lconj u (ladj X) = ladj (lconj u X) := by
  ext i : 1; simp [lconj, ladj, Matrix.mul_assoc]
theorem lconj_lmul (u : UMat d) (X : ι → Mat d) (Y : κ → Mat d) :
    lconj u (lmul X Y) = lmul (lconj u X) (lconj u Y) := by
  ext p : 1
  simp only [lconj, lmul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
theorem lconj_lcat (u : UMat d) (X : κ → ι → Mat d) : lconj u (lcat X) = lcat fun k => lconj u (X k) := rfl
theorem lconj_lavg (u : UMat d) (X : κ → ι → Mat d) : lconj u (lavg X) = lavg fun k => lconj u (X k) := by
  rw [lavg, lconj_rsmul, lconj_lcat, lavg]

theorem gramR_lconj (u : UMat d) (Z : ι → Mat d) : gramR (lconj u Z) = (u : Mat d) * gramR Z * (u : Mat d)ᴴ := by
  simp only [gramR, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lconj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
theorem gramL_lconj (u : UMat d) (Z : ι → Mat d) : gramL (lconj u Z) = (u : Mat d) * gramL Z * (u : Mat d)ᴴ := by
  rw [← gramR_ladj, ← lconj_ladj, gramR_lconj, gramR_ladj]

theorem posSemidef_one_sub_conj (u : UMat d) {x : Mat d} (h : (1 - x).PosSemidef) :
    (1 - (u : Mat d) * x * (u : Mat d)ᴴ).PosSemidef := by
  have := h.mul_mul_conjTranspose_same (u : Mat d)
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, coe_mul_conjTranspose] at this
theorem Bdd.lconj {Z : ι → Mat d} (h : Bdd Z) (u : UMat d) : Bdd (lconj u Z) := by
  rw [Bdd, gramR_lconj, gramL_lconj]; exact ⟨posSemidef_one_sub_conj u h.1, posSemidef_one_sub_conj u h.2⟩
theorem Full.lconj {Z : ι → Mat d} (h : Full Z) (u : UMat d) : Full (lconj u Z) := by
  rw [Full, gramR_lconj, gramL_lconj, h.1, h.2, Matrix.mul_one, coe_mul_conjTranspose]; exact ⟨rfl, rfl⟩

/-- Conjugations by close unitaries are close on bounded lists, uniformly in the number of entries. -/
theorem lnorm_lconj_sub_le (u v : UMat d) {Z : ι → Mat d} (h : Bdd Z) :
    lnorm (lconj u Z - lconj v Z) ≤ 2 * mnorm ((u : Mat d) - (v : Mat d)) := by
  set w : Mat d := (u : Mat d) - (v : Mat d) with hw
  have key : lconj u Z - lconj v Z = (fun i => w * (Z i * (u : Mat d)ᴴ)) + fun i => ((v : Mat d) * Z i) * wᴴ := by
    ext i : 1
    simp only [lconj, Pi.sub_apply, Pi.add_apply, hw, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  have h1 : gramL (fun i => Z i * (u : Mat d)ᴴ) = gramL Z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (u : Mat d),
      coe_conjTranspose_mul, Matrix.one_mul]
  have h2 : gramR (fun i => (v : Mat d) * Z i) = gramR Z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (v : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
  have e1 : lnorm (fun i => w * (Z i * (u : Mat d)ᴴ)) ≤ mnorm w :=
    Real.sqrt_le_sqrt (lsq_mul_left_le w (by rw [h1]; exact h.2))
  have e2 : lnorm (fun i => ((v : Mat d) * Z i) * wᴴ) ≤ mnorm w := by
    rw [← mnorm_conjTranspose w]
    exact Real.sqrt_le_sqrt (lsq_mul_right_le wᴴ (by rw [h2]; exact h.1))
  rw [key]
  linarith [lnorm_add_le (fun i => w * (Z i * (u : Mat d)ᴴ)) fun i => ((v : Mat d) * Z i) * wᴴ]

end

end GroupApproximation.TwoTapes
