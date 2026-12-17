/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Lists of matrices

All matrices here are complex and have one size `d`.  A *list* is a finite family of such matrices.  `mnorm m ^ 2 = msq m` is the
sum of all `|entry| ^ 2`, divided by `d`, and `lnorm Z ^ 2 = lsq Z` is the sum of the `msq` of the members of `Z`.  The same sum for
one matrix, without the division, is `fsq`.

* `Bdd Z`, `Full Z`: the sums `∑ zᵢ* zᵢ` and `∑ zᵢ zᵢ*` are both at most `1`, or both equal to `1`;
* `lmul`, `ladj`, `lconj`, `lavg`: products, adjoints, conjugates and mixtures of lists.  The estimates for them do not depend on
  the number of members;
* `cov Z`: the covariance of a list.  Sums of squares of linear expressions depend on the list only through it;
* `energy g Z`: how much the unitary matrices `g t` move the list.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

/-! ## The size of a matrix -/

section

namespace HotelGroupNotHyperlinear.Proof

open Matrix

open scoped ComplexOrder

noncomputable section

variable {k h l ι : Type*} [Fintype k] [Fintype h] [Fintype l] [Fintype ι]

/-- plain squared Frobenius norm, not normalised -/
def fsq (M : Matrix k h ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- real Frobenius inner product -/
def ip (A B : Matrix k h ℂ) : ℝ := (trace (Aᴴ * B)).re

theorem ip_eq_sum (A B : Matrix k h ℂ) : ip A B = ∑ i, ∑ j, (star (A i j) * B i j).re := by
  rw [Finset.sum_comm]
  simp only [ip, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]

theorem fsq_eq_ip (A : Matrix k h ℂ) : fsq A = ip A A := by
  rw [ip_eq_sum, fsq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem fsq_nonneg (A : Matrix k h ℂ) : 0 ≤ fsq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fsq_conjTranspose (A : Matrix k h ℂ) : fsq Aᴴ = fsq A := by
  rw [fsq, fsq, Finset.sum_comm]
  simp only [conjTranspose_apply, norm_star]

theorem ip_comm (A B : Matrix k h ℂ) : ip A B = ip B A := by
  rw [ip_eq_sum, ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

theorem ip_add_left (A B C : Matrix k h ℂ) : ip (A + B) C = ip A C + ip B C := by
  simp [ip, conjTranspose_add, Matrix.add_mul, trace_add]

theorem ip_add_right (A B C : Matrix k h ℂ) : ip A (B + C) = ip A B + ip A C := by
  simp [ip, Matrix.mul_add, trace_add]

theorem ip_sub_left (A B C : Matrix k h ℂ) : ip (A - B) C = ip A C - ip B C := by
  simp [ip, conjTranspose_sub, Matrix.sub_mul, trace_sub]

theorem ip_sum_right (A : Matrix k h ℂ) (B : ι → Matrix k h ℂ) :
    ip A (∑ i, B i) = ∑ i, ip A (B i) := by
  simp only [ip, Matrix.mul_sum, trace_sum, Complex.re_sum]

/-- move a left factor across the inner product -/
theorem ip_mul_left (L : Matrix k l ℂ) (A : Matrix l h ℂ) (B : Matrix k h ℂ) :
    ip (L * A) B = ip A (Lᴴ * B) := by
  rw [ip, ip, conjTranspose_mul, Matrix.mul_assoc]

theorem fsq_add (A B : Matrix k h ℂ) : fsq (A + B) = fsq A + 2 * ip A B + fsq B := by
  rw [fsq_eq_ip, ip_add_left, ip_add_right, ip_add_right, ip_comm B A, ← fsq_eq_ip, ← fsq_eq_ip]
  ring

theorem fsq_neg (A : Matrix k h ℂ) : fsq (-A) = fsq A := by simp [fsq]

theorem fsq_sub (A B : Matrix k h ℂ) : fsq (A - B) = fsq A - 2 * ip A B + fsq B := by
  have h1 := fsq_add (A - B) B
  rw [sub_add_cancel, ip_sub_left, ← fsq_eq_ip] at h1
  linarith

theorem two_ip_le (A B : Matrix k h ℂ) : 2 * ip A B ≤ fsq A + fsq B := by
  have h1 := fsq_nonneg (A - B)
  rw [fsq_sub] at h1
  linarith

theorem fsq_add_le (A B : Matrix k h ℂ) : fsq (A + B) ≤ 2 * fsq A + 2 * fsq B := by
  rw [fsq_add]
  linarith [two_ip_le A B]

theorem fsq_sub_le (A B : Matrix k h ℂ) : fsq (A - B) ≤ 2 * fsq A + 2 * fsq B := by
  rw [sub_eq_add_neg, ← fsq_neg B]
  exact fsq_add_le A (-B)

theorem sum_fsq_mul_left [DecidableEq l] (L : ι → Matrix k l ℂ)
    (hL : ∑ i, (L i)ᴴ * L i = 1) (M : Matrix l h ℂ) : ∑ i, fsq (L i * M) = fsq M := by
  have h1 : ∀ i, fsq (L i * M) = ip M ((L i)ᴴ * L i * M) := fun i => by
    rw [fsq_eq_ip, ip_mul_left, Matrix.mul_assoc]
  simp only [h1]
  rw [← ip_sum_right, ← Matrix.sum_mul, hL, Matrix.one_mul, fsq_eq_ip]

theorem fsq_iso_mul [DecidableEq l] {L : Matrix k l ℂ} (hL : Lᴴ * L = 1) (M : Matrix l h ℂ) :
    fsq (L * M) = fsq M := by
  rw [fsq_eq_ip, ip_mul_left, ← Matrix.mul_assoc, hL, Matrix.one_mul, fsq_eq_ip]

theorem fsq_mul_coiso [DecidableEq l] {L : Matrix l k ℂ} (hL : L * Lᴴ = 1) (M : Matrix h l ℂ) :
    fsq (M * L) = fsq M := by
  rw [← fsq_conjTranspose, conjTranspose_mul, fsq_iso_mul (by simpa using hL), fsq_conjTranspose]

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Lists -/

section

open scoped ComplexOrder Matrix

open Matrix

namespace HotelGroupNotHyperlinear.Proof

/-- Square complex matrices of size `d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Unitary matrices of size `d`. -/
abbrev UMat (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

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
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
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

theorem lconj_zero (u : UMat d) : lconj u (0 : ι → Mat d) = 0 := by ext i : 1; simp [lconj]

theorem lconj_mul (u v : UMat d) (X : ι → Mat d) : lconj (u * v) X = lconj u (lconj v X) := by
  ext i : 1; simp [lconj, Matrix.mul_assoc]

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

end HotelGroupNotHyperlinear.Proof

end

/-! ## Covariances and mixtures -/

section

open scoped ComplexOrder Matrix

open Matrix

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι ι' κ μ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem lsq_sum (X : ι → Mat d) (Y : κ → Mat d) : lsq (Sum.elim X Y) = lsq X + lsq Y := by simp [lsq]

theorem gramR_sum (X : ι → Mat d) (Y : κ → Mat d) : gramR (Sum.elim X Y) = gramR X + gramR Y := by simp [gramR]

theorem gramL_sum (X : ι → Mat d) (Y : κ → Mat d) : gramL (Sum.elim X Y) = gramL X + gramL Y := by simp [gramL]

theorem lsq_rsmul (c : ℝ) (X : ι → Mat d) : lsq (c • X) = c ^ 2 * lsq X := by
  rw [← lnorm_sq, lnorm_rsmul, mul_pow, sq_abs, lnorm_sq]

theorem gramR_rsmul (c : ℝ) (X : ι → Mat d) : gramR (c • X) = (c ^ 2) • gramR X := by
  simp [gramR, Finset.smul_sum, conjTranspose_smul, smul_smul, sq]

theorem gramL_rsmul (c : ℝ) (X : ι → Mat d) : gramL (c • X) = (c ^ 2) • gramL X := by
  simp [gramL, Finset.smul_sum, conjTranspose_smul, smul_smul, sq]

theorem lsq_lcat (X : κ → ι → Mat d) : lsq (lcat X) = ∑ k, lsq (X k) := by
  simp only [lsq, lcat, Fintype.sum_prod_type]

theorem gramR_lcat (X : κ → ι → Mat d) : gramR (lcat X) = ∑ k, gramR (X k) := by
  simp only [gramR, lcat, Fintype.sum_prod_type]

theorem gramL_lcat (X : κ → ι → Mat d) : gramL (lcat X) = ∑ k, gramL (X k) := by
  simp only [gramL, lcat, Fintype.sum_prod_type]

theorem gramR_lmul (X : ι → Mat d) (Y : κ → Mat d) : gramR (lmul X Y) = ∑ j, (Y j)ᴴ * gramR X * Y j := by
  simp only [gramR, lmul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem gramL_lmul (X : ι → Mat d) (Y : κ → Mat d) : gramL (lmul X Y) = ∑ i, X i * gramL Y * (X i)ᴴ := by
  simp only [gramL, lmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem Full.lmul {X : ι → Mat d} {Y : κ → Mat d} (hX : Full X) (hY : Full Y) : Full (lmul X Y) := by
  constructor
  · rw [gramR_lmul, hX.1]; simpa [gramR] using hY.1
  · rw [gramL_lmul, hY.2]; simpa [gramL] using hX.2

theorem Bdd.lmul {X : ι → Mat d} {Y : κ → Mat d} (hX : Bdd X) (hY : Bdd Y) : Bdd (lmul X Y) := by
  constructor
  · have h : (∑ j, (Y j)ᴴ * (1 - gramR X) * Y j).PosSemidef :=
      posSemidef_sum _ fun j _ => hX.1.conjTranspose_mul_mul_same _
    have e : 1 - gramR (Proof.lmul X Y) = (1 - gramR Y) + ∑ j, (Y j)ᴴ * (1 - gramR X) * Y j := by
      rw [gramR_lmul]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      rw [show ∑ j, (Y j)ᴴ * Y j = gramR Y from rfl]; abel
    rw [e]; exact hY.1.add h
  · have h : (∑ i, X i * (1 - gramL Y) * (X i)ᴴ).PosSemidef :=
      posSemidef_sum _ fun i _ => hY.2.mul_mul_conjTranspose_same _
    have e : 1 - gramL (Proof.lmul X Y) = (1 - gramL X) + ∑ i, X i * (1 - gramL Y) * (X i)ᴴ := by
      rw [gramL_lmul]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      rw [show ∑ i, X i * (X i)ᴴ = gramL X from rfl]; abel
    rw [e]; exact hX.2.add h

/-- Equal mixture of a list and its entrywise adjoint. -/
def lsymm (Z : ι → Mat d) : ι ⊕ ι → Mat d := ((√2 : ℝ)⁻¹ : ℝ) • Sum.elim Z (ladj Z)

theorem inv_sqrt_two_sq : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

theorem inv_sqrt_card_sq (κ : Type*) [Fintype κ] : ((√(Fintype.card κ : ℝ))⁻¹) ^ 2 = (Fintype.card κ : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem Full.unit (B : UMat d) : Full (fun _ : Unit => (B : Mat d)) := by
  constructor <;> simp [gramR, gramL, coe_mul_conjTranspose, coe_conjTranspose_mul]

theorem posSemidef_rsmul {x : Mat d} (h : x.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • x).PosSemidef := by
  have : c • x = (c : ℂ) • x := by ext; simp
  rw [this]; exact h.smul (by exact_mod_cast hc)

theorem lsq_lavg (X : κ → ι → Mat d) : lsq (lavg X) = (Fintype.card κ : ℝ)⁻¹ * ∑ k, lsq (X k) := by
  rw [lavg, lsq_rsmul, inv_sqrt_card_sq, lsq_lcat]

theorem gramR_lavg (X : κ → ι → Mat d) : gramR (lavg X) = (Fintype.card κ : ℝ)⁻¹ • ∑ k, gramR (X k) := by
  rw [lavg, gramR_rsmul, inv_sqrt_card_sq, gramR_lcat]

theorem gramL_lavg (X : κ → ι → Mat d) : gramL (lavg X) = (Fintype.card κ : ℝ)⁻¹ • ∑ k, gramL (X k) := by
  rw [lavg, gramL_rsmul, inv_sqrt_card_sq, gramL_lcat]

theorem avg_const [Nonempty κ] (x : Mat d) : (Fintype.card κ : ℝ)⁻¹ • ∑ _k : κ, x = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem Full.lavg [Nonempty κ] {X : κ → ι → Mat d} (h : ∀ k, Full (X k)) : Full (lavg X) := by
  constructor
  · rw [gramR_lavg]; simp only [(h _).1, avg_const]
  · rw [gramL_lavg]; simp only [(h _).2, avg_const]

theorem Bdd.lavg [Nonempty κ] {X : κ → ι → Mat d} (h : ∀ k, Bdd (X k)) : Bdd (lavg X) := by
  have e : ∀ g : κ → Mat d, 1 - (Fintype.card κ : ℝ)⁻¹ • ∑ k, g k = (Fintype.card κ : ℝ)⁻¹ • ∑ k, (1 - g k) := by
    intro g; rw [Finset.sum_sub_distrib, smul_sub, avg_const]
  constructor
  · rw [gramR_lavg, e]; exact posSemidef_rsmul (posSemidef_sum _ fun k _ => (h k).1) (by positivity)
  · rw [gramL_lavg, e]; exact posSemidef_rsmul (posSemidef_sum _ fun k _ => (h k).2) (by positivity)

/-- A uniform mixture is close to another as soon as all its members are. -/
theorem lnorm_lavg_sub_le {X Y : κ → ι → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, lnorm (X k - Y k) ≤ r) :
    lnorm (lavg X - lavg Y) ≤ r := by
  have e : lavg X - lavg Y = lavg (X - Y) := by rw [lavg, lavg, ← smul_sub]; rfl
  rw [e]
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lsq_lavg]
  have h1 : ∑ k, lsq ((X - Y) k) ≤ Fintype.card κ * r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (h k) 2
  calc _ ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ * r ^ 2) := by gcongr
    _ = ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * r ^ 2 := by ring
    _ ≤ 1 * r ^ 2 := by gcongr; exact inv_mul_le_one
    _ = r ^ 2 := one_mul _

/-- The covariance of a list, a matrix on the coordinates of `Mat d`. -/
def cov (Z : ι → Mat d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun p q => ∑ i, Z i p.1 p.2 * star (Z i q.1 q.2)

/-- Taking the adjoint of every entry preserves the covariance. -/
def LSym (Z : ι → Mat d) : Prop := cov (ladj Z) = cov Z

theorem cov_ladj (Z : ι → Mat d) (p q) : cov (ladj Z) p q = cov Z q.swap p.swap := by
  simp [cov, ladj, mul_comm]

theorem cov_sum (X : ι → Mat d) (Y : κ → Mat d) : cov (Sum.elim X Y) = cov X + cov Y := by
  ext p q; simp [cov]

theorem cov_rsmul (c : ℝ) (X : ι → Mat d) : cov (c • X) = (c ^ 2) • cov X := by
  ext p q; simp only [cov, Pi.smul_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring

theorem cov_comp_equiv (e : κ ≃ ι) (X : ι → Mat d) : cov (fun k => X (e k)) = cov X := by
  ext p q; exact e.sum_comp fun i => X i p.1 p.2 * star (X i q.1 q.2)

theorem gramR_eq_cov (Z : ι → Mat d) (a b) : gramR Z a b = ∑ c, cov Z (c, b) (c, a) := by
  simp only [gramR, cov, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gramL_eq_cov (Z : ι → Mat d) (a b) : gramL Z a b = ∑ c, cov Z (a, c) (b, c) := by
  simp only [gramL, cov, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

theorem gramR_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : gramR X = gramR Y := by
  ext a b; rw [gramR_eq_cov, gramR_eq_cov, h]

theorem map_apply_eq (T : Mat d →ₗ[ℂ] Mat d) (x : Mat d) (a b : Fin d) :
    T x a b = ∑ r : Fin d × Fin d, x r.1 r.2 * T (single r.1 r.2 1) a b := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [show single e f (x e f) = x e f • single e f (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    Matrix.smul_apply, smul_eq_mul]

theorem cov_map (T : Mat d →ₗ[ℂ] Mat d) (Z : ι → Mat d) (p q : Fin d × Fin d) :
    cov (fun i => T (Z i)) p q
      = ∑ r, ∑ s, cov Z r s * (T (single r.1 r.2 1) p.1 p.2 * star (T (single s.1 s.2 1) q.1 q.2)) := by
  have h1 : ∀ i, T (Z i) p.1 p.2 * star (T (Z i) q.1 q.2) = ∑ r : Fin d × Fin d, ∑ s : Fin d × Fin d,
      Z i r.1 r.2 * star (Z i s.1 s.2) * (T (single r.1 r.2 1) p.1 p.2 * star (T (single s.1 s.2 1) q.1 q.2)) := by
    intro i
    rw [map_apply_eq T (Z i) p.1 p.2, map_apply_eq T (Z i) q.1 q.2, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [star_mul']; ring
  simp only [cov, h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- A linear map applied to every entry acts on covariances. -/
theorem cov_map_congr {X : ι → Mat d} {Y : κ → Mat d} (T : Mat d →ₗ[ℂ] Mat d) (h : cov X = cov Y) :
    cov (fun i => T (X i)) = cov fun k => T (Y k) := by
  ext p q; rw [cov_map, cov_map, h]

/-- Conjugation as a linear map on matrices. -/
def conjLin (u : UMat d) : Mat d →ₗ[ℂ] Mat d where
  toFun x := (u : Mat d) * x * (u : Mat d)ᴴ
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp

theorem cov_lconj_congr {X : ι → Mat d} {Y : κ → Mat d} (u : UMat d) (h : cov X = cov Y) :
    cov (lconj u X) = cov (lconj u Y) := cov_map_congr (conjLin u) h

theorem LSym.lconj {X : ι → Mat d} (h : LSym X) (u : UMat d) : LSym (lconj u X) := by
  rw [LSym, ← lconj_ladj]; exact cov_lconj_congr u h

theorem LSym.sum {X : ι → Mat d} {Y : κ → Mat d} (hX : LSym X) (hY : LSym Y) : LSym (Sum.elim X Y) := by
  have : ladj (Sum.elim X Y) = Sum.elim (ladj X) (ladj Y) := by ext (i | i) : 1 <;> rfl
  rw [LSym, this, cov_sum, cov_sum, hX, hY]

theorem LSym.rsmul {X : ι → Mat d} (h : LSym X) (c : ℝ) : LSym (c • X) := by
  have : ladj (c • X) = c • ladj X := by ext i : 1; simp [ladj, conjTranspose_smul]
  rw [LSym, this, cov_rsmul, cov_rsmul, h]

theorem LSym.herm {P : Mat d} (h : Pᴴ = P) : LSym (fun _ : Unit => P) := by
  rw [LSym, show ladj (fun _ : Unit => P) = fun _ => P from funext fun _ => h]

/-- A symmetrised copy of a symmetric list has the same covariance. -/
theorem cov_lsymm {Z : ι → Mat d} (h : LSym Z) : cov (lsymm Z) = cov Z := by
  rw [lsymm, cov_rsmul, cov_sum, h, inv_sqrt_two_sq, ← two_smul ℝ (cov Z), smul_smul]; norm_num

theorem LSym.gram_eq {Z : ι → Mat d} (h : LSym Z) : gramL Z = gramR Z := by
  rw [← gramR_ladj]; exact gramR_congr h

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Lists as matrices -/

section

namespace HotelGroupNotHyperlinear.Proof

open Matrix

open scoped Kronecker ComplexOrder

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- the index set of vectorised matrices -/
abbrev Vx (d : ℕ) := Fin d × Fin d

/-- left multiplication by `z` -/
def Lm (z : Mat d) : Matrix (Vx d) (Vx d) ℂ := z ⊗ₖ (1 : Mat d)

/-- right multiplication by `v` -/
def Rm (v : Mat d) : Matrix (Vx d) (Vx d) ℂ := (1 : Mat d) ⊗ₖ vᵀ

/-- the matrix whose columns are the entries of the list -/
def colMat (X : ι → Mat d) : Matrix (Vx d) ι ℂ := Matrix.of fun p i => X i p.1 p.2

omit [Fintype ι] in
@[simp] theorem colMat_apply (X : ι → Mat d) (p : Vx d) (i : ι) :
    colMat X p i = X i p.1 p.2 := rfl

omit [Fintype ι] in
theorem Lm_mul_col (z : Mat d) (X : ι → Mat d) :
    Lm z * colMat X = colMat fun i => z * X i := by
  ext p i
  simp [Lm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq]

omit [Fintype ι] in
theorem Rm_mul_col (v : Mat d) (X : ι → Mat d) :
    Rm v * colMat X = colMat fun i => X i * v := by
  ext p i
  simp [Rm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_ite_eq, mul_comm]

theorem cov_eq (X : ι → Mat d) : cov X = colMat X * (colMat X)ᴴ := by
  ext p q
  simp [cov, Matrix.mul_apply]

theorem fsq_col (X : ι → Mat d) : fsq (colMat X) = ∑ i, fsq (X i) := by
  rw [fsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq, Fintype.sum_prod_type]
  rfl

/-- quadratic expressions in a list depend only on its covariance -/
theorem fsq_mul_col {k : Type*} [Fintype k] (M : Matrix k (Vx d) ℂ) (X : ι → Mat d) :
    fsq (M * colMat X) = (trace (M * cov X * Mᴴ)).re := by
  rw [← fsq_conjTranspose, fsq_eq_ip, ip, conjTranspose_conjTranspose, conjTranspose_mul, cov_eq]
  simp only [Matrix.mul_assoc]

theorem sum_fsq_mul_list {z : ι → Mat d} (hz : ∑ i, (z i)ᴴ * z i = 1)
    (x : Mat d) : ∑ i, fsq (z i * x) = fsq x := sum_fsq_mul_left z hz x

theorem fsq_one : fsq (1 : Mat d) = d := by
  simp [fsq, Matrix.one_apply, apply_ite, Finset.sum_ite_eq]

theorem msq_eq_fsq (x : Mat d) : msq x = fsq x / d := rfl

theorem lsq_eq_fsq (X : ι → Mat d) : lsq X = (∑ i, fsq (X i)) / d := by
  rw [lsq, Finset.sum_div]; rfl

theorem sum_fsq_eq (X : ι → Mat d) : ∑ i, fsq (X i) = d * lsq X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [fsq]
  · have : (d : ℝ) ≠ 0 := by positivity
    rw [lsq_eq_fsq]; field_simp

/-- a full list has plain squared norm `d` -/
theorem Full.sum_fsq {X : ι → Mat d} (hX : Full X) : ∑ i, fsq (X i) = d := by
  have h1 := sum_fsq_mul_list hX.1 1
  simpa only [Matrix.mul_one, fsq_one] using h1

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Combinations of positive forms -/

section

namespace HotelGroupNotHyperlinear.Proof

open Matrix

open scoped ComplexOrder

noncomputable section

variable {k h ι : Type*} [Fintype k] [Fintype h] [Fintype ι]

/-- the price of the predictor `F` -/
def rcost (R : Matrix k h ℂ) (Δ : Matrix h h ℂ) (a : ℝ) (F : Matrix k h ℂ) : ℝ :=
  (trace ((R - F) * Δ * (R - F)ᴴ)).re + a * fsq F

theorem rcost_affine (R : Matrix k h ℂ) (Δ Δ' : Matrix h h ℂ) (a : ℝ) (F : Matrix k h ℂ)
    {s t : ℝ} (hst : s + t = 1) :
    rcost R (s • Δ + t • Δ') a F = s * rcost R Δ a F + t * rcost R Δ' a F := by
  have h1 : (R - F) * (s • Δ + t • Δ') * (R - F)ᴴ =
      s • ((R - F) * Δ * (R - F)ᴴ) + t • ((R - F) * Δ' * (R - F)ᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul]
  rw [rcost, rcost, rcost, h1, trace_add, trace_smul, trace_smul, Complex.add_re,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  linear_combination (-(a * fsq F)) * hst

omit [Fintype h] in
theorem posSemidef_combo {Δ Δ' : Matrix h h ℂ} (hΔ : Δ.PosSemidef) (hΔ' : Δ'.PosSemidef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : (s • Δ + t • Δ').PosSemidef := by
  have h1 : ∀ (r : ℝ) (M : Matrix h h ℂ), r • M = (r : ℂ) • M := fun r M => by
    ext i j; simp
  rw [h1, h1]
  exact (hΔ.smul (by exact_mod_cast hs)).add (hΔ'.smul (by exact_mod_cast ht))

theorem rcost_continuous (R : Matrix k h ℂ) (a : ℝ) (F : Matrix k h ℂ) :
    Continuous fun Δ : Matrix h h ℂ => rcost R Δ a F := by
  unfold rcost
  fun_prop

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Covariances are positive -/

section

namespace HotelGroupNotHyperlinear.Proof

open Matrix

open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {v : ι → Mat d} {a : ι → ℝ} {w : κ → Mat d} {b : κ → ℝ}

theorem cov_posSemidef (X : ι → Mat d) : (cov X).PosSemidef := by
  rw [cov_eq]; exact posSemidef_self_mul_conjTranspose _

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Energy -/

section

open scoped ComplexOrder Matrix

open Matrix

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

/-- Squared energy of a list. -/
def esq (u : σ → UMat d) (Z : ι → Mat d) : ℝ := ∑ s, lsq (lconj (u s) Z - Z)

/-- Energy of a list. -/
def energy (u : σ → UMat d) (Z : ι → Mat d) : ℝ := √(esq u Z)

/-- The list of all displacements. -/
def edisp (u : σ → UMat d) (Z : ι → Mat d) : σ × ι → Mat d := lcat fun s => lconj (u s) Z - Z

/-- Symmetric full lists of energy at most `α`. -/
def Good (u : σ → UMat d) (α : ℝ) (Z : ι → Mat d) : Prop := LSym Z ∧ Full Z ∧ energy u Z ≤ α

theorem esq_eq (u : σ → UMat d) (Z : ι → Mat d) : esq u Z = lsq (edisp u Z) := (lsq_lcat _).symm

theorem energy_eq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z = lnorm (edisp u Z) := by
  rw [energy, esq_eq, lnorm]

theorem esq_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ esq u Z := Finset.sum_nonneg fun _ _ => lsq_nonneg _

theorem energy_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ energy u Z := Real.sqrt_nonneg _

theorem energy_sq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z ^ 2 = esq u Z := Real.sq_sqrt (esq_nonneg u Z)

theorem edisp_sub (u : σ → UMat d) (X Y : ι → Mat d) : edisp u X - edisp u Y = edisp u (X - Y) := by
  ext p : 1; simp only [edisp, lcat, Pi.sub_apply, lconj_sub]; abel

theorem lnorm_disp_le (u : UMat d) (X : ι → Mat d) : lnorm (lconj u X - X) ≤ 2 * lnorm X := by
  have := lnorm_add_le (lconj u X) (-X)
  rw [lnorm_neg, lnorm_lconj, ← sub_eq_add_neg] at this; linarith

/-- Energy is Lipschitz, with a constant depending only on the number of generators. -/
theorem energy_le_add (u : σ → UMat d) (X Y : ι → Mat d) :
    energy u X ≤ energy u Y + 2 * Fintype.card σ * lnorm (X - Y) := by
  have h1 : energy u X ≤ energy u Y + energy u (X - Y) := by
    simp only [energy_eq, ← edisp_sub]; exact lnorm_le_add _ _
  have h2 : energy u (X - Y) ≤ 2 * Fintype.card σ * lnorm (X - Y) := by
    refine Real.sqrt_le_iff.2 ⟨by have := lnorm_nonneg (X - Y); positivity, ?_⟩
    have : esq u (X - Y) ≤ Fintype.card σ * (2 * lnorm (X - Y)) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
      rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (lnorm_disp_le _ _) 2
    refine this.trans ?_
    have hc : (Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    calc (Fintype.card σ : ℝ) * (2 * lnorm (X - Y)) ^ 2 ≤ (Fintype.card σ : ℝ) ^ 2 * (2 * lnorm (X - Y)) ^ 2 := by gcongr
      _ = (2 * Fintype.card σ * lnorm (X - Y)) ^ 2 := by ring
  linarith

theorem Good.one (u : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) : Good u α (fun _ : Unit => (1 : Mat d)) := by
  refine ⟨LSym.herm conjTranspose_one, by simpa using Full.unit (1 : UMat d), ?_⟩
  have : esq u (fun _ : Unit => (1 : Mat d)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : lconj (u s) (fun _ : Unit => (1 : Mat d)) - (fun _ => 1) = 0 := by
      ext i : 1; simp [lconj, coe_mul_conjTranspose]
    rw [this, ← lnorm_sq, lnorm_zero]; norm_num
  rw [energy, this, Real.sqrt_zero]; exact hα

end

end HotelGroupNotHyperlinear.Proof

end

/-! ## Products with one unitary matrix -/

section

namespace HotelGroupNotHyperlinear.Proof.Hotel

open Matrix

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ A : Type*} [Fintype ι] [Fintype κ] [Fintype A]

/-! ### One unitary factor -/

theorem lnorm_mulu (Z : ι → Mat d) (u : UMat d) : lnorm (fun i => Z i * (u : Mat d)) = lnorm Z := by
  simp only [lnorm, lsq, msq_mul_unitary]

theorem gramR_mulu (Z : ι → Mat d) (u : UMat d) :
    gramR (fun i => Z i * (u : Mat d)) = (u : Mat d)ᴴ * gramR Z * (u : Mat d) := by
  have h : ∀ i, (Z i * (u : Mat d))ᴴ * (Z i * (u : Mat d)) = (u : Mat d)ᴴ * ((Z i)ᴴ * Z i) * (u : Mat d) :=
    fun i => by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  simp only [gramR, h]
  rw [Matrix.mul_sum, Matrix.sum_mul]

theorem gramL_mulu (Z : ι → Mat d) (u : UMat d) : gramL (fun i => Z i * (u : Mat d)) = gramL Z := by
  have h : ∀ i, Z i * (u : Mat d) * (Z i * (u : Mat d))ᴴ = Z i * (Z i)ᴴ := fun i => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (u : Mat d), coe_mul_conjTranspose, Matrix.one_mul]
  simp only [gramL, h]

theorem full_mulu {Z : ι → Mat d} (hZ : Full Z) (u : UMat d) : Full fun i => Z i * (u : Mat d) :=
  ⟨by rw [gramR_mulu, hZ.1, Matrix.mul_one, coe_conjTranspose_mul], by rw [gramL_mulu, hZ.2]⟩

theorem bdd_mulu {Z : ι → Mat d} (hZ : Bdd Z) (u : UMat d) : Bdd fun i => Z i * (u : Mat d) := by
  constructor
  · have h := posSemidef_one_sub_conj u⁻¹ hZ.1
    rw [coe_inv_eq, conjTranspose_conjTranspose] at h
    rw [gramR_mulu]
    exact h
  · rw [gramL_mulu]
    exact hZ.2

/-- Errors in a product with one matrix behind add up. -/
theorem right_close (b : Mat d) (u : UMat d) {Z : ι → Mat d} (hZ : Bdd Z) (Z' : ι → Mat d) :
    lnorm ((fun i => Z i * b) - fun i => Z' i * (u : Mat d)) ≤ mnorm (b - (u : Mat d)) + lnorm (Z - Z') := by
  have e : ((fun i => Z i * b) - fun i => Z' i * (u : Mat d))
      = (fun i => Z i * (b - (u : Mat d))) + fun i => (Z - Z') i * (u : Mat d) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  refine (lnorm_add_le _ _).trans (add_le_add ?_ (lnorm_mulu (Z - Z') u).le)
  exact Real.sqrt_le_sqrt (lsq_mul_right_le (b - (u : Mat d)) hZ.1)

theorem lconj_mulu (u y : UMat d) (Z : ι → Mat d) :
    lconj u (fun i => Z i * (y : Mat d)) = fun i => lconj u Z i * ((u * y * u⁻¹ : UMat d) : Mat d) := by
  funext i
  show (u : Mat d) * (Z i * (y : Mat d)) * (u : Mat d)ᴴ
    = (u : Mat d) * Z i * (u : Mat d)ᴴ * ((u : Mat d) * (y : Mat d) * (u : Mat d)ᴴ)
  calc (u : Mat d) * (Z i * (y : Mat d)) * (u : Mat d)ᴴ
      = (u : Mat d) * Z i * 1 * ((y : Mat d) * (u : Mat d)ᴴ) := by
        rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← coe_conjTranspose_mul u]; simp only [Matrix.mul_assoc]

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## Energy seen from another place -/

section

open Matrix

open scoped ComplexOrder

namespace HotelGroupNotHyperlinear.Proof.Hotel

set_option linter.unusedSectionVars false

noncomputable section

section lists

variable {d : ℕ} {ι ι' κ μ ν τ σ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype τ] [Fintype σ]

/-! ### Energies seen from another place -/

/-- What `u` does to a list that was carried by `v`, `v⁻¹ u v` does to the list before. -/
theorem lsq_carry (u v : UMat d) (Z : ι → Mat d) :
    lsq (lconj u (lconj v Z) - lconj v Z) = lsq (lconj (v⁻¹ * u * v) Z - Z) := by
  have e : v * (v⁻¹ * u * v) = u * v := by group
  rw [← lsq_lconj v (lconj (v⁻¹ * u * v) Z - Z), lconj_sub, ← lconj_mul u v, ← lconj_mul v (v⁻¹ * u * v), e]

theorem lnorm_carry (u v : UMat d) (Z : ι → Mat d) :
    lnorm (lconj u (lconj v Z) - lconj v Z) = lnorm (lconj (v⁻¹ * u * v) Z - Z) :=
  congrArg Real.sqrt (lsq_carry u v Z)

end lists

end

end HotelGroupNotHyperlinear.Proof.Hotel

end

/-! ## Lists one after the other -/

section

open Filter Matrix

open scoped Matrix ComplexOrder

namespace HotelGroupNotHyperlinear.Proof

set_option linter.unusedSectionVars false

noncomputable section

theorem lnorm_lcat_le {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (X : κ → ι → Mat d) :
    lnorm (lcat X) ≤ ∑ k, lnorm (X k) := by
  classical
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => lnorm_nonneg _, ?_⟩
  rw [lsq_lcat]
  simp only [← lnorm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => lnorm_nonneg _

theorem lnorm_lcat_unit {d : ℕ} {ι : Type*} [Fintype ι] (X : ι → Mat d) : lnorm (lcat fun _ : Unit => X) = lnorm X := by
  rw [lnorm, lsq_lcat]; simp [lnorm]

end

end HotelGroupNotHyperlinear.Proof

end
