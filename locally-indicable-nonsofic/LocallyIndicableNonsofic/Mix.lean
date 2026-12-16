/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Lists

/-!
# Mixtures and covariances

A mixture is built from three operations: concatenation of two lists (`Sum.elim`), concatenation of a finite family (`lcat`), and multiplication by a real scalar.
Squared norms, marginals and covariances are additive under the first two and quadratic in the scalar.
The covariance `cov Z = ∑ᵢ |zᵢ⟩⟨zᵢ|` forgets the labels of a list and nothing else that we use.
-/

@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace LocallyIndicableNonsofic

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι ι' κ μ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

/-! ## Additivity -/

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
    have e : 1 - gramR (LocallyIndicableNonsofic.lmul X Y) = (1 - gramR Y) + ∑ j, (Y j)ᴴ * (1 - gramR X) * Y j := by
      rw [gramR_lmul]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      rw [show ∑ j, (Y j)ᴴ * Y j = gramR Y from rfl]; abel
    rw [e]; exact hY.1.add h
  · have h : (∑ i, X i * (1 - gramL Y) * (X i)ᴴ).PosSemidef :=
      posSemidef_sum _ fun i _ => hY.2.mul_mul_conjTranspose_same _
    have e : 1 - gramL (LocallyIndicableNonsofic.lmul X Y) = (1 - gramL X) + ∑ i, X i * (1 - gramL Y) * (X i)ᴴ := by
      rw [gramL_lmul]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      rw [show ∑ i, X i * (X i)ᴴ = gramL X from rfl]; abel
    rw [e]; exact hX.2.add h

/-! ## The three mixtures we use -/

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

/-! ## Covariance -/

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
theorem cov_lcat (X : κ → ι → Mat d) : cov (lcat X) = ∑ k, cov (X k) := by
  ext p q; simp [cov, lcat, Fintype.sum_prod_type, Matrix.sum_apply]
theorem cov_zero : cov (0 : ι → Mat d) = 0 := by ext p q; simp [cov]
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
theorem gramL_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : gramL X = gramL Y := by
  ext a b; rw [gramL_eq_cov, gramL_eq_cov, h]
theorem lsq_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : lsq X = lsq Y := by
  rw [lsq_eq_gramR, lsq_eq_gramR, gramR_congr h]

/-- Covariance of an independent product. -/
theorem cov_lmul (X : ι → Mat d) (Y : κ → Mat d) (p q) :
    cov (lmul X Y) p q = ∑ e, ∑ f, cov X (p.1, e) (q.1, f) * cov Y (e, p.2) (f, q.2) := by
  simp only [cov, lmul, Matrix.mul_apply, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul_sum]
  have h1 : ∀ i j, (∑ e, ∑ f, X i p.1 e * Y j e p.2 * (star (X i q.1 f) * star (Y j f q.2)))
      = ∑ e, ∑ f, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) := fun i j =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  simp only [h1]
  calc _ = ∑ i, ∑ e, ∑ j, ∑ f, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ j, ∑ f, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) := Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ f, ∑ j, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm

theorem cov_lmul_congr {X : ι → Mat d} {X' : ι' → Mat d} {Y : κ → Mat d} {Y' : μ → Mat d}
    (hX : cov X = cov X') (hY : cov Y = cov Y') : cov (lmul X Y) = cov (lmul X' Y') := by
  ext p q; rw [cov_lmul, cov_lmul, hX, hY]
theorem cov_lmul_assoc (X : ι → Mat d) (Y : κ → Mat d) (Z : μ → Mat d) :
    cov (lmul (lmul X Y) Z) = cov (lmul X (lmul Y Z)) := by
  rw [← cov_comp_equiv (Equiv.prodAssoc ι κ μ) (lmul X (lmul Y Z))]
  congr 1; ext p : 1; simp [lmul, Matrix.mul_assoc]
theorem cov_ladj_lmul (X : ι → Mat d) (Y : κ → Mat d) : cov (ladj (lmul X Y)) = cov (lmul (ladj Y) (ladj X)) := by
  rw [← cov_comp_equiv (Equiv.prodComm ι κ) (lmul (ladj Y) (ladj X))]
  congr 1; ext p : 1; simp [lmul, ladj]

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

/-! ## Symmetric lists -/

theorem LSym.lconj {X : ι → Mat d} (h : LSym X) (u : UMat d) : LSym (lconj u X) := by
  rw [LSym, ← lconj_ladj]; exact cov_lconj_congr u h
theorem LSym.sum {X : ι → Mat d} {Y : κ → Mat d} (hX : LSym X) (hY : LSym Y) : LSym (Sum.elim X Y) := by
  have : ladj (Sum.elim X Y) = Sum.elim (ladj X) (ladj Y) := by ext (i | i) : 1 <;> rfl
  rw [LSym, this, cov_sum, cov_sum, hX, hY]
theorem LSym.rsmul {X : ι → Mat d} (h : LSym X) (c : ℝ) : LSym (c • X) := by
  have : ladj (c • X) = c • ladj X := by ext i : 1; simp [ladj, conjTranspose_smul]
  rw [LSym, this, cov_rsmul, cov_rsmul, h]
theorem LSym.lcat {X : κ → ι → Mat d} (h : ∀ k, LSym (X k)) : LSym (lcat X) := by
  have : ladj (LocallyIndicableNonsofic.lcat X) = LocallyIndicableNonsofic.lcat fun k => ladj (X k) := rfl
  rw [LSym, this, cov_lcat, cov_lcat]; exact Finset.sum_congr rfl fun k _ => h k
theorem LSym.lavg {X : κ → ι → Mat d} (h : ∀ k, LSym (X k)) : LSym (lavg X) := (LSym.lcat h).rsmul _
theorem LSym.herm {P : Mat d} (h : Pᴴ = P) : LSym (fun _ : Unit => P) := by
  rw [LSym, show ladj (fun _ : Unit => P) = fun _ => P from funext fun _ => h]
theorem LSym.mul_mul {Y : ι → Mat d} {Q : κ → Mat d} (hY : LSym Y) (hQ : LSym Q) : LSym (lmul (lmul Y Q) Y) := by
  rw [LSym, cov_ladj_lmul, cov_lmul_assoc]
  refine cov_lmul_congr hY ?_
  rw [cov_ladj_lmul]; exact cov_lmul_congr hQ hY

theorem LSym.gram_eq {Z : ι → Mat d} (h : LSym Z) : gramL Z = gramR Z := by
  rw [← gramR_ladj]; exact gramR_congr h

end

end LocallyIndicableNonsofic
