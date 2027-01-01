/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Det.Main

/-!
# The Jacobian of a natural map, as a statement about matrices

This file proves `JacobianBound`. The derivative `D` of a natural map satisfies `K D = h C`, where
`(w · C v)² ≤ (w · H w) (v · v) / N`, by the inequality of Cauchy and Schwarz and because at the
source point the mean of `dβ(v)²` is `(v · v) / N`. So
`C Cᵀ ≤ H / N`, hence `det C ² ≤ det H / N ^ N`, and `detInequality` gives `|det D| ≤ 1`. If
`|det D| = 1`, then `H = 1 / N` and `K = h / N`; so `D` does not increase lengths, and as its
determinant is `±1`, it is orthogonal.

The argument is due to G. Besson, G. Courtois and S. Gallot.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- If `1 - H` is positive definite, then so is the mean Hessian. -/
theorem meanHess_posDef {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T) {δ : ℝ}
    (hδ : 1 ≤ δ) {H : Matrix n n ℝ} (hH : H.PosSemidef) (h1 : (1 - H).PosDef) :
    (meanHess δ T H).PosDef :=
  h1.add_posSemidef ((hT.pos H hH).smul (sub_nonneg.2 hδ))

omit [DecidableEq n] in
theorem dotProduct_mul_transpose_mulVec (C : Matrix n n ℝ) (w : n → ℝ) :
    w ⬝ᵥ C *ᵥ (Cᵀ *ᵥ w) = (Cᵀ *ᵥ w) ⬝ᵥ (Cᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- From `s² ≤ a s` with `s ≥ 0` and `a ≥ 0` follows `s ≤ a`. -/
theorem le_of_sq_le_mul {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (h : s ^ 2 ≤ a * s) : s ≤ a := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]
    exact ha
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq]
    exact h

omit [DecidableEq n] in
/-- The bound `(w · C v)² ≤ (w · H w) (v · v) / N` says that `C Cᵀ ≤ H / N`. -/
theorem sub_posSemidef_of_bound {H C : Matrix n n ℝ} {N : ℝ} (hN : 0 < N) (hH : H.PosSemidef)
    (hC : ∀ v w : n → ℝ, (w ⬝ᵥ C *ᵥ v) ^ 2 ≤ (w ⬝ᵥ H *ᵥ w) * ((v ⬝ᵥ v) / N)) :
    ((1 / N) • H - C * Cᵀ).PosSemidef := by
  have hN1 : 0 ≤ 1 / N := (one_div_pos.2 hN).le
  have hCC : (C * Cᵀ).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose C
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ((hH.smul hN1).1.sub hCC.1) fun w => ?_
  have hw : 0 ≤ w ⬝ᵥ H *ᵥ w := by
    have h := hH.dotProduct_mulVec_nonneg w
    rwa [star_trivial] at h
  have hs : 0 ≤ (Cᵀ *ᵥ w) ⬝ᵥ (Cᵀ *ᵥ w) := by
    have h := dotProduct_star_self_nonneg (Cᵀ *ᵥ w)
    rwa [star_trivial] at h
  have h := hC (Cᵀ *ᵥ w) w
  rw [dotProduct_mul_transpose_mulVec] at h
  have h2 := le_of_sq_le_mul hs (mul_nonneg hN1 hw) (h.trans (le_of_eq (by ring)))
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_mul_transpose_mulVec]
  exact sub_nonneg.2 h2

/-- A matrix between `0` and `1` with determinant one is the identity. -/
theorem eq_one_of_det_eq_one {G : Matrix n n ℝ} (hG : G.PosSemidef) (h1 : (1 - G).PosSemidef)
    (hdet : G.det = 1) : G = 1 := by
  obtain ⟨V, l, hV1, hV2, hl, hGV⟩ := exists_diagonal hG
  have hprod : ∏ j, l j = 1 := by
    rw [← det_of_diagonal hV1 hV2 l, ← hGV, hdet]
  have hl0 : ∀ j, 0 < l j := by
    have h : ∏ j, l j ≠ 0 := by
      rw [hprod]
      exact one_ne_zero
    exact fun j => lt_of_le_of_ne (hl j)
      (Ne.symm (Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)))
  have hle : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ 1 - l j := by
    intro j _
    have h := h1.conjTranspose_mul_mul_same V
    rw [conjTranspose_eq_transpose_of_trivial, hGV, one_sub_conj hV2] at h
    have h2 := h.diag_nonneg (i := j)
    rwa [diag_eigen hV1] at h2
  have hlog : ∑ j, Real.log (l j) = 0 := by
    rw [← Real.log_prod fun j _ => (hl0 j).ne', hprod, Real.log_one]
  have hzero : ∑ j, (1 - l j) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hle)
    have h : ∑ j, (1 - l j) ≤ ∑ j, -Real.log (l j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := Real.log_le_sub_one_of_pos (hl0 j)
      linarith
    rwa [Finset.sum_neg_distrib, hlog, neg_zero] at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hle).1 hzero
  have e : diagonal l = (1 : Matrix n n ℝ) := by
    rw [← diagonal_one]
    congr 1
    funext j
    have h := hall j (Finset.mem_univ j)
    linarith
  rw [hGV, e, Matrix.mul_one, hV2]

/-- A matrix that does not increase lengths and has determinant `±1` is orthogonal. -/
theorem orthogonal_of_contraction {D : Matrix n n ℝ}
    (hD : ∀ v : n → ℝ, (D *ᵥ v) ⬝ᵥ (D *ᵥ v) ≤ v ⬝ᵥ v) (hdet : |D.det| = 1) : Dᵀ * D = 1 := by
  have hDD : (Dᵀ * D).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self D
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine eq_one_of_det_eq_one hDD ?_ ?_
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hDD.1) fun v => ?_
    have e : v ⬝ᵥ Dᵀ *ᵥ (D *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    rw [star_trivial, sub_mulVec, dotProduct_sub, one_mulVec, ← mulVec_mulVec, e]
    exact sub_nonneg.2 (hD v)
  · rw [det_mul, det_transpose, ← sq, ← sq_abs, hdet, one_pow]

/-- **The matrix form of the Jacobian bound**, with its case of equality. -/
theorem jacobianBound : JacobianBound.{u} := by
  intro n _ _ T δ H C D hT hδ hδN hH htr h1 hKD hC
  obtain ⟨main, heq⟩ := detInequality n T δ H hT hδ hδN hH htr
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card n : ℝ) = N := ⟨_, rfl⟩
  rw [hN] at hδN hKD hC main heq
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = N + δ - 2 := ⟨_, rfl⟩
  rw [← hh] at hKD main heq
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < h := by linarith
  have hK : 0 < (meanHess δ T H).det := (meanHess_posDef hT hδ hH h1).det_pos
  have hdH := hH.det_nonneg
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (meanHess δ T H).det := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt H.det / (meanHess δ T H).det := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (Real.sqrt N / h) ^ Fintype.card n := ⟨_, rfl⟩
  rw [← hr, ← hR] at main heq
  rw [← hk] at hK
  have hr0 : 0 ≤ r := by
    rw [hr, ← hk]
    exact div_nonneg (Real.sqrt_nonneg _) hK.le
  have hr2 : r ^ 2 * k ^ 2 = H.det := by
    rw [hr, ← hk, div_pow, Real.sq_sqrt hdH, div_mul_cancel₀ _ (pow_ne_zero 2 hK.ne')]
  -- the constant `c = (h² / N) ^ N` satisfies `c R² = 1`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h ^ 2 * (1 / N)) ^ Fintype.card n := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact pow_pos (mul_pos (pow_pos hh0 2) (one_div_pos.2 hN0)) _
  have hcR : c * R ^ 2 = 1 := by
    have e : h ^ 2 * (1 / N) * (Real.sqrt N / h) ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt hN0.le]
      field
    rw [hc, hR, ← pow_mul, mul_comm (Fintype.card n) 2, pow_mul _ 2 (Fintype.card n),
      ← mul_pow, e, one_pow]
  -- the determinants of `C` and `D`
  have hdC : C.det ^ 2 ≤ (1 / N) ^ Fintype.card n * H.det := by
    have hCC : (C * Cᵀ).PosSemidef := by
      have h2 := posSemidef_self_mul_conjTranspose C
      rw [conjTranspose_eq_transpose_of_trivial] at h2
      exact h2
    have h2 := det_le_det hCC (sub_posSemidef_of_bound hN0 hH hC)
    rwa [det_mul, det_transpose, ← sq, det_smul] at h2
  have hdD : k * D.det = h ^ Fintype.card n * C.det := by
    rw [hk, ← det_mul, hKD, det_smul]
  have hD2 : D.det ^ 2 ≤ c * r ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hK 2)
    calc D.det ^ 2 * k ^ 2 = (h ^ Fintype.card n) ^ 2 * C.det ^ 2 := by
          rw [← mul_pow, ← mul_pow, ← hdD, mul_comm]
      _ ≤ (h ^ Fintype.card n) ^ 2 * ((1 / N) ^ Fintype.card n * H.det) :=
          mul_le_mul_of_nonneg_left hdC (sq_nonneg _)
      _ = c * r ^ 2 * k ^ 2 := by
          rw [mul_assoc c, hr2, hc, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul,
            mul_comm (Fintype.card n) 2]
  have hrR : c * r ^ 2 ≤ c * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 main 2) hc0.le
  refine ⟨(sq_le_one_iff_abs_le_one _).1 (by linarith), fun hD1 => ?_⟩
  -- the case of equality
  have hD3 : D.det ^ 2 = 1 := by rw [← sq_abs, hD1, one_pow]
  have hr3 : R ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_left (by linarith) hc0
  have hrR' : r = R := le_antisymm main (le_of_sq_le_sq hr3 hr0)
  have hcen := heq.1 hrR'
  have hDC : ∀ v : n → ℝ, D *ᵥ v = N • (C *ᵥ v) := by
    intro v
    have e1 : ((h / N) • D) *ᵥ v = (h • C) *ᵥ v := by
      rw [← hKD, hcen, meanHess_center hT δ N hN0.ne', ← hh, Matrix.smul_mul, Matrix.one_mul]
    rw [smul_mulVec, smul_mulVec] at e1
    have e2 := congrArg (fun x : n → ℝ => (N / h) • x) e1
    simp only [smul_smul] at e2
    rwa [div_mul_div_cancel₀ hh0.ne', div_self hN0.ne', one_smul,
      div_mul_cancel₀ _ hh0.ne'] at e2
  refine orthogonal_of_contraction (fun v => ?_) hD1
  have hs : 0 ≤ (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    have h2 := dotProduct_star_self_nonneg (D *ᵥ v)
    rwa [star_trivial] at h2
  have hv : 0 ≤ v ⬝ᵥ v := by
    have h2 := dotProduct_star_self_nonneg v
    rwa [star_trivial] at h2
  refine le_of_sq_le_mul hs hv ?_
  have b := hC v (D *ᵥ v)
  have e3 : (D *ᵥ v) ⬝ᵥ H *ᵥ (D *ᵥ v) = 1 / N * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) := by
    rw [hcen, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have e4 : (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = N * ((D *ᵥ v) ⬝ᵥ C *ᵥ v) := by
    conv_lhs => rw [hDC v, dotProduct_smul, smul_eq_mul, ← hDC v]
  rw [e3] at b
  calc ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) ^ 2 = N ^ 2 * ((D *ᵥ v) ⬝ᵥ C *ᵥ v) ^ 2 := by
        rw [← mul_pow, ← e4]
    _ ≤ N ^ 2 * (1 / N * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) * ((v ⬝ᵥ v) / N)) :=
        mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = (v ⬝ᵥ v) * ((D *ᵥ v) ⬝ᵥ (D *ᵥ v)) := by
        field

end QuaternionicCayleyMERigidity.Lib.Taut.Det
