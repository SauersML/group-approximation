/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Interlace.TwistNumber

/-!
# Coordinates for the twist number, and finiteness

Every real hyperbolic matrix with a non-zero lower left entry is conjugate to a diagonal one
(`exists_frame`), and for a diagonal matrix the coordinates of `Interlace.Coords` are the logarithms
of the two fixed points (`coordsDg`). So they exist in general (`nonempty_coords`).

`bounded`: the matrices of bounded trace that cross `Z` have, up to conjugation by powers of `Z`,
bounded entries. So only finitely many of them are integral (`finite_bounded`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.Interlace

open Matrix

local macro "fld" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ### Diagonal matrices -/

/-- The diagonal matrix with entries `u` and `u⁻¹`. -/
def dg : ℝˣ →* SpecialLinearGroup (Fin 2) ℝ where
  toFun u := ⟨!![(u : ℝ), 0; 0, ((u⁻¹ : ℝˣ) : ℝ)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
  map_one' := by
    refine Subtype.ext ?_
    change !![((1 : ℝˣ) : ℝ), 0; 0, (((1 : ℝˣ)⁻¹ : ℝˣ) : ℝ)] = (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [inv_one, Units.val_one, Matrix.one_fin_two]
  map_mul' u v := by
    refine Subtype.ext ?_
    change !![((u * v : ℝˣ) : ℝ), 0; 0, (((u * v)⁻¹ : ℝˣ) : ℝ)] =
      !![(u : ℝ), 0; 0, ((u⁻¹ : ℝˣ) : ℝ)] * !![(v : ℝ), 0; 0, ((v⁻¹ : ℝˣ) : ℝ)]
    rw [Matrix.mul_fin_two, mul_inv, Units.val_mul, Units.val_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add]

theorem dg_00 (u : ℝˣ) : (dg u).1 0 0 = u := rfl
theorem dg_01 (u : ℝˣ) : (dg u).1 0 1 = 0 := rfl
theorem dg_10 (u : ℝˣ) : (dg u).1 1 0 = 0 := rfl
theorem dg_11 (u : ℝˣ) : (dg u).1 1 1 = ((u⁻¹ : ℝˣ) : ℝ) := rfl

/-- The entries of a conjugate by a diagonal matrix. -/
theorem conj_dg (u : ℝˣ) (Z : SpecialLinearGroup (Fin 2) ℝ) :
    (dg u * Z * (dg u)⁻¹).1 0 0 = Z.1 0 0 ∧
    (dg u * Z * (dg u)⁻¹).1 0 1 = Z.1 0 1 * (u : ℝ) ^ 2 ∧
    (dg u * Z * (dg u)⁻¹).1 1 0 = Z.1 1 0 * ((u : ℝ) ^ 2)⁻¹ ∧
    (dg u * Z * (dg u)⁻¹).1 1 1 = Z.1 1 1 := by
  have hu : (u : ℝ) ≠ 0 := u.ne_zero
  have h : (dg u * Z * (dg u)⁻¹).1 = (dg u).1 * Z.1 * (dg u⁻¹).1 := by
    rw [← map_inv dg u]
    rfl
  rw [h]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, dg_00, dg_01, dg_10, dg_11, inv_inv,
    Units.val_inv_eq_inv_val, zero_mul, mul_zero, add_zero, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fld

/-- The entries of a conjugate of a diagonal matrix. -/
theorem conj_by (l : ℝˣ) (W : SpecialLinearGroup (Fin 2) ℝ) :
    (W * dg l * W⁻¹).1 0 1 = -(W.1 0 0 * W.1 0 1 * ((l : ℝ) - (l : ℝ)⁻¹)) ∧
    (W * dg l * W⁻¹).1 1 0 = W.1 1 0 * W.1 1 1 * ((l : ℝ) - (l : ℝ)⁻¹) ∧
    (W * dg l * W⁻¹).1 0 0 - (W * dg l * W⁻¹).1 1 1 =
      (W.1 0 0 * W.1 1 1 + W.1 0 1 * W.1 1 0) * ((l : ℝ) - (l : ℝ)⁻¹) := by
  have hi : (W⁻¹).1 = !![W.1 1 1, -W.1 0 1; -W.1 1 0, W.1 0 0] := by
    rw [← Matrix.adjugate_fin_two]
    exact Matrix.SpecialLinearGroup.coe_inv W
  have i00 : (W⁻¹).1 0 0 = W.1 1 1 := by rw [hi]; rfl
  have i01 : (W⁻¹).1 0 1 = -W.1 0 1 := by rw [hi]; rfl
  have i10 : (W⁻¹).1 1 0 = -W.1 1 0 := by rw [hi]; rfl
  have i11 : (W⁻¹).1 1 1 = W.1 0 0 := by rw [hi]; rfl
  have h : (W * dg l * W⁻¹).1 = W.1 * (dg l).1 * (W⁻¹).1 := rfl
  rw [h]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, dg_00, dg_01, dg_10, dg_11, i00, i01, i10, i11,
    Units.val_inv_eq_inv_val]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem comDet_dg (l : ℝˣ) (Z : SpecialLinearGroup (Fin 2) ℝ) :
    comDet (dg l).1 Z.1 = Z.1 0 1 * Z.1 1 0 * ((l : ℝ) - (l : ℝ)⁻¹) ^ 2 := by
  rw [comDet_eq, dg_00, dg_01, dg_10, dg_11, Units.val_inv_eq_inv_val]
  ring

theorem sub_inv_ne {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) : (l : ℝ) - (l : ℝ)⁻¹ ≠ 0 := by
  intro h
  have h1 : (l : ℝ) * ((l : ℝ) - (l : ℝ)⁻¹) = (l : ℝ) ^ 2 - 1 := by
    rw [mul_sub, mul_inv_cancel₀ l.ne_zero]
    ring
  rw [h, mul_zero] at h1
  linarith

theorem sq_pos' {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 :=
  lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))

theorem mul_sign {L y : ℝ} (hL : 0 < L) : (L * y < 0 ↔ y < 0) ∧ (0 < L * y ↔ 0 < y) :=
  ⟨⟨fun h => by
      by_contra h1
      exact absurd h (not_lt.2 (mul_nonneg hL.le (not_lt.1 h1))),
    fun h => mul_neg_of_pos_of_neg hL h⟩,
   ⟨fun h => by
      by_contra h1
      exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hL.le (not_lt.1 h1))),
    fun h => mul_pos hL h⟩⟩

theorem cross_dg {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) {Z : SpecialLinearGroup (Fin 2) ℝ} :
    Cross (dg l) Z ↔ 0 < Z.1 0 1 * Z.1 1 0 := by
  unfold Cross
  rw [comDet_dg, mul_comm]
  exact (mul_sign (sq_pos' (sub_inv_ne hl))).2

/-! ### Fixed points -/

/-- The negative fixed point is `-lf M`, if `0 < M 0 1 * M 1 0`. -/
def lf (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  √(((M 0 0 - M 1 1) / (2 * M 1 0)) ^ 2 + M 0 1 / M 1 0) - (M 0 0 - M 1 1) / (2 * M 1 0)

/-- The positive fixed point is `rt M`, if `0 < M 0 1 * M 1 0`. -/
def rt (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  √(((M 0 0 - M 1 1) / (2 * M 1 0)) ^ 2 + M 0 1 / M 1 0) + (M 0 0 - M 1 1) / (2 * M 1 0)

theorem ends_spec {M : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 < M 0 1 * M 1 0) :
    0 < lf M ∧ 0 < rt M ∧ M 0 1 = M 1 0 * (lf M * rt M) ∧
      M 0 0 - M 1 1 = M 1 0 * (rt M - lf M) := by
  have hr : M 1 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have hq : 0 < M 0 1 / M 1 0 := by
    have e : M 0 1 / M 1 0 = M 0 1 * M 1 0 / M 1 0 ^ 2 := by fld
    rw [e]
    exact div_pos h (sq_pos' hr)
  have hm : M 0 0 - M 1 1 = M 1 0 * (2 * ((M 0 0 - M 1 1) / (2 * M 1 0))) := by fld
  have hqr : M 0 1 = M 1 0 * (M 0 1 / M 1 0) := by fld
  unfold lf rt
  generalize (M 0 0 - M 1 1) / (2 * M 1 0) = m at hm ⊢
  generalize M 0 1 / M 1 0 = t at hq hqr ⊢
  have hs : √(m ^ 2 + t) ^ 2 = m ^ 2 + t := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (m ^ 2 + t)
  generalize √(m ^ 2 + t) = w at hs hs0 ⊢
  have h1 : m < w := by
    by_contra h1
    have h2 := pow_le_pow_left₀ hs0 (not_lt.1 h1) 2
    linarith
  have h2 : -m < w := by
    by_contra h2
    have h3 := pow_le_pow_left₀ hs0 (not_lt.1 h2) 2
    rw [neg_sq] at h3
    linarith
  have e : (w - m) * (w + m) = t := by linear_combination hs
  have e' : w + m - (w - m) = 2 * m := by ring
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [e]
    exact hqr
  · rw [e']
    exact hm

theorem sign_log {K a c : ℝ} (hK : 1 < K) (ha : 0 < a) (hc : 0 < c) (i : ℤ) :
    (K ^ i * a - c < 0 ↔
      (i : ℝ) - (Real.log c / Real.log K - Real.log a / Real.log K) < 0) ∧
    (0 < K ^ i * a - c ↔
      0 < (i : ℝ) - (Real.log c / Real.log K - Real.log a / Real.log K)) := by
  have hL := Real.log_pos hK
  have hL' := hL.ne'
  have hK0 : 0 < K ^ i := zpow_pos (by linarith) i
  have h1 : 0 < K ^ i * a := mul_pos hK0 ha
  have e : Real.log K * ((i : ℝ) - (Real.log c / Real.log K - Real.log a / Real.log K)) =
      Real.log (K ^ i * a) - Real.log c := by
    rw [Real.log_mul hK0.ne' ha.ne', Real.log_zpow]
    fld
  constructor
  · have h2 := (mul_sign (y := (i : ℝ) - (Real.log c / Real.log K - Real.log a / Real.log K)) hL).1
    rw [e, sub_neg, Real.log_lt_log_iff h1 hc] at h2
    rw [sub_neg]
    exact h2
  · have h2 := (mul_sign (y := (i : ℝ) - (Real.log c / Real.log K - Real.log a / Real.log K)) hL).2
    rw [e, sub_pos, Real.log_lt_log_iff hc h1] at h2
    rw [sub_pos]
    exact h2

/-! ### The translates -/

theorem cross_translate {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) {Z W : SpecialLinearGroup (Fin 2) ℝ}
    (hZ : 0 < Z.1 0 1 * Z.1 1 0) (hW : 0 < W.1 0 1 * W.1 1 0) (i : ℤ) :
    Cross (dg l ^ i * Z * (dg l ^ i)⁻¹) W ↔
      ((i : ℝ) - (Real.log (lf W.1) / Real.log ((l : ℝ) ^ 2) -
          Real.log (lf Z.1) / Real.log ((l : ℝ) ^ 2))) *
        ((i : ℝ) - (Real.log (rt W.1) / Real.log ((l : ℝ) ^ 2) -
          Real.log (rt Z.1) / Real.log ((l : ℝ) ^ 2))) < 0 := by
  obtain ⟨a0, b0, z1, z2⟩ := ends_spec hZ
  obtain ⟨c0, d0, w1, w2⟩ := ends_spec hW
  obtain ⟨e1, e2, e3, e4⟩ := conj_dg (l ^ i) Z
  have s1 := sign_log hl a0 c0 i
  have s2 := sign_log hl b0 d0 i
  have hk : ((l ^ i : ℝˣ) : ℝ) ^ 2 = ((l : ℝ) ^ 2) ^ i := by
    rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← _root_.zpow_mul, mul_comm]
  have hK0 : 0 < ((l : ℝ) ^ 2) ^ i := zpow_pos (by linarith) i
  rw [hk] at e2 e3
  have hr : Z.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hZ
    exact lt_irrefl _ hZ
  have hr' : W.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hW
    exact lt_irrefl _ hW
  have hprod := fun x y x' y' : ℝ => fun (h1 : (x < 0 ↔ x' < 0) ∧ (0 < x ↔ 0 < x'))
    (h2 : (y < 0 ↔ y' < 0) ∧ (0 < y ↔ 0 < y')) =>
      show x * y < 0 ↔ x' * y' < 0 by rw [mul_neg_iff, mul_neg_iff, h1.1, h1.2, h2.1, h2.2]
  rw [← hprod _ _ _ _ s1 s2, ← map_zpow dg l i]
  unfold Cross
  generalize ((l : ℝ) ^ 2) ^ i = κ at e2 e3 hK0 ⊢
  have hκ := hK0.ne'
  rw [comDet_roots (A := (dg (l ^ i) * Z * (dg (l ^ i))⁻¹).1) (a := κ * lf Z.1)
    (b := κ * rt Z.1) (c := lf W.1) (d := rt W.1)
    (by rw [e2, e3, z1]; fld) (by rw [e1, e4, z2, e3]; fld) w1 w2, neg_pos, e3]
  refine (mul_sign ?_).1
  have h3 : 0 < κ * lf Z.1 + rt W.1 := by positivity
  have h4 : 0 < κ * rt Z.1 + lf W.1 := by positivity
  exact mul_pos (sq_pos' (mul_ne_zero (mul_ne_zero hr (inv_ne_zero hκ)) hr')) (mul_pos h3 h4)

theorem between_of_pos {x σ τ : ℝ} (h : σ < τ) (h1 : 0 < (x - σ) * (τ - x)) : σ < x ∧ x < τ := by
  rcases mul_pos_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ⟨by linarith, by linarith⟩
  · exact absurd h (not_lt.2 (by linarith))

/-- If the translates of the axis of a diagonal matrix under a crossing element `W` do not cross
each other, everything that crosses the first translate has one of its fixed points in a short
interval. The side is given by the sign of the product of the entries in the first column. -/
theorem trap {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) {W : SpecialLinearGroup (Fin 2) ℝ}
    (hW : 0 < W.1 0 1 * W.1 1 0)
    (hs : ¬ Cross (dg l * (W * dg l * W⁻¹) * (dg l)⁻¹) (W * dg l * W⁻¹)) :
    ∃ σ τ : ℝ, 0 < σ ∧ σ < τ ∧ τ ≤ (l : ℝ) ^ 2 * σ ∧
      ((0 < W.1 0 0 * W.1 1 0 ∧ ∀ Z : SpecialLinearGroup (Fin 2) ℝ, 0 < Z.1 0 1 * Z.1 1 0 →
          Cross (W * dg l * W⁻¹) Z → σ < rt Z.1 ∧ rt Z.1 < τ) ∨
        (W.1 0 0 * W.1 1 0 < 0 ∧ ∀ Z : SpecialLinearGroup (Fin 2) ℝ, 0 < Z.1 0 1 * Z.1 1 0 →
          Cross (W * dg l * W⁻¹) Z → σ < lf Z.1 ∧ lf Z.1 < τ)) := by
  obtain ⟨u1, u2, u3⟩ := conj_by l W
  obtain ⟨v1, v2, v3, v4⟩ := conj_dg l (W * dg l * W⁻¹)
  have hd := det_eq W
  have hδ := sub_inv_ne hl
  unfold Cross at hs ⊢
  generalize (dg l * (W * dg l * W⁻¹) * (dg l)⁻¹).1 = V at v1 v2 v3 v4 hs
  generalize (W * dg l * W⁻¹).1 = U at u1 u2 u3 v1 v2 v3 v4 hs ⊢
  generalize (l : ℝ) - (l : ℝ)⁻¹ = δ at u1 u2 u3 hδ
  generalize W.1 0 0 = p at u1 u2 u3 hd ⊢
  generalize W.1 0 1 = q at hW u1 u2 u3 hd ⊢
  generalize W.1 1 0 = r at hW u1 u2 u3 hd ⊢
  generalize W.1 1 1 = s at u1 u2 u3 hd ⊢
  have hK0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  generalize (l : ℝ) ^ 2 = K at hl hK0 v2 v3 ⊢
  have hr : r ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hW
    exact lt_irrefl _ hW
  have hq : q ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hW
    exact lt_irrefl _ hW
  have hps : 0 < p * s := by linarith
  have hp : p ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hps
    exact lt_irrefl _ hps
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hps
    exact lt_irrefl _ hps
  have hK := hK0.ne'
  have hU : U 1 0 ≠ 0 := by
    rw [u2]
    exact mul_ne_zero (mul_ne_zero hr hs0) hδ
  -- the ends of the translate are `q / s` and `p / r`
  have r1 : U 0 1 = U 1 0 * (-(q / s) * (p / r)) := by
    rw [u1, u2]
    fld
  have r2 : U 0 0 - U 1 1 = U 1 0 * (p / r - -(q / s)) := by
    rw [u3, u2]
    fld
  have hgap : p / r - q / s = 1 / (r * s) := by
    have h1 : p / r - q / s = (p * s - q * r) / (r * s) := by fld
    rw [h1, hd]
  -- the translate by `dg l` does not cross
  have hsimple : (K * -(q / s) + p / r) * (K * (p / r) + -(q / s)) ≤ 0 := by
    rw [comDet_roots (A := V) (a := K * -(q / s)) (b := K * (p / r)) (c := -(q / s))
      (d := p / r)
      (by rw [v2, v3, r1]; fld) (by rw [v1, v4, r2, v3]; fld) r1 r2, neg_pos, not_lt, v3] at hs
    by_contra hc
    have h1 := not_le.1 hc
    have h2 : 0 < (U 1 0 * K⁻¹ * U 1 0) ^ 2 :=
      sq_pos' (mul_ne_zero (mul_ne_zero hU (inv_ne_zero hK)) hU)
    have h3 : (K * -(q / s) - -(q / s)) * (K * (p / r) - p / r) < 0 := by
      have h4 : (K * -(q / s) - -(q / s)) * (K * (p / r) - p / r) =
          -((K - 1) ^ 2 * (q * r * (p * s)) * (1 / (r * s)) ^ 2) := by fld
      rw [h4]
      have h5 : 0 < (K - 1) ^ 2 := sq_pos' (sub_pos.2 hl).ne'
      have h6 : 0 < (1 / (r * s)) ^ 2 := sq_pos' (one_div_ne_zero (mul_ne_zero hr hs0))
      exact neg_neg_of_pos (mul_pos (mul_pos h5 (mul_pos hW hps)) h6)
    exact absurd hs (not_le.2 (mul_neg_of_pos_of_neg (mul_pos h2 h1) h3))
  have hcross : ∀ Z : SpecialLinearGroup (Fin 2) ℝ, 0 < Z.1 0 1 * Z.1 1 0 → 0 < comDet U Z.1 →
      0 < lf Z.1 ∧ 0 < rt Z.1 ∧
        (-(q / s) + rt Z.1) * (p / r + lf Z.1) * ((-(q / s) - lf Z.1) * (p / r - rt Z.1)) < 0 := by
    intro Z hZ hc
    obtain ⟨a0, b0, z1, z2⟩ := ends_spec hZ
    rw [comDet_roots r1 r2 z1 z2, neg_pos, mul_assoc] at hc
    have hz : Z.1 1 0 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hZ
      exact lt_irrefl _ hZ
    exact ⟨a0, b0, (mul_sign (sq_pos' (mul_ne_zero hU hz))).1.1 hc⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hp hr) with hpr | hpr
  · -- both ends are negative
    have hrs : r * s < 0 := by
      by_contra h1
      have h2 : p * s * r ^ 2 = p * r * (r * s) := by ring
      have h3 : 0 < p * s * r ^ 2 := mul_pos hps (sq_pos' hr)
      rw [h2] at h3
      exact absurd h3 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hpr.le (not_lt.1 h1)))
    have h1 : 0 < -(q / s) := by
      have h2 : -(q / s) = q * r * -(r * s) * (1 / (r * s)) ^ 2 := by fld
      rw [h2]
      exact mul_pos (mul_pos hW (neg_pos.2 hrs))
        (sq_pos' (one_div_ne_zero (mul_ne_zero hr hs0)))
    have h2 : 1 / (r * s) < 0 := one_div_neg.2 hrs
    have h3 : -(q / s) < -(p / r) := by linarith
    generalize -(q / s) = σ at h1 h3 hsimple hcross
    have hneg : p / r = -(-(p / r)) := (neg_neg _).symm
    rw [hneg] at hsimple hcross
    generalize -(p / r) = τ at h3 hsimple hcross
    refine ⟨σ, τ, h1, h3, ?_, Or.inr ⟨hpr, fun Z hZ hc => ?_⟩⟩
    · by_contra h4
      have h5 : 0 < τ - K * σ := by linarith [not_le.1 h4]
      have h6 : 0 < K * τ - σ := by nlinarith [mul_pos (sub_pos.2 hl) (h1.trans h3)]
      nlinarith [mul_pos h5 h6]
    · obtain ⟨a0, b0, h4⟩ := hcross Z hZ hc
      refine between_of_pos h3 ?_
      have h5 : 0 < (σ + rt Z.1) * (τ + rt Z.1) := by
        have : 0 < τ := h1.trans h3
        positivity
      refine (mul_sign h5).2.1 ?_
      have h6 : (σ + rt Z.1) * (τ + rt Z.1) * ((lf Z.1 - σ) * (τ - lf Z.1)) =
          -((σ + rt Z.1) * (-τ + lf Z.1) * ((σ - lf Z.1) * (-τ - rt Z.1))) := by ring
      rw [h6]
      exact neg_pos.2 h4
  · -- both ends are positive
    have hrs : 0 < r * s := by
      by_contra h1
      have h2 : p * s * r ^ 2 = p * r * (r * s) := by ring
      have h3 : 0 < p * s * r ^ 2 := mul_pos hps (sq_pos' hr)
      rw [h2] at h3
      exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hpr.le (not_lt.1 h1)))
    have h1 : 0 < q / s := by
      have h2 : q / s = q * r * (r * s) * (1 / (r * s)) ^ 2 := by fld
      rw [h2]
      exact mul_pos (mul_pos hW hrs) (sq_pos' (one_div_ne_zero (mul_ne_zero hr hs0)))
    have h2 : 0 < 1 / (r * s) := one_div_pos.2 hrs
    have h3 : q / s < p / r := by linarith
    generalize q / s = σ at h1 h3 hsimple hcross
    generalize p / r = τ at h3 hsimple hcross
    refine ⟨σ, τ, h1, h3, ?_, Or.inl ⟨hpr, fun Z hZ hc => ?_⟩⟩
    · by_contra h4
      have h5 : 0 < τ - K * σ := by linarith [not_le.1 h4]
      have h6 : 0 < K * τ - σ := by nlinarith [mul_pos (sub_pos.2 hl) (h1.trans h3)]
      nlinarith [mul_pos h5 h6]
    · obtain ⟨a0, b0, h4⟩ := hcross Z hZ hc
      refine between_of_pos h3 ?_
      have h5 : 0 < (σ + lf Z.1) * (τ + lf Z.1) := by
        have : 0 < τ := h1.trans h3
        positivity
      refine (mul_sign h5).2.1 ?_
      have h6 : (σ + lf Z.1) * (τ + lf Z.1) * ((rt Z.1 - σ) * (τ - rt Z.1)) =
          -((-σ + rt Z.1) * (τ + lf Z.1) * ((-σ - lf Z.1) * (τ - rt Z.1))) := by ring
      rw [h6]
      exact neg_pos.2 h4

theorem abs_log_sub_le {K σ τ x y : ℝ} (hK : 1 < K) (hσ : 0 < σ) (h : τ ≤ K * σ)
    (hx : σ < x ∧ x < τ) (hy : σ < y ∧ y < τ) :
    |Real.log x / Real.log K - Real.log y / Real.log K| ≤ 1 := by
  have hL := Real.log_pos hK
  have hx0 : 0 < x := hσ.trans hx.1
  have hy0 : 0 < y := hσ.trans hy.1
  have h1 := Real.log_lt_log hσ hx.1
  have h2 := Real.log_lt_log hx0 hx.2
  have h3 := Real.log_lt_log hσ hy.1
  have h4 := Real.log_lt_log hy0 hy.2
  have h5 : Real.log τ ≤ Real.log K + Real.log σ := by
    rw [← Real.log_mul (zero_lt_one.trans hK).ne' hσ.ne']
    exact Real.log_le_log (hx0.trans hx.2) h
  rw [← sub_div, abs_le]
  constructor
  · rw [le_div_iff₀ hL]
    linarith
  · rw [div_le_iff₀ hL]
    linarith

theorem ratio_le {K a b : ℝ} (hK : 1 < K) (ha : 0 < a) (hb : 0 < b)
    (h : 2 ≤ Real.log b / Real.log K - Real.log a / Real.log K) : K ^ 2 * a ≤ b := by
  have hL := Real.log_pos hK
  have hK2 : 0 < K ^ 2 := by positivity
  by_contra h1
  have h2 := Real.log_lt_log hb (not_le.1 h1)
  rw [Real.log_mul hK2.ne' ha.ne', Real.log_pow] at h2
  rw [← sub_div, le_div_iff₀ hL] at h
  push_cast at h2
  linarith

theorem long_dg {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) {Z : SpecialLinearGroup (Fin 2) ℝ}
    (hZ : 0 < Z.1 0 1 * Z.1 1 0) (h1 : 1 ≤ comDet (dg l).1 Z.1)
    (h2 : 2 ≤ |Real.log (rt Z.1) / Real.log ((l : ℝ) ^ 2) -
      Real.log (lf Z.1) / Real.log ((l : ℝ) ^ 2)|) : tr (dg l) ^ 2 ≤ tr Z ^ 2 := by
  obtain ⟨a0, b0, z1, z2⟩ := ends_spec hZ
  have hd := det_eq Z
  have hlv : (l : ℝ) * (l : ℝ)⁻¹ = 1 := mul_inv_cancel₀ l.ne_zero
  have e1 : tr (dg l) = (l : ℝ) + (l : ℝ)⁻¹ := by
    unfold tr
    rw [dg_00, dg_11, Units.val_inv_eq_inv_val]
  have e2 : tr Z ^ 2 = 4 + Z.1 1 0 ^ 2 * (lf Z.1 + rt Z.1) ^ 2 := by
    unfold tr
    linear_combination 4 * hd + 4 * Z.1 1 0 * z1 +
      (Z.1 0 0 - Z.1 1 1 + Z.1 1 0 * (rt Z.1 - lf Z.1)) * z2
  have h3 : ((l : ℝ) ^ 2) ^ 2 * (lf Z.1 * rt Z.1) ≤ (lf Z.1 + rt Z.1) ^ 2 := by
    rcases le_abs.1 h2 with h | h
    · have h4 := mul_le_mul_of_nonneg_right (ratio_le hl a0 b0 h) b0.le
      nlinarith [mul_pos a0 b0, sq_nonneg (lf Z.1)]
    · rw [neg_sub] at h
      have h4 := mul_le_mul_of_nonneg_right (ratio_le hl b0 a0 h) a0.le
      nlinarith [mul_pos a0 b0, sq_nonneg (rt Z.1)]
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Z.1 1 0))
  have e3 : Z.1 1 0 ^ 2 * (((l : ℝ) ^ 2) ^ 2 * (lf Z.1 * rt Z.1)) =
      ((l : ℝ) ^ 2) ^ 2 * (Z.1 0 1 * Z.1 1 0) := by
    linear_combination -((l : ℝ) ^ 2) ^ 2 * Z.1 1 0 * z1
  rw [e3] at h4
  rw [comDet_dg] at h1
  rw [e1, e2]
  generalize Z.1 1 0 ^ 2 * (lf Z.1 + rt Z.1) ^ 2 = T at h4 ⊢
  generalize Z.1 0 1 * Z.1 1 0 = P at hZ h1 h4
  generalize (l : ℝ)⁻¹ = v at hlv h1 ⊢
  generalize (l : ℝ) = x at hl hlv h1 h4 ⊢
  have h5 : x ^ 2 * v ^ 2 = 1 := by
    rw [← mul_pow, hlv, one_pow]
  have h6 : v ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.2 hl.le)]
  have h7 : (x - v) ^ 2 ≤ x ^ 2 := by nlinarith
  have h8 : 1 ≤ P * x ^ 2 := h1.trans (mul_le_mul_of_nonneg_left h7 hZ.le)
  have h9 : x ^ 2 * 1 ≤ x ^ 2 * (P * x ^ 2) := mul_le_mul_of_nonneg_left h8 (sq_nonneg x)
  have h10 : (x ^ 2) ^ 2 * P = x ^ 2 * (P * x ^ 2) := by ring
  have h11 : (x + v) ^ 2 = x ^ 2 + 2 * (x * v) + v ^ 2 := by ring
  rw [h11, hlv]
  linarith

/-- The coordinates for a diagonal matrix. -/
def coordsDg {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) : Coords (dg l) where
  A Z := Real.log (lf Z.1) / Real.log ((l : ℝ) ^ 2)
  B Z := Real.log (rt Z.1) / Real.log ((l : ℝ) ^ 2)
  cross_iff hZ hW i := cross_translate hl ((cross_dg hl).1 hZ) ((cross_dg hl).1 hW) i
  near {Z W} hZ hW h3 h4 h5 h6 := by
    have hZ' := (cross_dg hl).1 hZ
    have hW' := (cross_dg hl).1 hW
    have e0 : (W⁻¹).1 = !![W.1 1 1, -W.1 0 1; -W.1 1 0, W.1 0 0] := by
      rw [← Matrix.adjugate_fin_two]
      exact Matrix.SpecialLinearGroup.coe_inv W
    have i00 : (W⁻¹).1 0 0 = W.1 1 1 := by rw [e0]; rfl
    have i01 : (W⁻¹).1 0 1 = -W.1 0 1 := by rw [e0]; rfl
    have i10 : (W⁻¹).1 1 0 = -W.1 1 0 := by rw [e0]; rfl
    have hWi : 0 < (W⁻¹).1 0 1 * (W⁻¹).1 1 0 := by
      rw [i01, i10, neg_mul_neg]
      exact hW'
    -- `W` itself crosses both translates
    have k1 : Cross (W * dg l * W⁻¹) W := by
      have h := (cross_conj W).2 hW
      rwa [MulAut.conj_apply, MulAut.conj_apply, mul_inv_cancel_right] at h
    have k2 : Cross (W⁻¹ * dg l * W) W := by
      have h := (cross_conj W⁻¹).2 hW
      rwa [MulAut.conj_apply, MulAut.conj_apply, inv_inv, inv_mul_cancel, one_mul] at h
    obtain ⟨σ, τ, t1, _, t3, t4⟩ := trap hl hW' h5
    have h6' : ¬ Cross (dg l * (W⁻¹ * dg l * (W⁻¹)⁻¹) * (dg l)⁻¹) (W⁻¹ * dg l * (W⁻¹)⁻¹) := by
      rw [inv_inv]
      exact h6
    obtain ⟨σ', τ', t1', _, t3', t4'⟩ := trap hl hWi h6'
    rw [inv_inv, i00, i10] at t4'
    have hd := det_eq W
    have hpos : 0 < W.1 0 0 * W.1 1 0 * (W.1 1 1 * W.1 1 0) := by
      have hr : W.1 1 0 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hW'
        exact lt_irrefl _ hW'
      have h1 : W.1 0 0 * W.1 1 0 * (W.1 1 1 * W.1 1 0) =
          W.1 0 0 * W.1 1 1 * W.1 1 0 ^ 2 := by ring
      rw [h1]
      exact mul_pos (by linarith) (sq_pos' hr)
    rcases t4 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases t4' with ⟨s1', s2'⟩ | ⟨s1', s2'⟩
    · exact absurd hpos (not_lt.2 (by nlinarith [mul_pos s1 s1']))
    · exact ⟨abs_log_sub_le hl t1' t3' (s2' W hW' k2) (s2' Z hZ' h4),
        abs_log_sub_le hl t1 t3 (s2 W hW' k1) (s2 Z hZ' h3)⟩
    · exact ⟨abs_log_sub_le hl t1 t3 (s2 W hW' k1) (s2 Z hZ' h3),
        abs_log_sub_le hl t1' t3' (s2' W hW' k2) (s2' Z hZ' h4)⟩
    · exact absurd hpos (not_lt.2 (by nlinarith [mul_pos_of_neg_of_neg s1 s1']))
  long hZ h1 h2 := long_dg hl ((cross_dg hl).1 hZ) h1 h2

/-! ### The frame of a hyperbolic matrix -/

theorem exists_eigen {t : ℝ} (ht : 4 < t ^ 2) : ∃ l : ℝ, 1 < l ^ 2 ∧ l * (t - l) = 1 := by
  have key : ∀ t : ℝ, 2 < t → ∃ l : ℝ, 1 < l ^ 2 ∧ l * (t - l) = 1 := by
    intro t h
    have h1 : √(t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have h2 := Real.sqrt_nonneg (t ^ 2 - 4)
    refine ⟨(t + √(t ^ 2 - 4)) / 2, ?_, ?_⟩
    · have h3 : 1 < (t + √(t ^ 2 - 4)) / 2 := by linarith
      nlinarith
    · linear_combination (-(1 : ℝ) / 4) * h1
  by_cases h : 2 < t
  · exact key t h
  · have h1 : 2 < -t := by
      by_contra h2
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (sub_nonneg.2 (not_lt.1 h2))]
    obtain ⟨l, h2, h3⟩ := key (-t) h1
    exact ⟨-l, by rwa [neg_sq], by linear_combination h3⟩

theorem of_congr {a b c d a' b' c' d' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

theorem exists_frame {X : SpecialLinearGroup (Fin 2) ℝ} (hc : X.1 1 0 ≠ 0) (ht : 4 < tr X ^ 2) :
    ∃ (h : SpecialLinearGroup (Fin 2) ℝ) (l : ℝˣ), 1 < (l : ℝ) ^ 2 ∧ MulAut.conj h X = dg l := by
  obtain ⟨l, hl, hl'⟩ := exists_eigen ht
  have hl0 : l ≠ 0 := by
    intro h
    rw [h] at hl'
    linarith
  have hd := det_eq X
  have hinv : l⁻¹ = tr X - l := inv_eq_of_mul_eq_one_right hl'
  have hX := Matrix.eta_fin_two X.1
  unfold tr at hinv hl'
  generalize X.1 0 0 = p at hX hd hl' hinv
  generalize X.1 0 1 = q at hX hd
  generalize X.1 1 0 = r at hX hd hc
  generalize X.1 1 1 = s at hX hd hl' hinv
  have hδ : r * (l - (p + s - l)) ≠ 0 := by
    refine mul_ne_zero hc fun h => ?_
    have h1 : l * l = 1 := by linear_combination hl' + l * h
    nlinarith
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = r * (l - (p + s - l)) := ⟨_, rfl⟩
  rw [← hδ'] at hδ
  have hg : !![l - s, (p + s - l - s) / δ; r, r / δ].det = 1 := by
    rw [Matrix.det_fin_two_of]
    have h1 : (l - s) * (r / δ) - (p + s - l - s) / δ * r = r * (l - (p + s - l)) / δ := by ring
    rw [h1, ← hδ', div_self hδ]
  obtain ⟨g, hg'⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℝ,
      g.1 = !![l - s, (p + s - l - s) / δ; r, r / δ] := ⟨⟨_, hg⟩, rfl⟩
  have hD : (dg (Units.mk0 l hl0)).1 = !![l, 0; 0, p + s - l] := by
    change !![((Units.mk0 l hl0 : ℝˣ) : ℝ), 0; 0, (((Units.mk0 l hl0)⁻¹ : ℝˣ) : ℝ)] = _
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, hinv]
  have key : X * g = g * dg (Units.mk0 l hl0) := by
    refine Subtype.ext ?_
    change X.1 * g.1 = g.1 * (dg (Units.mk0 l hl0)).1
    rw [hX, hg', hD, Matrix.mul_fin_two, Matrix.mul_fin_two]
    refine of_congr ?_ ?_ ?_ ?_
    · linear_combination hl' - hd
    · linear_combination (1 / δ) * (hl' - hd)
    · ring
    · ring
  refine ⟨g⁻¹, Units.mk0 l hl0, hl, ?_⟩
  rw [MulAut.conj_apply, inv_inv, mul_assoc, key, inv_mul_cancel_left]

theorem nonempty_coords {X : SpecialLinearGroup (Fin 2) ℝ} (hc : X.1 1 0 ≠ 0)
    (ht : 4 < tr X ^ 2) : Nonempty (Coords X) := by
  obtain ⟨h, l, hl, e⟩ := exists_frame hc ht
  exact ⟨(coordsDg hl).ofConj h e⟩

/-! ### Finiteness for integral matrices -/

theorem abs_le_of_sq_le {x R : ℝ} (h : x ^ 2 ≤ R) : |x| ≤ 1 + R := by
  rw [← sq_abs] at h
  nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]

theorem bounded_dg {l : ℝˣ} (hl : 1 < (l : ℝ) ^ 2) (T : ℝ) : ∃ R : ℝ,
    ∀ X : SpecialLinearGroup (Fin 2) ℝ, 0 < X.1 0 1 * X.1 1 0 → tr X ^ 2 ≤ T →
      ∃ i : ℤ, ∀ a b, |(dg l ^ i * X * (dg l ^ i)⁻¹).1 a b| ≤ R := by
  refine ⟨1 + T * (((l : ℝ) ^ 2) ^ 2 + 1), fun X hX hT => ?_⟩
  have hd := det_eq X
  have hK2 : 1 < ((l : ℝ) ^ 2) ^ 2 := by nlinarith
  have hr : X.1 1 0 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hX
    exact lt_irrefl _ hX
  have hq : 0 < X.1 0 1 / X.1 1 0 := by
    have e : X.1 0 1 / X.1 1 0 = X.1 0 1 * X.1 1 0 / X.1 1 0 ^ 2 := by fld
    rw [e]
    exact div_pos hX (sq_pos' hr)
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hq hK2
  obtain ⟨e1, e2, e3, e4⟩ := conj_dg (l ^ (-n)) X
  have hK0 : 0 < ((l : ℝ) ^ 2) ^ n := zpow_pos (by linarith) n
  have hk : ((l ^ (-n) : ℝˣ) : ℝ) ^ 2 = (((l : ℝ) ^ 2) ^ n)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, ← _root_.zpow_neg, ← zpow_natCast,
      ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have hk2 : (((l : ℝ) ^ 2) ^ 2) ^ n = (((l : ℝ) ^ 2) ^ n) ^ 2 := by
    rw [← zpow_natCast (((l : ℝ) ^ 2) ^ n), ← zpow_natCast ((l : ℝ) ^ 2) 2, ← _root_.zpow_mul,
      ← _root_.zpow_mul, mul_comm]
  rw [zpow_add_one₀ (zero_lt_one.trans hK2).ne', hk2] at hn2
  rw [hk2] at hn1
  rw [hk] at e2 e3
  rw [inv_inv] at e3
  refine ⟨-n, ?_⟩
  rw [← map_zpow dg l (-n)]
  unfold tr at hT
  generalize ((l : ℝ) ^ 2) ^ n = κ at hn1 hn2 hK0 e2 e3
  generalize ((l : ℝ) ^ 2) ^ 2 = K at hK2 hn2 ⊢
  have hκ := hK0.ne'
  have hps : 0 < X.1 0 0 * X.1 1 1 := by linarith
  have hT0 : 0 < T := by nlinarith [sq_nonneg (X.1 0 0), sq_nonneg (X.1 1 1)]
  have hTK : 0 < T * K := mul_pos hT0 (by linarith)
  have hqr : X.1 0 1 * X.1 1 0 ≤ T := by nlinarith [sq_nonneg (X.1 0 0), sq_nonneg (X.1 1 1)]
  have b1 : X.1 0 0 ^ 2 ≤ T * (K + 1) := by nlinarith [sq_nonneg (X.1 1 1)]
  have b4 : X.1 1 1 ^ 2 ≤ T * (K + 1) := by nlinarith [sq_nonneg (X.1 0 0)]
  have b2 : (X.1 0 1 * κ⁻¹) ^ 2 ≤ T * (K + 1) := by
    have e5 : (X.1 0 1 * κ⁻¹) ^ 2 = X.1 0 1 * X.1 1 0 * (X.1 0 1 / X.1 1 0 * (κ ^ 2)⁻¹) := by fld
    have e6 : X.1 0 1 / X.1 1 0 * (κ ^ 2)⁻¹ ≤ K := by
      rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos' hκ), mul_comm]
      exact hn2.le
    have e7 : 0 ≤ X.1 0 1 / X.1 1 0 * (κ ^ 2)⁻¹ :=
      mul_nonneg hq.le (inv_nonneg.2 (sq_nonneg κ))
    rw [e5]
    have e8 := mul_le_mul hqr e6 e7 hT0.le
    linarith
  have b3 : (X.1 1 0 * κ) ^ 2 ≤ T * (K + 1) := by
    have e5 : X.1 1 0 ^ 2 * (X.1 0 1 / X.1 1 0) = X.1 0 1 * X.1 1 0 := by fld
    have e6 := mul_le_mul_of_nonneg_left hn1 (sq_nonneg (X.1 1 0))
    rw [e5] at e6
    have e7 : (X.1 1 0 * κ) ^ 2 = X.1 1 0 ^ 2 * κ ^ 2 := mul_pow _ _ _
    rw [e7]
    linarith
  intro a b
  fin_cases a <;> fin_cases b
  · exact (congrArg abs e1).le.trans (abs_le_of_sq_le b1)
  · exact (congrArg abs e2).le.trans (abs_le_of_sq_le b2)
  · exact (congrArg abs e3).le.trans (abs_le_of_sq_le b3)
  · exact (congrArg abs e4).le.trans (abs_le_of_sq_le b4)

/-- The entries of `P * Y * Q` are bounded if those of `Y` are. -/
theorem exists_bound_mul (P Q : Matrix (Fin 2) (Fin 2) ℝ) (R : ℝ) : ∃ R' : ℝ,
    ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, |Y a b| ≤ R) → ∀ a b, |(P * Y * Q) a b| ≤ R' := by
  have h1 : ∀ a b : Fin 2, ∃ R' : ℝ, ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, (∀ a b, |Y a b| ≤ R) →
      |(P * Y * Q) a b| ≤ R' := by
    intro a b
    refine ⟨∑ j, (∑ i, |P a i| * R) * |Q j b|, fun Y hY => ?_⟩
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, Matrix.mul_apply]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hY i j) (abs_nonneg _)
  choose f hf using h1
  refine ⟨∑ a, ∑ b, |f a b|, fun Y hY a b => ((hf a b Y hY).trans (le_abs_self _)).trans ?_⟩
  refine (Finset.single_le_sum (f := fun b => |f a b|) (fun b _ => abs_nonneg _)
    (Finset.mem_univ b)).trans ?_
  exact Finset.single_le_sum (f := fun a => ∑ b, |f a b|)
    (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)

theorem bounded {Z : SpecialLinearGroup (Fin 2) ℝ} (hc : Z.1 1 0 ≠ 0) (ht : 4 < tr Z ^ 2) (T : ℝ) :
    ∃ R : ℝ, ∀ X : SpecialLinearGroup (Fin 2) ℝ, Cross Z X → tr X ^ 2 ≤ T →
      ∃ i : ℤ, ∀ a b, |(Z ^ i * X * (Z ^ i)⁻¹).1 a b| ≤ R := by
  obtain ⟨h, l, hl, e⟩ := exists_frame hc ht
  obtain ⟨R, hR⟩ := bounded_dg hl T
  obtain ⟨R', hR'⟩ := exists_bound_mul (h⁻¹).1 h.1 R
  refine ⟨R', fun X hX hT => ?_⟩
  have h1 : Cross (dg l) (MulAut.conj h X) := by
    rw [← e]
    exact (cross_conj h).2 hX
  obtain ⟨i, hi⟩ := hR _ ((cross_dg hl).1 h1) (by rw [tr_conj]; exact hT)
  refine ⟨i, ?_⟩
  have h2 : Z ^ i * X * (Z ^ i)⁻¹ =
      h⁻¹ * (dg l ^ i * MulAut.conj h X * (dg l ^ i)⁻¹) * h := by
    rw [← e, ← map_zpow (MulAut.conj h), ← map_inv (MulAut.conj h), ← map_mul (MulAut.conj h),
      ← map_mul (MulAut.conj h), MulAut.conj_apply]
    group
  rw [h2]
  exact hR' (dg l ^ i * MulAut.conj h X * (dg l ^ i)⁻¹).1 hi

/-- The inclusion of integral matrices into real ones. -/
def toReal : SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) ℝ :=
  SpecialLinearGroup.map (Int.castRingHom ℝ)

theorem toReal_apply (X : SpecialLinearGroup (Fin 2) ℤ) (a b : Fin 2) :
    (toReal X).1 a b = ((X.1 a b : ℤ) : ℝ) := rfl

theorem finite_bounded (R : ℝ) :
    {X : SpecialLinearGroup (Fin 2) ℤ | ∀ a b, |(toReal X).1 a b| ≤ R}.Finite := by
  have h1 : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-⌈R⌉) ⌈R⌉).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_injOn (f := fun X : SpecialLinearGroup (Fin 2) ℤ =>
    fun a b => X.1 a b) ?_ ?_ h1
  · intro X hX a _ b _
    have h2 := abs_le.1 (hX a b)
    rw [toReal_apply] at h2
    have h3 : (X.1 a b : ℝ) ≤ (⌈R⌉ : ℝ) := h2.2.trans (Int.le_ceil R)
    have h4 : -(⌈R⌉ : ℝ) ≤ (X.1 a b : ℝ) := (neg_le_neg (Int.le_ceil R)).trans h2.1
    have h5 : -⌈R⌉ ≤ X.1 a b := by exact_mod_cast h4
    have h6 : X.1 a b ≤ ⌈R⌉ := by exact_mod_cast h3
    exact ⟨h5, h6⟩
  · intro X _ Y _ hXY
    exact Subtype.ext hXY

/-- A hyperbolic integral matrix has a non-zero lower left entry. -/
theorem lower_ne_zero {X : SpecialLinearGroup (Fin 2) ℤ} (ht : 4 < tr (toReal X) ^ 2) :
    (toReal X).1 1 0 ≠ 0 := by
  intro h
  have h1 : X.1 1 0 = 0 := by
    rw [toReal_apply] at h
    exact_mod_cast h
  have h2 : X.1 0 0 * X.1 1 1 = 1 := by
    have h3 : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact X.2
    rwa [h1, mul_zero, sub_zero] at h3
  unfold tr at ht
  rw [toReal_apply, toReal_apply] at ht
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    (rw [h3, h4] at ht; norm_num at ht)

/-- For integral matrices a positive determinant is at least one. -/
theorem one_le_comDet {X Z : SpecialLinearGroup (Fin 2) ℤ} (h : Cross (toReal X) (toReal Z)) :
    1 ≤ comDet (toReal X).1 (toReal Z).1 := by
  have h0 : 0 < comDet (toReal X).1 (toReal Z).1 := h
  have e : comDet (toReal X).1 (toReal Z).1 =
      ((((X.1 0 0 - X.1 1 1) * Z.1 0 1 - (Z.1 0 0 - Z.1 1 1) * X.1 0 1) *
        ((X.1 0 0 - X.1 1 1) * Z.1 1 0 - (Z.1 0 0 - Z.1 1 1) * X.1 1 0) -
          (X.1 0 1 * Z.1 1 0 - Z.1 0 1 * X.1 1 0) ^ 2 : ℤ) : ℝ) := by
    rw [comDet_eq]
    simp only [toReal_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  rw [e] at h0 ⊢
  have h1 := Int.cast_pos.1 h0
  exact_mod_cast Int.add_one_le_iff.2 h1

theorem coords_of_cross {X Z : SpecialLinearGroup (Fin 2) ℤ} (h : Cross (toReal X) (toReal Z)) :
    Nonempty (Coords (toReal X)) :=
  nonempty_coords (lower_ne_zero h.four_lt) h.four_lt

end LochNessFiniteQuotients.Interlace

end
