/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Det.Eigen
public import QuaternionicCayleyMERigidity.Taut.Det.Image

/-!
# The determinant inequality for barycentres

This file proves `DetInequality`. Let `H` be positive semidefinite of trace one and
`K = (1 - H) + (δ - 1) T(H)`. In an orthonormal basis of eigenvectors of `K` the eigenvalues of `K`
are means, with weights `(N - 1) / h` and `(δ - 1) / h` for `h = N + δ - 2`, of means of the numbers
`h (1 - l_j) / (N - 1)` and of the numbers `h l_j`, where `l_j` are the eigenvalues of `H`; the inner
means are given by doubly stochastic matrices. The concavity of the logarithm bounds `log det K`
from below by a sum over the `l_j` (`sum_log_le_log_det`), and `eigenInequality` finishes the proof.

The inequality is due to G. Besson, G. Courtois and S. Gallot, and for the octonions to Y. Ruan.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

namespace QuaternionicCayleyMERigidity.Lib.Taut.Det

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

theorem conj_posSemidef (V : Matrix n n ℝ) {l : n → ℝ} (hl : ∀ j, 0 ≤ l j) :
    (V * diagonal l * Vᵀ).PosSemidef := by
  have h := (posSemidef_diagonal_iff.2 hl).mul_mul_conjTranspose_same V
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem one_sub_conj {V : Matrix n n ℝ} (h2 : V * Vᵀ = 1) (l : n → ℝ) :
    1 - V * diagonal l * Vᵀ = V * diagonal (fun j => 1 - l j) * Vᵀ := by
  have h : diagonal (fun j => 1 - l j) = (1 : Matrix n n ℝ) - diagonal l := by
    rw [← diagonal_one, diagonal_sub]
  rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h2]

/-- The lower bound for `log det K` by the eigenvalues of `H`. The letters `p` and `q` are the
weights, and `a = 1 / p`, `h = (δ - 1) / q`. -/
theorem sum_log_le_log_det {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T)
    {V : Matrix n n ℝ} (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1) {l : n → ℝ} (hl0 : ∀ j, 0 < l j)
    (hl1 : ∀ j, l j < 1) {δ p q a h : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (ha : 0 < a) (hh : 0 < h) (hpa : p * a = 1) (hqh : q * h = δ - 1) :
    0 < (meanHess δ T (V * diagonal l * Vᵀ)).det ∧
      ∑ j, (p * Real.log (a * (1 - l j)) + q * Real.log (h * l j)) ≤
        Real.log (meanHess δ T (V * diagonal l * Vᵀ)).det := by
  have hδ : 0 ≤ δ - 1 := by
    rw [← hqh]
    exact mul_nonneg hq hh.le
  have hKeq : meanHess δ T (V * diagonal l * Vᵀ) =
      V * diagonal (fun j => 1 - l j) * Vᵀ + (δ - 1) • T (V * diagonal l * Vᵀ) := by
    rw [meanHess, one_sub_conj hV2]
  have hK : (meanHess δ T (V * diagonal l * Vᵀ)).PosSemidef := by
    rw [hKeq]
    exact (conj_posSemidef V fun j => (sub_pos.2 (hl1 j)).le).add
      ((hT.pos _ (conj_posSemidef V fun j => (hl0 j).le)).smul hδ)
  obtain ⟨W, k, hW1, hW2, -, hKW⟩ := exists_diagonal hK
  have hA : ∀ i, 0 < ∑ j, weight LinearMap.id V W i j * (a * (1 - l j)) := fun i =>
    mean_pos (weight_nonneg bistochastic_id V W i) (weight_row bistochastic_id hV2 hW1 i)
      fun j => mul_pos ha (sub_pos.2 (hl1 j))
  have hB : ∀ i, 0 < ∑ j, weight T V W i j * (h * l j) := fun i =>
    mean_pos (weight_nonneg hT V W i) (weight_row hT hV2 hW1 i) fun j => mul_pos hh (hl0 j)
  have hk : ∀ i, k i = p * (∑ j, weight LinearMap.id V W i j * (a * (1 - l j))) +
      q * ∑ j, weight T V W i j * (h * l j) := by
    intro i
    have h1 : (Wᵀ * meanHess δ T (V * diagonal l * Vᵀ) * W) i i = k i := by
      rw [hKW, diag_eigen hW1]
    have h2 := diag_image LinearMap.id V W (fun j => 1 - l j) i
    rw [LinearMap.id_apply] at h2
    have h3 : (Wᵀ * meanHess δ T (V * diagonal l * Vᵀ) * W) i i =
        ∑ j, weight LinearMap.id V W i j * (1 - l j) +
          (δ - 1) * ∑ j, weight T V W i j * l j := by
      rw [hKeq, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, h2, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, diag_image]
    rw [← h1, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (-(weight LinearMap.id V W i j * (1 - l j))) * hpa
    · refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (-(weight T V W i j * l j)) * hqh
  have hkpos : ∀ i, 0 < k i := by
    intro i
    rw [hk i]
    exact add_pos_of_pos_of_nonneg (mul_pos hp (hA i)) (mul_nonneg hq (hB i).le)
  have hdet : (meanHess δ T (V * diagonal l * Vᵀ)).det = ∏ i, k i := by
    conv_lhs => rw [hKW]
    exact det_of_diagonal hW1 hW2 k
  rw [hdet]
  refine ⟨Finset.prod_pos fun i _ => hkpos i, ?_⟩
  rw [Real.log_prod fun i _ => (hkpos i).ne', Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have s1 := sum_log_le_sum_log (weight_nonneg bistochastic_id V W)
    (weight_row bistochastic_id hV2 hW1) (weight_col bistochastic_id hV1 hW2)
    (x := fun j => a * (1 - l j)) fun j => mul_pos ha (sub_pos.2 (hl1 j))
  have s2 := sum_log_le_sum_log (weight_nonneg hT V W) (weight_row hT hV2 hW1)
    (weight_col hT hV1 hW2) (x := fun j => h * l j) fun j => mul_pos hh (hl0 j)
  refine (add_le_add (mul_le_mul_of_nonneg_left s1 hp.le)
    (mul_le_mul_of_nonneg_left s2 hq)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hk i]
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (hA i)) (Set.mem_Ioi.2 (hB i))
    hp.le hq hpq
  simpa only [smul_eq_mul] using c

/-- At `H = 1 / N` the mean Hessian is `(N + δ - 2) / N`. -/
theorem meanHess_center {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T) (δ N : ℝ)
    (hN : N ≠ 0) :
    meanHess δ T ((1 / N) • (1 : Matrix n n ℝ)) = ((N + δ - 2) / N) • (1 : Matrix n n ℝ) := by
  have e : (N + δ - 2) / N = 1 - 1 / N + (δ - 1) * (1 / N) := by field
  rw [meanHess, map_smul, hT.one, e, add_smul, sub_smul (1 : ℝ) (1 / N), one_smul, mul_smul]

/-- The logarithm of the determinant inequality for a positive definite `H`, in terms of the
eigenvalues `l_j` of `H`, with the case of equality. -/
theorem log_bound {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Bistochastic T)
    {V : Matrix n n ℝ} (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1) {l : n → ℝ} (hl0 : ∀ j, 0 < l j)
    (hsum : ∑ j, l j = 1) {δ N : ℝ} (hN : (Fintype.card n : ℝ) = N) (hδ : 1 ≤ δ)
    (hδN : δ + 2 ≤ N) :
    0 < (meanHess δ T (V * diagonal l * Vᵀ)).det ∧
      (∑ j, Real.log (l j)) / 2 - Real.log (meanHess δ T (V * diagonal l * Vᵀ)).det ≤
        N * (Real.log N / 2 - Real.log (N + δ - 2)) ∧
      ((∑ j, Real.log (l j)) / 2 - Real.log (meanHess δ T (V * diagonal l * Vᵀ)).det =
        N * (Real.log N / 2 - Real.log (N + δ - 2)) → ∀ j, l j = 1 / N) := by
  have hN3 : 3 ≤ N := by linarith
  have h3 : 3 ≤ Fintype.card n := by
    rw [← hN] at hN3
    exact_mod_cast hN3
  have hN0 : 0 < N := by linarith
  have hM : 0 < N - 1 := by linarith
  have hM' : N - 1 ≠ 0 := hM.ne'
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = N + δ - 2 := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  have hl1 : ∀ j, l j < 1 := by
    intro j
    obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card n by omega) j
    rw [← hsum]
    exact Finset.single_lt_sum hij (Finset.mem_univ j) (Finset.mem_univ i) (hl0 i)
      fun k _ _ => (hl0 k).le
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (N - 1) / h := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (δ - 1) / h := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact div_pos hM hh0
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact div_nonneg (by linarith) hh0.le
  have hpq : p + q = 1 := by
    rw [hp, hq, ← add_div, div_eq_one_iff_eq hh0.ne', hh]
    ring
  have hph : p * h = N - 1 := by rw [hp, div_mul_cancel₀ _ hh0.ne']
  have hqh : q * h = δ - 1 := by rw [hq, div_mul_cancel₀ _ hh0.ne']
  have hpa : p * (h / (N - 1)) = 1 := by
    rw [← mul_div_assoc, hph, div_self hM.ne']
  obtain ⟨hdet, hlog⟩ := sum_log_le_log_det hT hV1 hV2 hl0 hl1 hp0 hq0 hpq
    (div_pos hh0 hM) hh0 hpa hqh
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (N - δ) / (2 * (N - 1)) := ⟨_, rfl⟩
  have hpα : p * α = 1 / 2 - q := by
    have h1 : p * α * h = (1 / 2 - q) * h := by
      have h2 : (N - 1) * α = (N - δ) / 2 := by
        rw [hα]
        field
      linear_combination α * hph + h2 + hqh - hh / 2
    exact mul_right_cancel₀ hh0.ne' h1
  have hα1 : 1 / (N - 1) ≤ α := by
    rw [hα, div_le_div_iff₀ hM (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ N - δ - 2 by linarith) hM.le]
  have E := eigenInequality n α l h3 (by rw [hN]; exact hα1) hl0 hsum
  rw [hN] at E
  obtain ⟨E1, E2⟩ := E
  -- the lower bound for `log det K`, rewritten
  have R1 : ∑ j, (p * Real.log (h / (N - 1) * (1 - l j)) + q * Real.log (h * l j)) =
      (∑ j, Real.log (l j)) / 2 - p * ∑ j, (α * Real.log (l j) - Real.log (1 - l j)) +
        N * (Real.log h - p * Real.log (N - 1)) := by
    have c : N * (Real.log h - p * Real.log (N - 1)) =
        ∑ _j : n, (Real.log h - p * Real.log (N - 1)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [c, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_mul (div_pos hh0 hM).ne' (sub_pos.2 (hl1 j)).ne',
      Real.log_div hh0.ne' hM.ne', Real.log_mul hh0.ne' (hl0 j).ne']
    linear_combination Real.log h * hpq + Real.log (l j) * hpα
  have R2 : p * (N * (α * Real.log (1 / N) - Real.log (1 - 1 / N))) -
      N * (Real.log h - p * Real.log (N - 1)) = N * (Real.log N / 2 - Real.log h) := by
    have L2 : Real.log (1 / N) = -Real.log N := by rw [one_div, Real.log_inv]
    have L3 : Real.log (1 - 1 / N) = Real.log (N - 1) - Real.log N := by
      rw [← Real.log_div hM.ne' hN0.ne', sub_div, div_self hN0.ne']
    rw [L2, L3]
    linear_combination N * Real.log N * hpq - N * Real.log N * hpα
  rw [R1] at hlog
  rw [← hh]
  have E3 := mul_le_mul_of_nonneg_left E1 hp0.le
  refine ⟨hdet, by linarith, fun heq => E2 (le_antisymm E1 ?_)⟩
  refine le_of_mul_le_mul_left ?_ hp0
  linarith

/-- **The determinant inequality**, with its case of equality. -/
theorem detInequality : DetInequality.{u} := by
  intro n _ _ T δ H hT hδ hδN hH htr
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card n : ℝ) = N := ⟨_, rfl⟩
  rw [hN] at hδN ⊢
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < N + δ - 2 := by linarith
  have hR : 0 < (Real.sqrt N / (N + δ - 2)) ^ Fintype.card n :=
    pow_pos (div_pos (Real.sqrt_pos.2 hN0) hh0) _
  have hcenter : ((1 / N) • (1 : Matrix n n ℝ)).det = (1 / N) ^ Fintype.card n := by
    rw [det_smul, det_one, mul_one]
  rcases hH.det_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, zero_div]
    refine ⟨hR.le, fun h => absurd h hR.ne, fun h => ?_⟩
    rw [h, hcenter] at h0
    exact absurd h0 (pow_pos (one_div_pos.2 hN0) _).ne
  · obtain ⟨V, l, hV1, hV2, hl, hHV⟩ := exists_diagonal hH
    have hdH : H.det = ∏ j, l j := by
      conv_lhs => rw [hHV]
      exact det_of_diagonal hV1 hV2 l
    have hsum : ∑ j, l j = 1 := by
      rw [← trace_of_diagonal hV1 l, ← hHV, htr]
    have hl0 : ∀ j, 0 < l j := by
      rw [hdH] at hpos
      exact fun j => lt_of_le_of_ne (hl j)
        (Ne.symm (Finset.prod_ne_zero_iff.1 hpos.ne' j (Finset.mem_univ j)))
    obtain ⟨hK, hle, heq⟩ := log_bound hT hV1 hV2 hl0 hsum hN hδ hδN
    rw [← hHV] at hK hle heq
    have hlogH : Real.log H.det = ∑ j, Real.log (l j) := by
      rw [hdH, Real.log_prod fun j _ => (hl0 j).ne']
    have hL : 0 < Real.sqrt H.det / (meanHess δ T H).det := div_pos (Real.sqrt_pos.2 hpos) hK
    have L1 : Real.log (Real.sqrt H.det / (meanHess δ T H).det) =
        (∑ j, Real.log (l j)) / 2 - Real.log (meanHess δ T H).det := by
      rw [Real.log_div (Real.sqrt_pos.2 hpos).ne' hK.ne', Real.log_sqrt hpos.le, hlogH]
    have L2 : Real.log ((Real.sqrt N / (N + δ - 2)) ^ Fintype.card n) =
        N * (Real.log N / 2 - Real.log (N + δ - 2)) := by
      rw [Real.log_pow, hN, Real.log_div (Real.sqrt_pos.2 hN0).ne' hh0.ne',
        Real.log_sqrt hN0.le]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [← Real.log_le_log_iff hL hR, L1, L2]
      exact hle
    · have hl' := heq (by rw [← L1, ← L2, h])
      have e : diagonal l = (1 / N) • (1 : Matrix n n ℝ) := by
        rw [smul_one_eq_diagonal]
        congr 1
        funext j
        exact hl' j
      rw [hHV, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV2]
    · refine Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR) ?_
      rw [L1, L2, ← hlogH, h, meanHess_center hT δ N hN0.ne', hcenter, det_smul, det_one, mul_one,
        Real.log_pow, Real.log_pow, hN, one_div, Real.log_inv,
        Real.log_div hh0.ne' hN0.ne']
      ring

end QuaternionicCayleyMERigidity.Lib.Taut.Det
