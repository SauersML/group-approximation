import GroupApproximation.Taut.Cayley.Map
import GroupApproximation.Taut.Cayley.Mean
import GroupApproximation.Taut.Cayley.SharpStatement
import GroupApproximation.Taut.Det.Main

set_option autoImplicit false

/-!
# The determinant inequality with the exponent `δ / (N + δ - 2)`

The proof is the one of `detInequality`, with another weight. By `sum_log_le_log_det` the logarithm
of `det K` is at least a sum over the eigenvalues `l_j` of `H`. With the exponent `δ / h` for
`det H` what remains is `(1 / h)` times the sum of `log l_j - (N - 1) log (1 - l_j)`, that is, the
case `α = 1 / (N - 1)` of `eigenInequality`, the smallest `α` for which it holds.

For the Cayley plane the map `T` is `cayleyMap`, with `N = 16` and `δ = 8`.
-/

noncomputable section

open Matrix MeasureTheory

namespace GroupApproximation.Taut.Cayley

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The logarithm of the inequality for a positive definite `H`, in terms of the eigenvalues `l_j`
of `H`, with the case of equality. -/
theorem sharp_log_bound {T : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (hT : Det.Bistochastic T)
    {V : Matrix n n ℝ} (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1) {l : n → ℝ} (hl0 : ∀ j, 0 < l j)
    (hsum : ∑ j, l j = 1) {δ N : ℝ} (hN : (Fintype.card n : ℝ) = N) (hδ : 1 ≤ δ) (hN3 : 3 ≤ N) :
    0 < (Det.meanHess δ T (V * diagonal l * Vᵀ)).det ∧
      δ / (N + δ - 2) * ∑ j, Real.log (l j) -
          Real.log (Det.meanHess δ T (V * diagonal l * Vᵀ)).det ≤
        N * ((N - 2) / (N + δ - 2) * Real.log N - Real.log (N + δ - 2)) ∧
      (δ / (N + δ - 2) * ∑ j, Real.log (l j) -
          Real.log (Det.meanHess δ T (V * diagonal l * Vᵀ)).det =
        N * ((N - 2) / (N + δ - 2) * Real.log N - Real.log (N + δ - 2)) → ∀ j, l j = 1 / N) := by
  have h3 : 3 ≤ Fintype.card n := by
    rw [← hN] at hN3
    exact_mod_cast hN3
  have hN0 : 0 < N := by linarith
  have hM : 0 < N - 1 := by linarith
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
  obtain ⟨hdet, hlog⟩ := Det.sum_log_le_log_det hT hV1 hV2 hl0 hl1 hp0 hq0 hpq
    (div_pos hh0 hM) hh0 hpa hqh
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (N - 1) := ⟨_, rfl⟩
  have hpα : p * α = δ / h - q := by
    rw [hp, hq, hα, mul_one_div, div_right_comm, div_self hM.ne']
    ring
  have hpα' : p - p * α = (N - 2) / h := by
    rw [hpα, hp, hq]
    ring
  have E := Det.eigenInequality n α l h3 (by rw [hN]; exact hα.ge) hl0 hsum
  rw [hN] at E
  obtain ⟨E1, E2⟩ := E
  -- the lower bound for `log det K`, rewritten
  have R1 : ∑ j, (p * Real.log (h / (N - 1) * (1 - l j)) + q * Real.log (h * l j)) =
      δ / h * ∑ j, Real.log (l j) - p * ∑ j, (α * Real.log (l j) - Real.log (1 - l j)) +
        N * (Real.log h - p * Real.log (N - 1)) := by
    have c : N * (Real.log h - p * Real.log (N - 1)) =
        ∑ _j : n, (Real.log h - p * Real.log (N - 1)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    rw [c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_mul (div_pos hh0 hM).ne' (sub_pos.2 (hl1 j)).ne',
      Real.log_div hh0.ne' hM.ne', Real.log_mul hh0.ne' (hl0 j).ne']
    linear_combination Real.log h * hpq + Real.log (l j) * hpα
  have R2 : p * (N * (α * Real.log (1 / N) - Real.log (1 - 1 / N))) -
      N * (Real.log h - p * Real.log (N - 1)) =
        N * ((N - 2) / h * Real.log N - Real.log h) := by
    have L2 : Real.log (1 / N) = -Real.log N := by rw [one_div, Real.log_inv]
    have L3 : Real.log (1 - 1 / N) = Real.log (N - 1) - Real.log N := by
      rw [← Real.log_div hM.ne' hN0.ne', sub_div, div_self hN0.ne']
    rw [L2, L3]
    linear_combination N * Real.log N * hpα'
  rw [R1] at hlog
  rw [← hh]
  have E3 := mul_le_mul_of_nonneg_left E1 hp0.le
  refine ⟨hdet, by linarith, fun heq => E2 (le_antisymm E1 ?_)⟩
  refine le_of_mul_le_mul_left ?_ hp0
  linarith

/-- **The determinant inequality with the exponent `δ / (N + δ - 2)`**, with its case of
equality. -/
theorem sharpDetInequality : SharpDetInequality.{u} := by
  intro n _ _ T δ H hT hδ hcard hH htr
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card n : ℝ) = N := ⟨_, rfl⟩
  have hN3 : 3 ≤ N := by
    rw [← hN]
    exact_mod_cast hcard
  rw [hN]
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < N + δ - 2 := by linarith
  have he : 0 < δ / (N + δ - 2) := div_pos (by linarith) hh0
  have hA : 0 < N ^ ((N - 2) / (N + δ - 2)) := Real.rpow_pos_of_pos hN0 _
  have hR : 0 < (N ^ ((N - 2) / (N + δ - 2)) / (N + δ - 2)) ^ Fintype.card n :=
    pow_pos (div_pos hA hh0) _
  have hcenter : ((1 / N) • (1 : Matrix n n ℝ)).det = (1 / N) ^ Fintype.card n := by
    rw [det_smul, det_one, mul_one]
  rcases hH.det_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow he.ne', zero_div]
    refine ⟨hR.le, fun h => absurd h hR.ne, fun h => ?_⟩
    rw [h, hcenter] at h0
    exact absurd h0 (pow_pos (one_div_pos.2 hN0) _).ne
  · obtain ⟨V, l, hV1, hV2, hl, hHV⟩ := Det.exists_diagonal hH
    have hdH : H.det = ∏ j, l j := by
      conv_lhs => rw [hHV]
      exact Det.det_of_diagonal hV1 hV2 l
    have hsum : ∑ j, l j = 1 := by
      rw [← Det.trace_of_diagonal hV1 l, ← hHV, htr]
    have hl0 : ∀ j, 0 < l j := by
      rw [hdH] at hpos
      exact fun j => lt_of_le_of_ne (hl j)
        (Ne.symm (Finset.prod_ne_zero_iff.1 hpos.ne' j (Finset.mem_univ j)))
    obtain ⟨hK, hle, heq⟩ := sharp_log_bound hT hV1 hV2 hl0 hsum hN hδ hN3
    rw [← hHV] at hK hle heq
    have hlogH : Real.log H.det = ∑ j, Real.log (l j) := by
      rw [hdH, Real.log_prod fun j _ => (hl0 j).ne']
    have hL : 0 < H.det ^ (δ / (N + δ - 2)) / (Det.meanHess δ T H).det :=
      div_pos (Real.rpow_pos_of_pos hpos _) hK
    have L1 : Real.log (H.det ^ (δ / (N + δ - 2)) / (Det.meanHess δ T H).det) =
        δ / (N + δ - 2) * ∑ j, Real.log (l j) - Real.log (Det.meanHess δ T H).det := by
      rw [Real.log_div (Real.rpow_pos_of_pos hpos _).ne' hK.ne', Real.log_rpow hpos, hlogH]
    have L2 : Real.log ((N ^ ((N - 2) / (N + δ - 2)) / (N + δ - 2)) ^ Fintype.card n) =
        N * ((N - 2) / (N + δ - 2) * Real.log N - Real.log (N + δ - 2)) := by
      rw [Real.log_pow, hN, Real.log_div hA.ne' hh0.ne', Real.log_rpow hN0]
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
    · have hs : (N - 2) / (N + δ - 2) = 1 - δ / (N + δ - 2) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hh0.ne']
        ring
      refine Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR) ?_
      rw [L1, L2, hs, ← hlogH, h, Det.meanHess_center hT δ N hN0.ne', hcenter, det_smul, det_one,
        mul_one, Real.log_pow, Real.log_pow, hN, one_div, Real.log_inv,
        Real.log_div hh0.ne' hN0.ne']
      ring

/-- **The inequality for the Cayley plane with the exponent `8 / 22`.** -/
theorem sharpCayleyInequality : SharpCayleyInequality := by
  intro S hS H hH ht
  have h := sharpDetInequality (Fin 16) (cayleyMap S) 8 H
    (hS.bistochastic (Fintype.card_fin 9) (Fintype.card_fin 16)) (by norm_num)
    (by rw [Fintype.card_fin]; norm_num) hH ht
  have h7 : Det.meanHess 8 (cayleyMap S) H = (1 - H) + (7 : ℝ) • cayleyMap S H := by
    rw [Det.meanHess]
    norm_num
  have h22 : (16 : ℝ) + 8 - 2 = 22 := by norm_num
  have h14 : (16 : ℝ) - 2 = 14 := by norm_num
  rw [h7, Fintype.card_fin, Nat.cast_ofNat, h22, h14] at h
  exact h

/-- The inequality with the exponent `8 / 22` for the means over a probability measure on the unit
vectors. -/
theorem sharpCayleyMeanInequality : SharpCayleyMeanInequality := by
  intro S hS μ hμ hu H K hH hK
  haveI := hμ
  rw [mean_hessian S hu hH hK]
  exact sharpCayleyInequality S hS H (posSemidef_mean hu hH) (trace_mean hu hH)

end GroupApproximation.Taut.Cayley
