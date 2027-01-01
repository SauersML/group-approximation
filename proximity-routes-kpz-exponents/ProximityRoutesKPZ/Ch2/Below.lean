/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.BelowTools
public import ProximityRoutesKPZ.Ch2.UniformLow
public import ProximityRoutesKPZ.Ch2.Nondeg
public import ProximityRoutesKPZ.Ch2.Tube
public import ProximityRoutesKPZ.Ch2.Cor52

/-!
# Chapter 2, Lemma 3.2: the cost is often well below its distance

At large records `L`, `P(T_L ≤ L - c R(L)) ≥ p`. Suppose not. A route over `n` columns of length
`L` then has, in every column, a cost not much below its distance, and in every block of columns
either a large sideways step or a column in which it gains `R(L) / 8`. All this happens at once with
probability at least one half, so that `T_(nL) - nL` is much larger than `R(nL)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real TopologicalSpace
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

set_option maxHeartbeats 64000000 in
/-- **Lemma 3.2**: at large records the cost is often at most `L - c R(L)`. -/
theorem exists_below (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ) (hω : IsPoissonProcess P ω)
    (hqo : Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0))
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s) :
    ∃ c p L0 : ℝ, 0 < c ∧ 0 < p ∧ 1 ≤ L0 ∧ ∀ L : ℕ,
      IsRecord (fun n : ℕ => qdev E μ P ω n) α L → L0 ≤ (L : ℝ) →
        ENNReal.ofReal p ≤ P {a | cst E μ (ω a) 0 ((L : ℝ) : ℂ)
          ≤ L - c * Rq (fun n : ℕ => qdev E μ P ω n) α L} := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  obtain ⟨Cr, hCr, hrat⟩ := hr
  set q : ℕ → ℝ := fun n => qdev E μ P ω n with hq
  -- nondegeneracy
  obtain ⟨p1, ηn, Ln, hp1, hηn, hLn, hnd⟩ := exists_nondegenerate.{u} E hE α hα hα3 μ hμ
  set p0 : ℝ := min p1 1 with hp0d
  have hp0 : 0 < p0 := lt_min hp1 one_pos
  have hp01 : p0 ≤ 1 := min_le_right _ _
  set γ : ℝ := p0 / 8 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  -- the modulus
  obtain ⟨δ0, ηm, Lm, hδ0, -, hηm, hLm, hmv⟩ :=
    exists_move.{u} E hE α hα hα3 μ hμ 3 (1 / 100) γ (by norm_num) (by norm_num) hγ0
  set δ : ℝ := min (δ0 / 2) (1 / 1000) with hδ
  have hδp : 0 < δ := lt_min (half_pos hδ0) (by norm_num)
  have hδ1 : δ ≤ 1 / 1000 := min_le_right _ _
  have hδ2 : 2 * δ ≤ δ0 := by
    have : δ ≤ δ0 / 2 := min_le_left _ _
    linarith
  -- the tube
  obtain ⟨ct, Ct, Bt, hct, hCt, hBt, htube⟩ := exists_tube.{u} E hE α hα hα3 μ hμ
  set H : ℝ := max 0 (√(log (8 * Ct + 1) / ct)) with hH
  have hH0 : 0 ≤ H := le_max_left _ _
  have hHtail : Ct * exp (-ct * H ^ 2) ≤ 1 / 8 := by
    have h1 : 0 < 8 * Ct + 1 := by positivity
    have h2 : 0 ≤ log (8 * Ct + 1) := log_nonneg (by linarith)
    have h3 : log (8 * Ct + 1) / ct ≤ H ^ 2 := by
      have h4 : √(log (8 * Ct + 1) / ct) ≤ H := le_max_right _ _
      have h5 := pow_le_pow_left₀ (sqrt_nonneg _) h4 2
      rwa [sq_sqrt (div_nonneg h2 hct.le)] at h5
    rw [div_le_iff₀ hct] at h3
    have h6 : exp (-ct * H ^ 2) ≤ (8 * Ct + 1)⁻¹ := by
      rw [← exp_log h1, ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left h6 hCt.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ h1]
    linarith
  set Bi : ℕ := ⌈Bt⌉₊ with hBi
  have hBiB : Bt ≤ Bi := Nat.le_ceil _
  have hBi1 : 1 ≤ Bi := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [h, Nat.cast_zero] at hBiB
    linarith
  have hBiR : (1 : ℝ) ≤ Bi := by exact_mod_cast hBi1
  set cw : ℝ := √(Cr * Bi) with hcw
  have hcw0 : 0 ≤ cw := sqrt_nonneg _
  set Nc : ℕ := ⌈H * cw⌉₊ with hNc
  have hNc1 : H * cw ≤ Nc := Nat.le_ceil _
  -- the number of windows per column
  set Cw : ℝ := 2 * (Nc + 1) / δ + 4 with hCw
  have hCw0 : 0 < Cw := by positivity
  set τ : ℝ := 1 - p0 / 8 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  set κ : ℝ := -log τ with hκ
  have hκ0 : 0 < κ := neg_pos.2 (log_neg hτ0 hτ1)
  set b : ℕ := ⌈8 * μ + 30⌉₊ with hb
  have hbR : 8 * μ + 30 ≤ b := Nat.le_ceil _
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [h, Nat.cast_zero] at hbR
    linarith
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  -- the number of blocks
  have ev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      (2 * Cw + 1) * (2 * b) * x ^ 3 * exp (-κ * x ^ (1 / 20 : ℝ)) ≤ 1 / 8 ∧
      4096 * Cr * b ^ 3 / δ ^ 2 < x ^ (3 / 20 : ℝ) ∧
      4096 * b ^ 2 / δ ^ 2 ≤ x ^ (9 / 10 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_poly_exp 3 ((2 * Cw + 1) * (2 * b)) hκ0 (show (0 : ℝ) < 1 / 20 by norm_num)
        (show (0 : ℝ) < 1 / 8 by norm_num),
      (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 20 by norm_num)).eventually_gt_atTop
        (4096 * Cr * b ^ 3 / δ ^ 2),
      (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop
        (4096 * b ^ 2 / δ ^ 2)] with x a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨K, hK1, hKexp, hKbig, hKth⟩ :
      ∃ K : ℕ, (1 : ℝ) ≤ K ∧ (2 * Cw + 1) * (2 * b) * (K : ℝ) ^ 3
          * exp (-κ * (K : ℝ) ^ (1 / 20 : ℝ)) ≤ 1 / 8 ∧
        4096 * Cr * b ^ 3 / δ ^ 2 < (K : ℝ) ^ (3 / 20 : ℝ) ∧
        4096 * b ^ 2 / δ ^ 2 ≤ (K : ℝ) ^ (9 / 10 : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually ev).exists
  have hK0 : (0 : ℝ) < K := one_pos.trans_le hK1
  have hKn : 1 ≤ K := by exact_mod_cast hK1
  set mm : ℕ := ⌈(K : ℝ) ^ (1 / 20 : ℝ)⌉₊ with hmm
  have hx1 : 1 ≤ (K : ℝ) ^ (1 / 20 : ℝ) := one_le_rpow hK1 (by norm_num)
  have hmlo : (K : ℝ) ^ (1 / 20 : ℝ) ≤ mm := Nat.le_ceil _
  have hmhi : (mm : ℝ) ≤ 2 * (K : ℝ) ^ (1 / 20 : ℝ) := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le
    rw [hmm]
    linarith
  have hm1 : 1 ≤ mm := by exact_mod_cast hx1.trans hmlo
  set nb : ℕ := b * mm with hnb
  set n : ℕ := K * nb with hn
  have hnb1 : 1 ≤ nb := Nat.mul_pos hb1 hm1
  have hn1 : 1 ≤ n := Nat.mul_pos hKn hnb1
  have hnbR : (nb : ℝ) = b * mm := by rw [hnb, Nat.cast_mul]
  have hnR : (n : ℝ) = K * nb := by rw [hn, Nat.cast_mul]
  have hnb0 : (0 : ℝ) < nb := by exact_mod_cast hnb1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnb1R : (1 : ℝ) ≤ nb := by exact_mod_cast hnb1
  have hnbhi : (nb : ℝ) ≤ 2 * b * (K : ℝ) ^ (1 / 20 : ℝ) := by
    rw [hnbR]
    have := mul_le_mul_of_nonneg_left hmhi hb0.le
    linarith
  have hnb100 : (30 : ℝ) ≤ nb := by
    rw [hnbR]
    have h1 : (1 : ℝ) ≤ mm := by exact_mod_cast hm1
    have := le_mul_of_one_le_right hb0.le h1
    linarith
  have hnnb : (nb : ℝ) ≤ n := by
    rw [hnR]
    exact le_mul_of_one_le_left hnb0.le hK1
  have hn30 : (30 : ℝ) ≤ n := hnb100.trans hnnb
  set θ : ℝ := δ / (4 * nb) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    linarith
  set ε1 : ℝ := θ ^ 2 / (16 * nb) with hε1
  have hε10 : 0 < ε1 := by positivity
  have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ0.le hθ1
  have hε14 : ε1 ≤ 1 / 4 := by
    rw [hε1, div_le_iff₀ (by positivity)]
    linarith
  have hθK : 64 ≤ K * θ ^ 2 := by
    have h1 : (nb : ℝ) ^ 2 ≤ 4 * b ^ 2 * (K : ℝ) ^ (1 / 10 : ℝ) := by
      have h2 := pow_le_pow_left₀ hnb0.le hnbhi 2
      have e : ((K : ℝ) ^ (1 / 20 : ℝ)) ^ 2 = (K : ℝ) ^ (1 / 10 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul hK0.le]
        norm_num
      rw [mul_pow, e, mul_pow] at h2
      linarith
    have e2 : (K : ℝ) = (K : ℝ) ^ (9 / 10 : ℝ) * (K : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← rpow_add hK0]
      norm_num
    have e3 : K * θ ^ 2 = K * δ ^ 2 / (16 * nb ^ 2) := by
      rw [hθ]
      field_simp
      ring
    rw [e3, le_div_iff₀ (by positivity)]
    have h3 := hKth
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (rpow_nonneg hK0.le (1 / 10))
    have e4 : (K : ℝ) ^ (9 / 10 : ℝ) * δ ^ 2 * (K : ℝ) ^ (1 / 10 : ℝ) = K * δ ^ 2 := by
      rw [mul_right_comm, ← e2]
    rw [e4] at h4
    linarith
  set N : ℕ := Nc * n + 1 with hN
  have hNR : (N : ℝ) = Nc * n + 1 := by rw [hN]; push_cast; ring
  set Nw : ℕ := ⌈2 * (N : ℝ) / δ⌉₊ + 2 with hNw
  obtain ⟨pu, ηu, Lu, hpu, hηu, hLu, huni⟩ :=
    exists_uniform_low.{u} E hE α hα hα3 μ hμ n N (1 / 8) ε1 (by norm_num) hε10 (by linarith)
  -- how small `R(L) / L` has to be
  set den : ℝ := 1000000 * Cr * Bi + H ^ 2 * Cr * Bi + (4 * N + 4) ^ 2 + 1000 with hden
  have hden0 : 0 < den := by
    have h1 : 0 ≤ 1000000 * Cr * Bi := by positivity
    have h2 : 0 ≤ H ^ 2 * Cr * Bi := by positivity
    have h3 : (0 : ℝ) ≤ (4 * N + 4) ^ 2 := sq_nonneg _
    rw [hden]
    linarith
  set η : ℝ := min (min ηn ηm) (min ηu (1 / den)) with hη
  have hη0 : 0 < η := lt_min (lt_min hηn hηm) (lt_min hηu (one_div_pos.2 hden0))
  -- occupancy fails rarely
  set Cn : ℝ := 12 * μ * n + 12 * μ + 40 with hCn
  have hCn0 : 0 < Cn := by positivity
  set εo : ℝ := min (1 / 8) γ with hεo
  have hεo0 : 0 < εo := lt_min (by norm_num) hγ0
  have htail : ∀ᶠ L : ℝ in atTop, (Cn ^ 2 * 41 ^ 2) * (L ^ 2 * exp (-(1 / 256) * L ^ (2 * α)))
      ≤ εo := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) (1 / 256)
      (by norm_num)).comp (tendsto_rpow_atTop (show 0 < 2 * α by linarith))
    have hC : 0 < Cn ^ 2 * 41 ^ 2 := by positivity
    have h2 := h1.eventually_le_const (u := εo / (Cn ^ 2 * 41 ^ 2)) (by positivity)
    filter_upwards [h2, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    simp only [Function.comp_apply] at hL
    have e : (L ^ (2 * α)) ^ (1 / α) = L ^ 2 := by
      rw [← rpow_mul hL0, show 2 * α * (1 / α) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp, rpow_natCast]
    rw [e] at hL
    rw [le_div_iff₀ hC] at hL
    linarith
  have hbig : ∀ᶠ L : ℝ in atTop, (160 : ℝ) ≤ L ^ α :=
    (tendsto_rpow_atTop hα).eventually_ge_atTop 160
  have hsmall : ∀ᶠ L : ℝ in atTop, Rq q α L / L ≤ η :=
    (tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo).eventually_le_const hη0
  obtain ⟨L3, hL3⟩ := eventually_atTop.1 (htail.and (hbig.and hsmall))
  refine ⟨ε1 / 2, min pu (p0 / 4), max (max (max Ln Lm) (max Lu L3)) 1000000, half_pos hε10,
    lt_min hpu (by linarith), le_trans (by norm_num) (le_max_right _ _), fun L hrec hL => ?_⟩
  have hLLn : Ln ≤ (L : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hL))
  have hLLm : Lm ≤ (L : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hL))
  have hLLu : Lu ≤ (L : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have hLL3 : L3 ≤ (L : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hL))
  have hL6 : 1000000 ≤ (L : ℝ) := (le_max_right _ _).trans hL
  have hLn1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  set l : ℝ := (L : ℝ) with hl
  have l0 : 0 < l := by linarith
  have l1 : 1 ≤ l := by linarith
  set A : ℝ := Rq q α l with hA
  obtain ⟨htl, h160, hAl⟩ := hL3 l hLL3
  rw [← hA] at hAl
  have hAη : A ≤ η * l := (div_le_iff₀ l0).1 hAl
  have hS : Setting E μ P ω α l A := setting_Rq l1
  have hA0 : 0 < A := (rpow_pos_of_pos l0 _).trans_le hS.rpow_le
  have hA160 : 160 ≤ A := h160.trans hS.rpow_le
  have hAn : A ≤ ηn * l :=
    hAη.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) l0.le)
  have hAm : A ≤ ηm * l :=
    hAη.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) l0.le)
  have hAu : A ≤ ηu * l :=
    hAη.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) l0.le)
  have hAd : den * A ≤ l := by
    have h := hAη.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) l0.le)
    rw [one_div_mul_eq_div, le_div_iff₀ hden0] at h
    linarith
  have t1 : 0 ≤ 1000000 * Cr * Bi * A := by positivity
  have t2 : 0 ≤ H ^ 2 * Cr * Bi * A := by positivity
  have t3 : 0 ≤ (4 * (N : ℝ) + 4) ^ 2 * A := mul_nonneg (sq_nonneg _) hA0.le
  rw [hden, add_mul, add_mul, add_mul] at hAd
  have c1 : 1000000 * Cr * Bi * A ≤ l := by linarith
  have c2 : H ^ 2 * Cr * Bi * A ≤ l := by linarith
  have c3 : (4 * (N : ℝ) + 4) ^ 2 * A ≤ l := by linarith
  have c4 : 1000 * A ≤ l := by linarith
  set W : ℝ := √(l * A) with hW
  have hW2 : W ^ 2 = l * A := sq_sqrt (by positivity)
  have hW0 : 0 < W := sqrt_pos.2 (by positivity)
  have hWN : (4 * (N : ℝ) + 4) * W ≤ l := by
    refine (pow_le_pow_iff_left₀ (by positivity) l0.le two_ne_zero).1 ?_
    rw [mul_pow, hW2]
    have := mul_le_mul_of_nonneg_left c3 l0.le
    linarith
  have hAW : 16 * A ≤ W := by
    refine (pow_le_pow_iff_left₀ (by positivity) hW0.le two_ne_zero).1 ?_
    rw [hW2]
    have h1 : 256 * A ≤ l := by linarith
    have := mul_le_mul_of_nonneg_right h1 hA0.le
    nlinarith
  have hWl : 4 * W ≤ l := by
    have h1 : (4 : ℝ) ≤ 4 * N + 4 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    exact (mul_le_mul_of_nonneg_right h1 hW0.le).trans hWN
  have hAl' : A ≤ l := by linarith
  -- suppose that the cost is rarely below
  by_contra hcon
  rw [not_le] at hcon
  have hlow : P {a | cst E μ (ω a) 0 (l : ℂ) ≤ l - ε1 * A / 2} ≤ ENNReal.ofReal (min pu (p0 / 4)) := by
    have e : l - ε1 * A / 2 = l - ε1 / 2 * A := by ring
    rw [e]
    exact hcon.le
  set σo : ℝ := A / 16 with hσo
  have hσo10 : 10 ≤ σo := by rw [hσo]; linarith
  have hexpo : exp (-σo ^ 2) ≤ exp (-(1 / 256) * l ^ (2 * α)) := by
    refine exp_le_exp.2 ?_
    have h3 : l ^ (2 * α) ≤ A ^ 2 := by
      have h4 := pow_le_pow_left₀ (rpow_nonneg l0.le α) hS.rpow_le 2
      rwa [← rpow_natCast (l ^ α), ← rpow_mul l0.le, mul_comm α] at h4
    rw [hσo]
    nlinarith
  have hocc : ∀ (z : ℂ) (m : ℕ), (2 * m + 1 : ℝ) ≤ Cn * l →
      P {a | ¬ AllOcc (ω a) z m σo} ≤ ENNReal.ofReal εo := by
    intro z m hm
    refine (measure_not_allOcc hω z m (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ htl
    have h3 := pow_le_pow_left₀ (by positivity) hm 2
    have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left hexpo (show (0 : ℝ) ≤ 41 ^ 2 by positivity))
      (by positivity) (by positivity)
    refine h4.trans_eq ?_
    ring
  -- the boxes of one column
  set n1 : ℕ := ⌈(2 * μ + 2) * l⌉₊ with hn1d
  have hn1lo : (2 * μ + 2) * l ≤ n1 := Nat.le_ceil _
  have hn1hi : (n1 : ℝ) ≤ (2 * μ + 2) * l + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  set N1 : ℕ := 2 * n1 + ⌈l⌉₊ + 8 with hN1
  have hN1R : (N1 : ℝ) = 2 * n1 + ⌈l⌉₊ + 8 := by rw [hN1]; push_cast; ring
  have hcl : (⌈l⌉₊ : ℝ) ≤ l + 1 := (Nat.ceil_lt_add_one l0.le).le
  have hcl' : l ≤ ⌈l⌉₊ := Nat.le_ceil _
  set ρ : ℝ := 2 * n1 + 4 + 22 * σo with hρ
  set ρu : ℝ := (4 * μ + 10) * l with hρu
  have hρρu : l + ρ ≤ ρu := by
    have e : ρu = l + ((4 * μ + 4) * l + 5 * l) := by rw [hρu]; ring
    have e2 : (4 * μ + 4) * l = 2 * ((2 * μ + 2) * l) := by ring
    have h1 : 22 * σo ≤ 2 * l := by rw [hσo]; linarith
    rw [e, hρ]
    linarith
  set Mc : ℝ := 2 * μ * l with hMc
  have hMc0 : 0 ≤ Mc := by positivity
  set ctr : ℕ → ℤ → ℂ := fun i w => ⟨i * l, w * δ * W / 2⟩ with hctr
  -- a column is good with positive probability
  have hbad : ∀ (i : ℕ) (w : ℤ),
      P {a | ¬ Pos E (ω a ∩ closedBall (ctr i w) ρu) μ A l δ Mc (ctr i w)}
        ≤ ENNReal.ofReal τ := by
    intro i w
    set c : ℂ := ctr i w with hc
    set c' : ℂ := c + 1 * (l : ℂ) with hc'
    set Mv : ℂ → ℂ → Set Ω := fun z h => {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ,
      |a0| ≤ 3 * A ∧ |a1| ≤ 3 * A ∧ |b0| ≤ 3 * W ∧ |b1| ≤ 3 * W ∧ |b1 - b0| ≤ δ0 * W ∧
      dist z' (z + h * (l : ℂ)) ≤ W ∧ (nearest (ω a) (z + h * ⟨a0, b0⟩)).Subsingleton ∧
      (nearest (ω a) (z + h * ⟨a1, b1⟩)).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
      cst E μ (ω a) (z + h * ⟨a1, b1⟩) z' + (a1 - a0) + 1 / 100 * A
        < cst E μ (ω a) (z + h * ⟨a0, b0⟩) z'} with hMv
    have hMvP : ∀ (z h : ℂ), ‖h‖ = 1 → P (Mv z h) ≤ ENNReal.ofReal γ := fun z h hh =>
      hmv Ω P ω hω l A hS hLLm hAm z h hh l le_rfl (by linarith)
    set Bc : Set Ω := {a | cst E μ (ω a) c c' ≤ l + A / 4} with hBc
    set Bo : Set Ω := {a | ¬ AllOcc (ω a) c N1 σo} with hBo
    have PBo : P Bo ≤ ENNReal.ofReal γ := by
      refine (hocc c N1 ?_).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      have h1 : (2 * N1 + 1 : ℝ) ≤ (12 * μ + 40) * l := by
        have e : (12 * μ + 40) * l = 4 * ((2 * μ + 2) * l) + 2 * l + (4 * μ * l + 30 * l) := by ring
        have h2 : l ≤ μ * l := le_mul_of_one_le_left l0.le hμ
        have e2 : 4 * μ * l = 4 * (μ * l) := by ring
        rw [e, hN1R]
        linarith
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ l0.le)
      have : 0 ≤ 12 * μ * n := by positivity
      rw [hCn]
      linarith
    have PBc : P Bc ≤ ENNReal.ofReal (1 - 3 * p0 / 4) := by
      have hd : dist c c' = l := by
        have e : c - c' = ((-l : ℝ) : ℂ) := by
          rw [hc', one_mul]
          push_cast
          ring
        rw [dist_eq_norm, e, Complex.norm_real, norm_neg, norm_of_nonneg l0.le]
      have m1 := map_T_eq hω hE c c'
      rw [hd] at m1
      have hBm : MeasurableSet {y : ℝ | y / μ ≤ l + A / 4} :=
        measurableSet_le (measurable_id.div_const μ) measurable_const
      have e0 : P Bc = P {a | cst E μ (ω a) 0 (l : ℂ) ≤ l + A / 4} := by
        have := congrArg (fun ν : Measure ℝ => ν {y : ℝ | y / μ ≤ l + A / 4}) m1
        rw [Measure.map_apply (Rate.measurable_T hω hE _ _) hBm,
          Measure.map_apply (Rate.measurable_T hω hE _ _) hBm] at this
        exact this
      rw [e0]
      set G : Set Ω := {a | A / 4 < |tau E μ ω l a - l|} with hG
      have PG : ENNReal.ofReal p0 ≤ P G := (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        (hnd Ω P ω hω L hrec hLLn hAn)
      set T : Set Ω := {a | cst E μ (ω a) 0 (l : ℂ) ≤ l + A / 4} with hT
      have Tm : MeasurableSet T :=
        measurableSet_le (measurable_tau hω hE μ l) measurable_const
      set Lw : Set Ω := {a | cst E μ (ω a) 0 (l : ℂ) ≤ l - ε1 * A / 2} with hLw
      have PLw : P Lw ≤ ENNReal.ofReal (p0 / 4) :=
        hlow.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      have sub : G ⊆ Tᶜ ∪ Lw := by
        intro a ha
        by_cases h : a ∈ T
        swap
        · exact Or.inl h
        refine Or.inr ?_
        change A / 4 < |cst E μ (ω a) 0 (l : ℂ) - l| at ha
        change cst E μ (ω a) 0 (l : ℂ) ≤ l + A / 4 at h
        change cst E μ (ω a) 0 (l : ℂ) ≤ l - ε1 * A / 2
        have h1 : ε1 * A / 2 ≤ A / 4 := by
          have := mul_le_mul_of_nonneg_right hε14 hA0.le
          linarith
        rcases lt_abs.1 ha with h2 | h2
        · linarith
        · linarith
      have h1 : ENNReal.ofReal p0 ≤ P Tᶜ + ENNReal.ofReal (p0 / 4) :=
        PG.trans ((measure_mono sub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl PLw)))
      have h2 : P T + P Tᶜ = 1 := by rw [measure_add_measure_compl Tm, measure_univ]
      have PT := measure_ne_top P T
      have PTc := measure_ne_top P Tᶜ
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PTc, ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_add PTc ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal (by linarith)] at h3
      have h4 := congrArg ENNReal.toReal h2
      rw [ENNReal.toReal_add PT PTc, ENNReal.toReal_one] at h4
      rw [← ENNReal.ofReal_toReal PT]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have total : P (Bc ∪ Bo ∪ Mv c 1 ∪ Mv c' (-1)) ≤ ENNReal.ofReal τ := by
      have h1 : 0 ≤ 1 - 3 * p0 / 4 := by linarith
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add PBc PBo)) (hMvP c 1 norm_one)))
        (hMvP c' (-1) (by rw [norm_neg, norm_one]))).trans ?_)
      rw [← ENNReal.ofReal_add h1 hγ0.le, ← ENNReal.ofReal_add (add_nonneg h1 hγ0.le) hγ0.le,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 hγ0.le) hγ0.le) hγ0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hγ, hτ]
      linarith
    refine le_trans (measure_mono_ae ?_) total
    have huq : ∀ᵐ a ∂P, ∀ m : ℕ, (nearest (ω a) (denseSeq ℂ m)).Subsingleton :=
      ae_all_iff.2 fun m => Rate.ae_nearest_unique hω _
    filter_upwards [huq, Rate.ae_nearest_unique hω c, Rate.ae_nearest_unique hω c']
      with a hq1 nc nc'
    intro hbadpos
    by_contra hgood
    change a ∉ Bc ∪ Bo ∪ Mv c 1 ∪ Mv c' (-1) at hgood
    rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hgood
    obtain ⟨⟨⟨gc, go⟩, g1⟩, g2⟩ := hgood
    have hcc : l + A / 4 < cst E μ (ω a) c c' := not_le.1 gc
    have hoc : AllOcc (ω a) c N1 σo := not_not.1 go
    refine hbadpos fun m m' yr yi zr zi => ?_
    set y := denseSeq ℂ m with hy
    set z := denseSeq ℂ m' with hz
    have hδW : 2 * δ * W ≤ W / 500 := by
      have := mul_le_mul_of_nonneg_right hδ1 hW0.le
      linarith
    have hδW0 : 0 ≤ δ * W := (mul_pos hδp hW0).le
    set a0 : ℝ := (y - c).re with ha0
    set b0 : ℝ := (y - c).im with hb0'
    set a1 : ℝ := (z - c).re - l with ha1
    set b1 : ℝ := (z - c).im with hb1'
    have ey : c + 1 * ⟨a0, b0⟩ = y := by
      have e : (⟨a0, b0⟩ : ℂ) = y - c := Complex.eta _
      rw [e, one_mul, add_sub_cancel]
    have ez : c' + -1 * ⟨-a1, -b1⟩ = z := by
      have e : (⟨-a1, -b1⟩ : ℂ) = -⟨a1, b1⟩ := by apply Complex.ext <;> simp
      have e2 : (⟨a1, b1⟩ : ℂ) = z - c - (l : ℂ) := by
        apply Complex.ext
        · simp [ha1]
        · simp [hb1']
      rw [e, neg_mul_neg, one_mul, e2, hc']
      ring
    have yc : dist y c ≤ W := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |a0| + |b0| ≤ W
      linarith
    have z0 : |(0 : ℝ)| ≤ 3 * A := by rw [abs_zero]; positivity
    have z0' : |(0 : ℝ)| ≤ 3 * W := by rw [abs_zero]; positivity
    have A3 : ∀ t : ℝ, |t| ≤ 2 * A → |t| ≤ 3 * A := fun t h => h.trans (by linarith)
    have W3 : ∀ t : ℝ, |t| ≤ 2 * δ * W → |t| ≤ 3 * W := fun t h => h.trans (by linarith)
    have bδ : ∀ t : ℝ, |t| ≤ 2 * δ * W → |t| ≤ δ0 * W := fun t h =>
      h.trans (mul_le_mul_of_nonneg_right hδ2 hW0.le)
    have e00 : ∀ p h : ℂ, p + h * ⟨0, 0⟩ = p := fun p h => by
      have : (⟨0, 0⟩ : ℂ) = 0 := rfl
      rw [this, mul_zero, add_zero]
    have k1 : cst E μ (ω a) c c' ≤ cst E μ (ω a) y c' + a0 + 1 / 100 * A := by
      by_contra h
      refine g1 ⟨0, 0, a0, b0, c', z0, A3 _ yr, z0', W3 _ yi, ?_, ?_, ?_, ?_, nc', ?_⟩
      · rw [sub_zero]; exact bδ _ yi
      · rw [hc', dist_self]; exact hW0.le
      · rw [e00]; exact nc
      · rw [ey]; exact hq1 m
      · rw [e00, ey, sub_zero]; exact not_le.1 h
    have k2 : cst E μ (ω a) c' y ≤ cst E μ (ω a) z y + (-a1) + 1 / 100 * A := by
      by_contra h
      have A1 : |(-a1)| ≤ 3 * A := by rw [abs_neg]; exact A3 _ zr
      have B1 : |(-b1)| ≤ 3 * W := by rw [abs_neg]; exact W3 _ zi
      refine g2 ⟨0, 0, -a1, -b1, y, z0, A1, z0', B1, ?_, ?_, ?_, ?_, hq1 m, ?_⟩
      · rw [sub_zero, abs_neg]; exact bδ _ zi
      · have e : c' + -1 * (l : ℂ) = c := by rw [hc']; ring
        rw [e]; exact yc
      · rw [e00]; exact nc'
      · rw [ez]; exact hq1 m'
      · rw [e00, ez, sub_zero]; exact not_le.1 h
    rw [cst_comm hE μ c' y, cst_comm hE μ z y] at k2
    have dyz : dist y z ≤ l + a1 - a0 + A / 100 := by
      set p : ℝ := l + a1 - a0 with hp
      have e : dist y z = √(p ^ 2 + (b1 - b0) ^ 2) := by
        rw [dist_comm, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
        have e1 : (z - y).re = p := by
          have e2 : z - y = (z - c) - (y - c) := by ring
          rw [e2, Complex.sub_re, hp, ha0, ha1]
          ring
        have e3 : (z - y).im = b1 - b0 := by
          have e2 : z - y = (z - c) - (y - c) := by ring
          rw [e2, Complex.sub_im]
        rw [e1, e3]
        congr 1
        ring
      have a0' := abs_le.1 yr
      have a1' := abs_le.1 zr
      have p2 : l / 2 ≤ p := by linarith
      have p0' : 0 < p := by linarith
      have hbb : (b1 - b0) ^ 2 ≤ l * A / 10000 := by
        have h1 : |b1 - b0| ≤ W / 100 := by
          refine (abs_sub _ _).trans ?_
          linarith
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, div_pow, hW2] at this
        exact this.trans_eq (by norm_num)
      have h1 : √(p ^ 2 + (b1 - b0) ^ 2) ≤ p + (b1 - b0) ^ 2 / (2 * p) := by
        rw [sqrt_le_left (by positivity)]
        have e1 : (p + (b1 - b0) ^ 2 / (2 * p)) ^ 2
            = p ^ 2 + (b1 - b0) ^ 2 + ((b1 - b0) ^ 2 / (2 * p)) ^ 2 := by
          field_simp
          ring
        rw [e1]
        linarith [sq_nonneg ((b1 - b0) ^ 2 / (2 * p))]
      have h2 : (b1 - b0) ^ 2 / (2 * p) ≤ A / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left p2 hA0.le
        have e1 : A / 100 * (2 * p) = A * p / 50 := by ring
        have e2 : A * (l / 2) = l * A / 2 := by ring
        have : 0 ≤ l * A := by positivity
        linarith
      rw [e]
      linarith
    have gain : dist y z + A / 8 ≤ cst E μ (ω a) y z := by
      have a1' := abs_le.1 zr
      linarith
    -- the cost of the whole network, and of the part in the disc
    have dyc : dist y c ≤ l := yc.trans (by linarith)
    have hdist : dist y z ≤ l + 5 * A := by
      have a0' := abs_le.1 yr
      have a1' := abs_le.1 zr
      linarith
    have hn' : Mc + 2 * σo + dist y z + 3 ≤ n1 := by
      have e : (2 * μ + 2) * l = Mc + 2 * l := by rw [hMc]; ring
      have h1 : 2 * σo + dist y z + 3 ≤ 2 * l := by rw [hσo]; linarith
      linarith
    have hMdist : μ * (dist y z + A / 8) ≤ Mc := by
      have h1 : dist y z + A / 8 ≤ 2 * l := by linarith
      have := mul_le_mul_of_nonneg_left h1 hμ0.le
      rw [hMc]
      linarith
    have hV : μ * (dist y z + A / 8) ≤ cut E (ω a) y z Mc := by
      refine le_csInf ⟨Mc, mem_insert _ _⟩ ?_
      rintro t (rfl | ⟨lp, hlp, rfl⟩)
      · exact hMdist
      have h1 : cst E μ (ω a) y z ≤ pathLength lp / μ := by
        unfold cst Rate.T
        exact div_le_div_of_nonneg_right (routeDist_le hlp) hμ0.le
      have := gain.trans h1
      rw [le_div_iff₀ hμ0] at this
      linarith
    have occy : AllOcc (ω a) y n1 σo := by
      refine allOcc_sub hoc dyc ?_
      rw [hN1R]
      linarith
    have ballsub : closedBall y ρ ⊆ closedBall c ρu := by
      intro t ht
      have h1 := mem_closedBall.1 ht
      have h2 := dist_triangle t y c
      exact mem_closedBall.2 (by linarith)
    have agree : ω a ∩ closedBall y ρ = ω a ∩ closedBall c ρu ∩ closedBall y ρ := by
      rw [inter_assoc, inter_eq_right.2 ballsub]
    have occy' : AllOcc (ω a ∩ closedBall c ρu) y n1 σo :=
      allOcc_of_agree (by linarith) le_rfl agree occy
    exact hV.trans (cut_le_of_agree hE hσo10 le_rfl agree.symm occy' hMc0 hn')
  -- some column of every block is good
  set s : ℝ := ((n * L : ℕ) : ℝ) with hs
  have hsl : s = n * l := by rw [hs, Nat.cast_mul]
  have s0 : 0 < s := by rw [hsl]; positivity
  have hls : l ≤ s := by
    rw [hsl]
    exact le_mul_of_one_le_left l0.le (by linarith)
  have hs6 : 1000000 ≤ s := hL6.trans hls
  set Fb : ℕ → ℤ → Set Ω := fun j w => {a | ∀ r < mm,
    ¬ Pos E (ω a ∩ closedBall (ctr (j * nb + r * b) w) ρu) μ A l δ Mc (ctr (j * nb + r * b) w)}
    with hFb
  have PFb : ∀ j w, P (Fb j w) ≤ ENNReal.ofReal (τ ^ mm) := by
    intro j w
    classical
    set U : ℕ → Set ℂ := fun r => closedBall (ctr (j * nb + r * b) w) ρu with hU
    set F : ℕ → Set ℂ → ℝ≥0∞ := fun r V =>
      if Pos E (V ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w) then 0 else 1 with hF
    have Fm : ∀ r ∈ Finset.range mm, Measurable fun W' : Law.Config => F r W'.1 := by
      intro r _
      have m := measurableSet_pos (E := E) (ω := fun W' : Law.Config => W'.1 ∩ U r)
        (randomPoints_inter Law.randomPoints measurableSet_closedBall) hE μ A l δ hMc0
        (ctr (j * nb + r * b) w)
      exact Measurable.ite m measurable_const measurable_const
    have Fl : ∀ r ∈ Finset.range mm, ∀ V : Set ℂ, F r (V ∩ U r) = F r V := by
      intro r _ V
      simp only [hF]
      rw [inter_assoc, inter_self]
    have disj : (↑(Finset.range mm) : Set ℕ).Pairwise (Function.onFun Disjoint U) := by
      intro r _ r' _ hne
      rw [Function.onFun, disjoint_left]
      intro t h1 h2
      have d1 := mem_closedBall.1 h1
      have d2 := mem_closedBall.1 h2
      have d3 := dist_triangle (ctr (j * nb + r * b) w) t (ctr (j * nb + r' * b) w)
      rw [dist_comm _ t] at d3
      have sep : (b : ℝ) * l ≤ dist (ctr (j * nb + r * b) w) (ctr (j * nb + r' * b) w) := by
        rw [dist_eq_norm]
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        have e : (ctr (j * nb + r * b) w - ctr (j * nb + r' * b) w).re
            = ((r : ℝ) - r') * (b * l) := by
          simp only [hctr, Complex.sub_re]
          push_cast
          ring
        rw [e, abs_mul, abs_of_pos (mul_pos hb0 l0)]
        refine le_mul_of_one_le_left (mul_pos hb0 l0).le ?_
        have : (r : ℤ) - r' ≠ 0 := by omega
        have := Int.one_le_abs this
        exact_mod_cast this
      have h3 := mul_le_mul_of_nonneg_right hbR l0.le
      have e : (8 * μ + 30) * l = 2 * ρu + 10 * l := by rw [hρu]; ring
      linarith
    have key := lintegral_prod_local hω (Finset.range mm) U
      (fun _ => measurableSet_closedBall) disj F Fm Fl
    have m1 : ∀ r, MeasurableSet {a | Pos E (ω a ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w)} :=
      fun r => measurableSet_pos (ω := fun a => ω a ∩ U r)
        (randomPoints_inter ⟨hω.locallyFinite, hω.measurable_count⟩ measurableSet_closedBall) hE
        μ A l δ hMc0 _
    have one : ∀ r ∈ Finset.range mm, ∫⁻ a, F r (ω a) ∂P ≤ ENNReal.ofReal τ := by
      intro r _
      have e : (fun a => F r (ω a))
          = {a | ¬ Pos E (ω a ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w)}.indicator 1 := by
        funext a
        by_cases h : Pos E (ω a ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w)
        · rw [indicator_of_notMem (by simpa using h)]
          simp only [hF, if_pos h]
        · rw [indicator_of_mem (by simpa using h)]
          simp only [hF, if_neg h, Pi.one_apply]
      have mc : MeasurableSet
          {a | ¬ Pos E (ω a ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w)} := (m1 r).compl
      rw [e, lintegral_indicator_one mc]
      exact hbad _ w
    have sub : Fb j w = {a | ∀ r < mm,
        ¬ Pos E (ω a ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w)} := rfl
    have e : ∀ a, (Fb j w).indicator 1 a = ∏ r ∈ Finset.range mm, F r (ω a) := by
      intro a
      by_cases h : a ∈ Fb j w
      · rw [indicator_of_mem h, Pi.one_apply, Finset.prod_eq_one]
        intro r hr'
        simp only [hF]
        exact if_neg (h r (Finset.mem_range.1 hr'))
      · rw [indicator_of_notMem h]
        rw [sub] at h
        simp only [mem_setOf_eq, not_forall, not_not] at h
        obtain ⟨r, hr', hp⟩ := h
        refine (Finset.prod_eq_zero (Finset.mem_range.2 hr') ?_).symm
        simp only [hF]
        exact if_pos hp
    have Fbm : MeasurableSet (Fb j w) := by
      have e1 : Fb j w = ⋂ r ∈ Finset.range mm,
          {a | Pos E (ω a ∩ U r) μ A l δ Mc (ctr (j * nb + r * b) w)}ᶜ := by
        ext a
        simp only [sub, mem_setOf_eq, mem_iInter, Finset.mem_range, mem_compl_iff]
      rw [e1]
      exact Finset.measurableSet_biInter _ fun r _ => (m1 r).compl
    rw [← lintegral_indicator_one Fbm, lintegral_congr e, key,
      ENNReal.ofReal_pow hτ0.le]
    refine (Finset.prod_le_prod' one).trans_eq ?_
    rw [Finset.prod_const, Finset.card_range]
  set Bg : Set Ω := ⋃ j ∈ Finset.range K, ⋃ w ∈ Finset.Icc (-(Nw : ℤ)) Nw, Fb j w with hBg
  have PBg : P Bg ≤ ENNReal.ofReal (1 / 8) := by
    have one : ∀ j ∈ Finset.range K, P (⋃ w ∈ Finset.Icc (-(Nw : ℤ)) Nw, Fb j w)
        ≤ ENNReal.ofReal ((2 * Nw + 1) * τ ^ mm) := by
      intro j _
      refine (measure_biUnion_finset_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun w _ => PFb j w).trans_eq ?_)
      have c : (Finset.Icc (-(Nw : ℤ)) Nw).card = 2 * Nw + 1 := by
        rw [Int.card_Icc]
        omega
      rw [c, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      rfl
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ one).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hKexp)
    have hNwR : (2 * Nw + 1 : ℝ) ≤ (2 * Cw + 1) * n := by
      have h1 : (Nw : ℝ) ≤ 2 * N / δ + 3 := by
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * N / δ by positivity)).le
        rw [hNw]
        push_cast
        linarith
      have h2 : 2 * (N : ℝ) / δ ≤ 2 * (Nc + 1) / δ * n := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hδp.le
        have e : 2 * ((Nc : ℝ) + 1) * n = 2 * (Nc * n + n) := by ring
        rw [e, hNR]
        linarith
      have e : (2 * Cw + 1) * n = 2 * (2 * (Nc + 1) / δ * n) + 9 * n := by
        rw [hCw]; ring
      have h3 : 0 ≤ 2 * ((Nc : ℝ) + 1) / δ * n := by positivity
      rw [e]
      linarith
    have hτm : τ ^ mm ≤ exp (-κ * (K : ℝ) ^ (1 / 20 : ℝ)) := by
      have e : τ ^ mm = exp (-κ * mm) := by
        rw [hκ, neg_neg, mul_comm, exp_nat_mul, exp_log hτ0]
      rw [e]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hmlo hκ0.le
      linarith
    have hnK : (n : ℝ) ≤ 2 * b * (K : ℝ) ^ 2 := by
      have h1 : (K : ℝ) ^ (1 / 20 : ℝ) ≤ K := by
        have := rpow_le_rpow_of_exponent_le hK1 (show (1 / 20 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have h2 : (nb : ℝ) ≤ 2 * b * K :=
        hnbhi.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
      have e : (K : ℝ) * (2 * b * K) = 2 * b * (K : ℝ) ^ 2 := by ring
      rw [hnR]
      linarith
    have h1 : (2 * Nw + 1 : ℝ) * τ ^ mm
        ≤ (2 * Cw + 1) * (2 * b * (K : ℝ) ^ 2) * exp (-κ * (K : ℝ) ^ (1 / 20 : ℝ)) :=
      mul_le_mul (hNwR.trans (mul_le_mul_of_nonneg_left hnK (by positivity))) hτm
        (pow_nonneg hτ0.le _) (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 hK0.le).trans_eq ?_
    ring
  -- the tube
  set Ls : ℝ := ((Bi * (n * L) : ℕ) : ℝ) with hLsd
  have hLs : Ls = Bi * s := by rw [hLsd, hs, Nat.cast_mul]
  have hLs1 : 1 ≤ Ls := by
    rw [hLs]
    exact one_le_mul_of_one_le_of_one_le hBiR (by linarith)
  set As : ℝ := Rq q α Ls with hAs
  have hSs : Setting E μ P ω α Ls As := setting_Rq hLs1
  have hAs0 : 0 < As := (rpow_pos_of_pos (one_pos.trans_le hLs1) _).trans_le hSs.rpow_le
  set Q : ℝ := Qs α Ls As s with hQ
  have hQ0 : 0 < Q := Qs_pos (one_pos.trans_le hLs1) hAs0 s0
  have hsLs : s ≤ Ls := by
    rw [hLs]
    exact le_mul_of_one_le_left s0.le hBiR
  have hQhi : Q ≤ Cr * Bi * n * A := by
    have h1 : Q ≤ As := by
      rw [hQ]
      unfold Qs
      refine mul_le_of_le_one_left hAs0.le (rpow_le_one (div_nonneg s0.le
        (zero_le_one.trans hLs1)) ?_ hα.le)
      rw [div_le_one (one_pos.trans_le hLs1)]
      exact hsLs
    have hlLs : l ≤ Ls := hls.trans hsLs
    have h2 := hrat l Ls l1 hlLs
    rw [← hAs, ← hA] at h2
    have e : Ls / l = Bi * n := by
      rw [hLs, hsl]
      field_simp
    rw [e] at h2
    have h3 : ((Bi : ℝ) * n) ^ (7 / 10 : ℝ) ≤ Bi * n := by
      have h4 : (1 : ℝ) ≤ Bi * n :=
        one_le_mul_of_one_le_of_one_le hBiR (by linarith)
      have := rpow_le_rpow_of_exponent_le h4 (show (7 / 10 : ℝ) ≤ 1 by norm_num)
      rwa [rpow_one] at this
    refine h1.trans (h2.trans ?_)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCr.le) hA0.le
    exact this.trans_eq (by ring)
  set Wt : ℝ := √(s * Q) with hWt
  have hWt0 : 0 < Wt := sqrt_pos.2 (mul_pos s0 hQ0)
  have hWthi : Wt ≤ cw * n * W := by
    refine (sqrt_le_left (by positivity)).2 ?_
    have e : (cw * n * W) ^ 2 = s * (Cr * Bi * n * A) := by
      rw [mul_pow, mul_pow, hcw, sq_sqrt (by positivity), hW2, hsl]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hQhi s0.le
  have hQs : Q ≤ s / 1000000 := by
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right hQhi (by norm_num)).trans ?_
    have := mul_le_mul_of_nonneg_left c1 hn0.le
    rw [hsl]
    linarith
  have hHs : H ≤ s / √(s * Q) := by
    rw [← hWt, le_div_iff₀ hWt0]
    refine (pow_le_pow_iff_left₀ (by positivity) s0.le two_ne_zero).1 ?_
    rw [mul_pow, hWt, sq_sqrt (mul_pos s0 hQ0).le]
    have h1 : H ^ 2 * Q ≤ s := by
      refine (mul_le_mul_of_nonneg_left hQhi (sq_nonneg H)).trans ?_
      have := mul_le_mul_of_nonneg_left c2 hn0.le
      rw [hsl]
      linarith
    have := mul_le_mul_of_nonneg_left h1 s0.le
    nlinarith
  have hBs : Bt * s ≤ Ls := by
    rw [hLs]
    exact mul_le_mul_of_nonneg_right hBiB s0.le
  have htb := htube Ω P ω hω Ls As hSs 0 1 norm_one s hs6 hQs hBs H hH0 hHs
  rw [← hQ, ← hWt] at htb
  set Bt' : Set Ω := {a | ∃ z z' : ℂ, dist z 0 ≤ Wt ∧ dist z' (0 + 1 * (s : ℂ)) ≤ Wt ∧
    (nearest (ω a) z).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
    ∃ lp, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') lp ∧
      pathLength lp ≤ Rate.T E (ω a) z z' + 1 ∧
      ∃ y ∈ lp, H * Wt < |((starRingEnd ℂ) (1 : ℂ) * (y - 0)).im|} with hBt'
  have htb' : P Bt' ≤ ENNReal.ofReal (1 / 8) := htb.trans (ENNReal.ofReal_le_ofReal hHtail)
  -- the uniform lower bound
  have hlow' : P {a | cst E μ (ω a) 0 (l : ℂ) ≤ l - ε1 * A / 2} ≤ ENNReal.ofReal pu :=
    hlow.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hun := huni Ω P ω hω l A hS hLLu hAu hlow' 0 1 norm_one
  set Bu : Set Ω := {a | ∃ m < n, ∃ α1 β1 α2 β2 : ℝ, |α1| ≤ A ∧ |α2| ≤ A ∧
    |β1| ≤ N * √(l * A) ∧ |β2| ≤ N * √(l * A) ∧ (0 : ℂ) + 1 * ⟨m * l + α1, β1⟩ ∈ ω a ∧
    (0 : ℂ) + 1 * ⟨(m + 1) * l + α2, β2⟩ ∈ ω a ∧
    cst E μ (ω a) (0 + 1 * ⟨m * l + α1, β1⟩) (0 + 1 * ⟨(m + 1) * l + α2, β2⟩)
      < dist ((0 : ℂ) + 1 * ⟨m * l + α1, β1⟩) (0 + 1 * ⟨(m + 1) * l + α2, β2⟩) - ε1 * A} with hBu
  -- the occupancy
  set ng : ℕ := ⌈5 * μ * s⌉₊ + 5 with hng
  have hnglo : 5 * μ * s + 5 ≤ ng := by
    have := Nat.le_ceil (5 * μ * s)
    rw [hng]; push_cast; linarith
  have hnghi : (ng : ℝ) ≤ 5 * μ * s + 6 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 5 * μ * s by positivity)).le
    rw [hng]; push_cast; linarith
  set Bo : Set Ω := {a | ¬ AllOcc (ω a) 0 ng σo} with hBo
  have PBo : P Bo ≤ ENNReal.ofReal (1 / 8) := by
    refine (hocc 0 ng ?_).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have h1 : (2 * ng + 1 : ℝ) ≤ (10 * μ * n + 13) * l := by
      have e : (10 * μ * n + 13) * l = 2 * (5 * μ * s) + 13 * l := by rw [hsl]; ring
      rw [e]
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ l0.le)
    have : 0 ≤ μ * n := by positivity
    rw [hCn]
    linarith
  set Bad : Set Ω := Bo ∪ Bt' ∪ Bu ∪ Bg with hBad
  have PBad : P Bad ≤ ENNReal.ofReal (1 / 2) := by
    have g : (0 : ℝ) ≤ 1 / 8 := by norm_num
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add PBo htb')) hun)) PBg).trans_eq ?_)
    rw [← ENNReal.ofReal_add g g, ← ENNReal.ofReal_add (add_nonneg g g) g,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg g g) g) g]
    norm_num
  -- on the good event the cost is large
  set gain : ℝ := K * θ ^ 2 * A / 16 with hgain
  have hgain0 : 0 < gain := by positivity
  have main : ∀ᵐ a ∂P, a ∉ Bad → gain ≤ |tau E μ ω s a - s| := by
    filter_upwards [hω.ae_exists_shortest hE, hω.ae_nearest,
      Rate.ae_nearest_unique hω 0, Rate.ae_nearest_unique hω (s : ℂ)] with a ha hnear u0 us
    intro hnb
    rw [hBad, mem_union, mem_union, mem_union, not_or, not_or, not_or] at hnb
    obtain ⟨⟨⟨gO, gT⟩, gU⟩, gG⟩ := hnb
    have hAll : AllOcc (ω a) 0 ng σo := not_not.1 gO
    change gain ≤ |cst E μ (ω a) 0 (s : ℂ) - s|
    refine le_trans ?_ (le_abs_self _)
    have hgs : gain ≤ 2 * s := by
      have h1 : gain ≤ K * A := by
        have := mul_le_mul_of_nonneg_left hθ2 (mul_nonneg hK0.le hA0.le)
        have : 0 ≤ K * A := by positivity
        rw [hgain]
        linarith
      have h2 : (K : ℝ) ≤ n := by
        rw [hnR]
        exact le_mul_of_one_le_right hK0.le hnb1R
      have h3 := mul_le_mul h2 hAl' hA0.le hn0.le
      rw [hsl]
      have : 0 ≤ (n : ℝ) * l := by positivity
      linarith
    by_contra hcon'
    rw [not_le] at hcon'
    -- the shortest route
    have hsh := ha ∅ finite_empty (nearest (ω a) 0) (nearest (ω a) (s : ℂ)) (hnear 0).2
      (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hnear 0).1 (hnear s).1
    rw [union_empty] at hsh
    obtain ⟨rt, hrt, hlen⟩ := hsh
    have hT : Rate.T E (ω a) 0 (s : ℂ) = pathLength rt := hlen.symm
    have hcst : cst E μ (ω a) 0 (s : ℂ) = pathLength rt / μ := by unfold cst; rw [hT]
    have hlen3 : pathLength rt ≤ μ * (3 * s) := by
      have h1 : cst E μ (ω a) 0 (s : ℂ) ≤ 3 * s := by linarith
      rw [hcst, div_le_iff₀ hμ0] at h1
      linarith
    obtain ⟨u, hu, hhead⟩ := hrt.head
    obtain ⟨v, hv, hlast⟩ := hrt.last
    have hlne : 0 < rt.length := by
      rcases rt with _ | ⟨x, t⟩
      · simp at hhead
      · simp
    set last : ℕ := rt.length - 1 with hlast'
    have hll : last < rt.length := by omega
    set vp : ℕ → ℂ := fun p => rt.getD p 0 with hvp
    have hv0 : vp 0 = u := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlne] at hhead
      change rt.getD 0 0 = u
      rw [List.getD_eq_getElem _ _ hlne]
      exact Option.some.inj hhead
    have hvl : vp last = v := by
      rw [List.getLast?_eq_getElem?, ← hlast', List.getElem?_eq_getElem hll] at hlast
      change rt.getD last 0 = v
      rw [List.getD_eq_getElem _ _ hll]
      exact Option.some.inj hlast
    have hmem : ∀ p < rt.length, vp p ∈ rt := fun p hp => by
      change rt.getD p 0 ∈ rt
      rw [List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    -- the ends are near `0` and `s`
    have nearV : ∀ z w : ℂ, w ∈ nearest (ω a) z → dist z 0 + 4 ≤ ng → dist w z ≤ A := by
      intro z w hw hz
      obtain ⟨i, hi, hid⟩ := exists_cell (n := ng) (w := z) (x := 0) (by linarith)
      have occ := hAll i hi
      have mem : z ∈ ball (xc (cellAt 0 i)) (20 * σo) :=
        mem_ball.2 (lt_of_le_of_lt hid (by linarith))
      obtain ⟨v', hv', e⟩ := occ z mem
      have d := dist_of_idx_eq (by linarith : 0 < σo) e
      have := hw.2 v' hv'
      rw [dist_comm w z]
      rw [dist_comm v' z] at d
      have e1 : σo = A / 16 := hσo
      linarith
    have ds : dist (s : ℂ) 0 = s := by
      rw [dist_zero_right, Complex.norm_real, norm_of_nonneg s0.le]
    have hng4 : s + 4 ≤ ng := by
      have h1 := mul_le_mul_of_nonneg_right hμ s0.le
      linarith
    have du : dist u 0 ≤ A := nearV 0 u hu (by rw [dist_self]; linarith)
    have dv : dist v (s : ℂ) ≤ A := nearV s v hv (by rw [ds]; exact hng4)
    have hdx : ∀ y ∈ rt, dist y 0 ≤ 4 * μ * s := by
      intro y hy
      have h1 := dist_le_pathLength_of_mem rt u y hhead hy
      have h2 := dist_triangle y u 0
      rw [dist_comm u y] at h1
      have h3 := mul_le_mul_of_nonneg_right hμ s0.le
      linarith
    have hedge : ∀ p < last, dist (vp p) (vp (p + 1)) ≤ A := by
      intro p hp
      have hp1 : p + 1 < rt.length := by omega
      have hadj : E (ω a) (vp p) (vp (p + 1)) := by
        have h := hrt.chain.getElem p hp1
        change E (ω a) (rt.getD p 0) (rt.getD (p + 1) 0)
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hp1]
      have h1 : dist (vp p) 0 + 2 ≤ ng := by
        have := hdx _ (hmem p (by omega))
        have h2 : 0 ≤ μ * s := by positivity
        linarith
      obtain ⟨t, ht, htd⟩ := exists_cell (n := ng) (w := vp p) (x := 0) h1
      have nr := (hAll t ht).near hσo10 hE hadj (left_mem_segment ℝ _ _) htd
      have := dist_triangle_right (vp p) (vp (p + 1)) (xc (cellAt 0 t))
      have e1 : σo = A / 16 := hσo
      linarith [nr.1, nr.2]
    -- the tube
    have htube_v : ∀ y ∈ rt, |y.im| ≤ N * W := by
      intro y hy
      have h1 : |y.im| ≤ H * Wt := by
        by_contra h
        have e : (starRingEnd ℂ) (1 : ℂ) * (y - 0) = y := by rw [map_one, one_mul, sub_zero]
        refine gT ⟨0, (s : ℂ), by rw [dist_self]; exact hWt0.le, by
          rw [zero_add, one_mul, dist_self]; exact hWt0.le, u0, us, rt, hrt, by
            rw [hT]; linarith, y, hy, by rw [e]; exact not_le.1 h⟩
      refine h1.trans ((mul_le_mul_of_nonneg_left hWthi hH0).trans ?_)
      have e : H * (cw * n * W) = H * cw * n * W := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hW0.le
      have := mul_le_mul_of_nonneg_right hNc1 hn0.le
      rw [hNR]
      linarith
    -- the cuts
    set al : ℕ → ℝ := fun p => (vp p).re with hal
    set be : ℕ → ℝ := fun p => (vp p).im with hbe
    have hal0 : |al 0| ≤ A := by
      simp only [hal, hv0]
      rw [dist_zero_right] at du
      exact (Complex.abs_re_le_norm _).trans du
    have hall : |al last - s| ≤ A := by
      simp only [hal, hvl]
      rw [dist_eq_norm] at dv
      have := (Complex.abs_re_le_norm (v - (s : ℂ))).trans dv
      rwa [Complex.sub_re, Complex.ofReal_re] at this
    have hstep : ∀ p < last, al (p + 1) ≤ al p + A := by
      intro p hp
      have h2 := Complex.re_le_norm (vp (p + 1) - vp p)
      rw [← dist_eq_norm, dist_comm, Complex.sub_re] at h2
      simp only [hal]
      linarith [hedge p hp]
    have hex : ∀ m < n, ∃ p, p ≤ last ∧ (m : ℝ) * l - A ≤ al p ∧ (m = 0 → p = 0) ∧
        (m ≠ 0 → (m : ℝ) * l ≤ al p) ∧ al p ≤ m * l + A ∧
        ∀ p' ≤ last, (m : ℝ) * l ≤ al p' → m ≠ 0 → p ≤ p' := by
      intro m hm
      rcases eq_or_ne m 0 with h0 | h0
      · refine ⟨0, Nat.zero_le _, ?_, fun _ => rfl, fun h => absurd h0 h, ?_,
          fun _ _ _ h => absurd h0 h⟩
        · rw [h0, Nat.cast_zero, zero_mul]; linarith [(abs_le.1 hal0).1]
        · rw [h0, Nat.cast_zero, zero_mul]; linarith [(abs_le.1 hal0).2]
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have hmk : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
      have hend : (m : ℝ) * l ≤ al last := by
        have := mul_le_mul_of_nonneg_right hmk l0.le
        linarith [(abs_le.1 hall).1]
      have hex' : ∃ p, (m : ℝ) * l ≤ al p := ⟨last, hend⟩
      classical
      refine ⟨Nat.find hex', Nat.find_min' hex' hend, ?_, fun h => absurd h h0,
        fun _ => Nat.find_spec hex', ?_, fun p' _ hp' _ => Nat.find_min' hex' hp'⟩
      · linarith [Nat.find_spec hex']
      have hpos : Nat.find hex' ≠ 0 := by
        intro h
        have h1 := Nat.find_spec hex'
        rw [h] at h1
        have := mul_le_mul_of_nonneg_right hm1' l0.le
        linarith [(abs_le.1 hal0).2]
      obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have h1 := Nat.find_min hex' (show p' < Nat.find hex' by omega)
      have h2 := Nat.find_min' hex' hend
      rw [hp']
      have := hstep p' (by omega)
      rw [Nat.succ_eq_add_one]
      linarith [not_le.1 h1]
    choose! idx hidx hlo h00 hge hhi hmin using hex
    set ix : ℕ → ℕ := fun m => if m < n then idx m else last with hix
    have ixle : ∀ m, ix m ≤ last := fun m => by
      simp only [hix]
      split
      · exact hidx _ ‹_›
      · exact le_rfl
    have ix0 : ix 0 = 0 := by
      have : 0 < n := by omega
      simp only [hix, if_pos this]
      exact h00 0 this rfl
    have ixk : ix n = last := by simp only [hix, if_neg (lt_irrefl n)]
    have ixmono : ∀ m < n, ix m ≤ ix (m + 1) := by
      intro m hm
      rcases eq_or_ne m 0 with h0 | h0
      · rw [h0, ix0]; exact Nat.zero_le _
      by_cases hm1' : m + 1 < n
      · simp only [hix, if_pos hm, if_pos hm1']
        refine hmin m hm _ (hidx _ hm1') ?_ h0
        have h1 := hge (m + 1) hm1' (Nat.succ_ne_zero _)
        push_cast at h1
        linarith
      · have e1 : m + 1 = n := by omega
        rw [e1, ixk]
        exact ixle m
    have ixal : ∀ m ≤ n, |al (ix m) - m * l| ≤ A := by
      intro m hm
      rcases lt_or_eq_of_le hm with h | h
      · simp only [hix, if_pos h]
        rw [abs_le]
        constructor <;> linarith [hlo m h, hhi m h]
      · rw [h, ixk, ← hsl]
        exact hall
    set pc : ℕ → ℝ := fun m =>
      (∑ t ∈ Finset.Ico (ix m) (ix (m + 1)), dist (vp t) (vp (t + 1))) / μ with hpc
    set Δa : ℕ → ℝ := fun m => al (ix (m + 1)) - al (ix m) with hΔa
    set Δb : ℕ → ℝ := fun m => be (ix (m + 1)) - be (ix m) with hΔb
    have inV : ∀ p ≤ last, vp p ∈ ω a := fun p hp => hrt.mem _ (hmem p (by omega))
    have hbeN : ∀ p ≤ last, |be p| ≤ N * W := fun p hp => htube_v _ (hmem p (by omega))
    have piece : ∀ m < n, ∃ rp, Connects E (ω a) {vp (ix m)} {vp (ix (m + 1))} rp ∧
        pathLength rp = μ * pc m := by
      intro m hm
      have h2 := ixle (m + 1)
      have hp2 : ix (m + 1) < rt.length := by omega
      obtain ⟨sub, hsub, hsublen⟩ := sub_route (S := {vp (ix m)}) (T := {vp (ix (m + 1))}) 0 hrt
        (ixmono m hm) hp2 (mem_singleton _) (mem_singleton _)
      refine ⟨sub, hsub, ?_⟩
      rw [hsublen]
      simp only [hpc]
      rw [mul_div_cancel₀ _ hμ0.ne']
    -- distances of the cut points
    have Δal : ∀ m < n, l - 2 * A ≤ Δa m ∧ Δa m ≤ l + 2 * A := by
      intro m hm
      have h1 := abs_le.1 (ixal m hm.le)
      have h2 := abs_le.1 (ixal (m + 1) hm)
      push_cast at h2
      simp only [hΔa]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have dab : ∀ m < n, Δa m + Δb m ^ 2 / (3 * Δa m) ≤ dist (vp (ix m)) (vp (ix (m + 1))) := by
      intro m hm
      have h1 := Δal m hm
      have hΔ0 : 0 < Δa m := by linarith
      have hΔb' : |Δb m| ≤ Δa m := by
        have b1 := hbeN _ (ixle m)
        have b2 := hbeN _ (ixle (m + 1))
        have h3 : |Δb m| ≤ 2 * (N * W) := by
          simp only [hΔb]
          exact (abs_sub _ _).trans (by linarith)
        have e : (4 * (N : ℝ) + 4) * W = 2 * (2 * (N * W)) + 4 * W := by ring
        have : 0 ≤ (N : ℝ) * W := by positivity
        linarith
      refine (add_sq_div_le_sqrt hΔ0 hΔb').trans_eq ?_
      rw [dist_comm, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp only [hΔa, hΔb, hal, hbe, Complex.sub_re, Complex.sub_im]
      ring
    have low : ∀ m < n, Δa m + Δb m ^ 2 / (3 * Δa m) - ε1 * A ≤ pc m := by
      intro m hm
      have h1 := ixle m
      have h2 := ixle (m + 1)
      have coords : ∀ p ≤ last, ∀ t : ℝ, |al p - t| ≤ A →
          |be p| ≤ N * √(l * A) ∧ (0 : ℂ) + 1 * ⟨t + (al p - t), be p⟩ = vp p := by
        intro p hp t _
        refine ⟨hbeN p hp, ?_⟩
        rw [add_sub_cancel, zero_add, one_mul]
      have a1 := ixal m hm.le
      have a2 := ixal (m + 1) hm
      push_cast at a2
      obtain ⟨p2, p3⟩ := coords _ h1 _ a1
      obtain ⟨q2, q3⟩ := coords _ h2 _ a2
      have hcu : dist (vp (ix m)) (vp (ix (m + 1))) - ε1 * A
          ≤ cst E μ (ω a) (vp (ix m)) (vp (ix (m + 1))) := by
        by_contra h
        refine gU ⟨m, hm, _, _, _, _, a1, a2, p2, q2, by rw [p3]; exact inV _ h1,
          by rw [q3]; exact inV _ h2, ?_⟩
        rw [p3, q3]
        exact not_le.1 h
      have n1' : nearest (ω a) (vp (ix m)) = {vp (ix m)} := nearest_self (inV _ h1)
      have n2' : nearest (ω a) (vp (ix (m + 1))) = {vp (ix (m + 1))} := nearest_self (inV _ h2)
      obtain ⟨rp, hrp, hrplen⟩ := piece m hm
      have h3 : cst E μ (ω a) (vp (ix m)) (vp (ix (m + 1))) ≤ pc m := by
        unfold cst Rate.T
        rw [n1', n2', div_le_iff₀ hμ0, mul_comm, ← hrplen]
        exact routeDist_le hrp
      linarith [dab m hm]
    -- every block gains
    have block : ∀ j < K, θ ^ 2 * A / 8
        ≤ ∑ i ∈ Finset.range nb, (pc (j * nb + i) - Δa (j * nb + i)) := by
      intro j hj
      have hidx' : ∀ i < nb, j * nb + i < n := by
        intro i hi
        have h1 : (j + 1) * nb ≤ K * nb := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at h1
        omega
      have base : ∀ i ∈ Finset.range nb, -(ε1 * A) ≤ pc (j * nb + i) - Δa (j * nb + i) := by
        intro i hi
        have hm := hidx' i (Finset.mem_range.1 hi)
        have h1 := low _ hm
        have h2 := Δal _ hm
        have : 0 ≤ Δb (j * nb + i) ^ 2 / (3 * Δa (j * nb + i)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith
      have nbε : (nb : ℝ) * (ε1 * A) = θ ^ 2 * A / 16 := by
        rw [hε1]
        field_simp
      have one : ∀ i0 < nb, θ ^ 2 * A / 4 - ε1 * A ≤ pc (j * nb + i0) - Δa (j * nb + i0) →
          θ ^ 2 * A / 8 ≤ ∑ i ∈ Finset.range nb, (pc (j * nb + i) - Δa (j * nb + i)) := by
        intro i0 hi0 h
        have mem := Finset.mem_range.2 hi0
        have θA : 0 ≤ θ ^ 2 * A := mul_nonneg (sq_nonneg _) hA0.le
        rw [← Finset.add_sum_erase _ _ mem]
        have rest := Finset.card_nsmul_le_sum ((Finset.range nb).erase i0)
          (fun i => pc (j * nb + i) - Δa (j * nb + i)) (-(ε1 * A))
          (fun i hi => base i (Finset.mem_of_mem_erase hi))
        rw [Finset.card_erase_of_mem mem, Finset.card_range, nsmul_eq_mul,
          Nat.cast_sub hnb1, Nat.cast_one] at rest
        have e : ((nb : ℝ) - 1) * -(ε1 * A) = -((nb : ℝ) * (ε1 * A)) + ε1 * A := by ring
        rw [e, nbε] at rest
        linarith
      by_cases big : ∃ i0 < nb, θ * W < |Δb (j * nb + i0)|
      · obtain ⟨i0, hi0, h⟩ := big
        refine one i0 hi0 ?_
        have hm := hidx' i0 hi0
        have h1 := low _ hm
        have h2 := Δal _ hm
        have h3 : θ ^ 2 * A / 4 ≤ Δb (j * nb + i0) ^ 2 / (3 * Δa (j * nb + i0)) := by
          rw [le_div_iff₀ (by linarith)]
          have h4 := pow_le_pow_left₀ (mul_pos hθ0 hW0).le h.le 2
          rw [sq_abs, mul_pow, hW2] at h4
          have h5 : 3 * Δa (j * nb + i0) ≤ 4 * l := by linarith [h2.2]
          have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ θ ^ 2 * A / 4 by positivity)
          have e : θ ^ 2 * A / 4 * (4 * l) = θ ^ 2 * (l * A) := by ring
          linarith
        linarith
      simp only [not_exists, not_and, not_lt] at big
      set be0 : ℝ := be (ix (j * nb)) with hbe0
      have stay : ∀ i ≤ nb, |be (ix (j * nb + i)) - be0| ≤ i * (θ * W) := by
        intro i
        induction i with
        | zero =>
          intro _
          rw [add_zero, ← hbe0, sub_self, abs_zero, Nat.cast_zero, zero_mul]
        | succ i ih =>
          intro hi
          have h1 := ih (by omega)
          have h2 := big i (by omega)
          simp only [hΔb] at h2
          have h3 := abs_sub_le (be (ix (j * nb + i + 1))) (be (ix (j * nb + i))) be0
          rw [show j * nb + (i + 1) = j * nb + i + 1 by ring]
          push_cast
          linarith
      set w : ℤ := round (be0 / (δ * W / 2)) with hw
      have hδW2 : 0 < δ * W / 2 := by
        have := mul_pos hδp hW0
        linarith
      have hj0 : j * nb ≤ n := by
        rw [hn]
        exact Nat.mul_le_mul_right _ hj.le
      have bj : |be0| ≤ N * W := by
        rw [hbe0]
        exact hbeN _ (ixle _)
      have wclose : |be0 - w * δ * W / 2| ≤ δ * W / 4 := by
        have e : be0 - w * δ * W / 2 = (be0 / (δ * W / 2) - w) * (δ * W / 2) := by
          have := hδp.ne'
          have := hW0.ne'
          field_simp
        rw [e, abs_mul, abs_of_pos hδW2]
        have := mul_le_mul_of_nonneg_right (abs_sub_round (be0 / (δ * W / 2))) hδW2.le
        rw [← hw] at this
        linarith
      have wmem : w ∈ Finset.Icc (-(Nw : ℤ)) Nw := by
        have h1 : |be0 / (δ * W / 2)| ≤ 2 * N / δ := by
          rw [abs_div, abs_of_pos hδW2, div_le_iff₀ hδW2]
          have e : 2 * (N : ℝ) / δ * (δ * W / 2) = N * W := by
            have := hδp.ne'
            field_simp
          rw [e]
          exact bj
        have h2 : |(w : ℝ)| ≤ Nw := by
          have h3 := abs_sub_round (be0 / (δ * W / 2))
          rw [← hw, abs_sub_comm] at h3
          have h4 := abs_sub_abs_le_abs_sub (w : ℝ) (be0 / (δ * W / 2))
          have h5 := Nat.le_ceil (2 * (N : ℝ) / δ)
          rw [hNw]
          push_cast
          linarith
        have h6 := abs_le.1 h2
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩
      have notF : a ∉ Fb j w := fun h => gG (mem_biUnion (Finset.mem_range.2 hj)
        (mem_biUnion wmem h))
      simp only [hFb, mem_setOf_eq, not_forall, not_not] at notF
      obtain ⟨r, hrm, hpos⟩ := notF
      have hi0 : r * b < nb := by
        rw [hnb, Nat.mul_comm b]
        exact Nat.mul_lt_mul_of_pos_right hrm hb1
      set m : ℕ := j * nb + r * b with hm
      have hmn : m < n := hidx' _ hi0
      refine one (r * b) hi0 ?_
      rw [← hm]
      set c : ℂ := ctr m w with hc
      have h1 := ixle m
      have h2 := ixle (m + 1)
      have a1 := ixal m hmn.le
      have a2 := ixal (m + 1) hmn
      push_cast at a2
      have re1 : (vp (ix m) - c).re = al (ix m) - m * l := by
        simp only [hc, hctr, hal, Complex.sub_re]
      have re2 : (vp (ix (m + 1)) - c).re - l = al (ix (m + 1)) - ((m : ℝ) + 1) * l := by
        simp only [hc, hctr, hal, Complex.sub_re]
        ring
      have im : ∀ i ≤ nb, |(vp (ix (j * nb + i)) - c).im| ≤ δ * W := by
        intro i hi
        have e : (vp (ix (j * nb + i)) - c).im = (be (ix (j * nb + i)) - be0)
            + (be0 - w * δ * W / 2) := by
          simp only [hc, hctr, hbe, Complex.sub_im]
          ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        have h3 := stay i hi
        have h4 : (i : ℝ) * (θ * W) ≤ δ * W / 4 := by
          have h5 : (i : ℝ) ≤ nb := by exact_mod_cast hi
          have := mul_le_mul_of_nonneg_right h5 (mul_pos hθ0 hW0).le
          have e2 : (nb : ℝ) * (θ * W) = δ * W / 4 := by
            rw [hθ]
            field_simp
          linarith
        have := mul_pos hδp hW0
        linarith
      have im1 : |(vp (ix m) - c).im| ≤ δ * √(l * A) := im (r * b) hi0.le
      have im2 : |(vp (ix (m + 1)) - c).im| ≤ δ * √(l * A) := by
        have := im (r * b + 1) hi0
        rwa [show j * nb + (r * b + 1) = m + 1 by rw [hm]; ring] at this
      obtain ⟨rp, hrp, hrplen⟩ := piece m hmn
      have hfin : ∀ z : ℂ, (ω a ∩ closedBall z 1).Finite := by
        intro z
        refine (hω.locallyFinite a (‖z‖ + 1)).subset (inter_subset_inter_right _ fun t ht => ?_)
        have h3 := mem_closedBall.1 ht
        have h4 := dist_triangle t z 0
        rw [dist_zero_right z] at h4
        exact mem_closedBall.2 (by linarith)
      have hsize : 2 * A + 2 * δ * √(l * A) ≤ l := by
        have := mul_le_mul_of_nonneg_right hδ1 hW0.le
        rw [← hW]
        linarith
      have key : μ * (dist (vp (ix m)) (vp (ix (m + 1))) + A / 8) ≤ pathLength rp := by
        refine le_of_pos (V := ω a) (c := c) (L := l) (δ := δ) hμ0.le hA0 hδp l0 (hfin _)
          (hfin _) (inV _ h1) (inV _ h2) (by rw [re1]; exact a1) im1 (by rw [re2]; exact a2) im2
          (fun y z yc ny nz yr yi zr zi m0 hy m0' hz => ?_) hsize
        have occy : AllOcc (ω a) y n1 σo := by
          refine allOcc_sub hAll (D := s + 2 * l + N * W) ?_ ?_
          · have h3 := dist_triangle y c 0
            have h4 : dist c 0 ≤ s + l + N * W := by
              rw [dist_zero_right]
              refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
              have e1 : |c.re| ≤ s := by
                have e2 : c.re = m * l := by simp only [hc, hctr]
                rw [e2, abs_of_nonneg (by positivity), hsl]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn.le) l0.le
              have e3 : |c.im| ≤ l + N * W := by
                have e4 : c.im = w * δ * W / 2 := by simp only [hc, hctr]
                rw [e4]
                have h5 := abs_sub_abs_le_abs_sub (w * δ * W / 2) be0
                rw [abs_sub_comm (w * δ * W / 2)] at h5
                have h6 : δ * W / 4 ≤ l := by
                  have := mul_le_mul_of_nonneg_right hδ1 hW0.le
                  linarith
                linarith
              linarith
            linarith
          · have h7 : (N : ℝ) * W ≤ l := by
              have e : (4 * (N : ℝ) + 4) * W = N * W + (3 * N + 4) * W := by ring
              have : 0 ≤ (3 * (N : ℝ) + 4) * W := by positivity
              linarith
            have h8 : (n1 : ℝ) ≤ (2 * μ + 2) * l + 1 := hn1hi
            have h9 : l ≤ μ * l := le_mul_of_one_le_left l0.le hμ
            have h10 : (10 * μ + 12) * l ≤ 3 * μ * s := by
              have h11 : 22 * (μ * l) ≤ 3 * μ * s := by
                rw [hsl]
                have := mul_le_mul_of_nonneg_left hn30 (mul_nonneg hμ0.le l0.le)
                linarith
              have e : (10 * μ + 12) * l = 10 * (μ * l) + 12 * l := by ring
              linarith
            have h12 := mul_le_mul_of_nonneg_right hμ s0.le
            have e5 : (2 * μ + 2) * l = 2 * (μ * l) + 2 * l := by ring
            have e6 : (10 * μ + 12) * l = 10 * (μ * l) + 12 * l := by ring
            have e7 : 5 * μ * s = 3 * μ * s + 2 * (μ * s) := by ring
            linarith
        have ballsub : closedBall y ρ ⊆ closedBall c ρu := by
          intro t ht
          have e1 := mem_closedBall.1 ht
          have e2 := dist_triangle t y c
          exact mem_closedBall.2 (by linarith)
        have agree : ω a ∩ closedBall y ρ = ω a ∩ closedBall c ρu ∩ closedBall y ρ := by
          rw [inter_assoc, inter_eq_right.2 ballsub]
        have hd' : dist y z ≤ l + 5 * A := by
          have hb : |(z - y).re| ≤ l + 4 * A := by
            have e1 : (z - y).re = ((z - c).re - l) - (y - c).re + l := by
              simp only [Complex.sub_re]; ring
            rw [e1]
            refine (abs_add_le _ _).trans ?_
            have := abs_sub ((z - c).re - l) (y - c).re
            rw [abs_of_pos l0]
            linarith
          have hb2 : |(z - y).im| ≤ 4 * δ * W := by
            have e1 : (z - y).im = (z - c).im - (y - c).im := by
              simp only [Complex.sub_im]; ring
            rw [e1]
            refine (abs_sub _ _).trans ?_
            rw [← hW] at yi zi
            linarith
          have p0' : 0 < l - 4 * A := by linarith
          have e2 : dist y z = √((z - y).re ^ 2 + (z - y).im ^ 2) := by
            rw [dist_comm, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
            congr 1; ring
          rw [e2, sqrt_le_left (by positivity)]
          have q1 := pow_le_pow_left₀ (abs_nonneg _) hb 2
          have q2 := pow_le_pow_left₀ (abs_nonneg _) hb2 2
          rw [sq_abs] at q1 q2
          have q3 : (4 * δ * W) ^ 2 ≤ l * A / 100 := by
            have h3 : 4 * δ * W ≤ W / 10 := by
              have := mul_le_mul_of_nonneg_right hδ1 hW0.le
              linarith
            have h4 := pow_le_pow_left₀ (by positivity) h3 2
            rw [div_pow, hW2] at h4
            exact h4.trans_eq (by norm_num)
          have e3 : (l + 5 * A) ^ 2 = (l + 4 * A) ^ 2 + 2 * (l * A) + 9 * A ^ 2 := by ring
          have : 0 ≤ l * A := by positivity
          nlinarith [sq_nonneg A]
        have hn' : Mc + 2 * σo + dist y z + 3 ≤ n1 := by
          have e : (2 * μ + 2) * l = Mc + 2 * l := by rw [hMc]; ring
          have h1' : 2 * σo + dist y z + 3 ≤ 2 * l := by rw [hσo]; linarith
          linarith
        have h3 := hpos m0 m0' (by rw [← hy]; exact yr) (by rw [← hy, ← hW]; rw [← hW] at yi; exact yi)
          (by rw [← hz]; exact zr) (by rw [← hz, ← hW]; rw [← hW] at zi; exact zi)
        rw [← hy, ← hz] at h3
        have h4 := cut_le_of_agree hE hσo10 le_rfl agree occy hMc0 hn'
        refine h3.trans (h4.trans (csInf_le (cut_bdd hMc0 y z) (mem_insert_of_mem _ ⟨rp, ?_, rfl⟩)))
        rw [ny, nz]
        exact hrp
      rw [hrplen] at key
      have h3 := le_of_mul_le_mul_left key hμ0
      have h4 := dab m hmn
      have h5 := Δal m hmn
      have : 0 ≤ Δb m ^ 2 / (3 * Δa m) := div_nonneg (sq_nonneg _) (by linarith)
      have h6 : θ ^ 2 * A / 4 ≤ A / 8 + ε1 * A := by
        have h7 : θ ≤ 1 / 100 := by
          rw [hθ, div_le_iff₀ (by positivity)]
          linarith
        have h8 := pow_le_pow_left₀ hθ0.le h7 2
        have := mul_le_mul_of_nonneg_right h8 hA0.le
        have : 0 ≤ ε1 * A := by positivity
        linarith
      linarith
    -- the sum
    have total : (K : ℝ) * (θ ^ 2 * A / 8) ≤ ∑ m ∈ Finset.range n, (pc m - Δa m) := by
      rw [hn, sum_range_blocks]
      have := Finset.card_nsmul_le_sum (Finset.range K)
        (fun j => ∑ i ∈ Finset.range nb, (pc (j * nb + i) - Δa (j * nb + i))) (θ ^ 2 * A / 8)
        (fun j hj => block j (Finset.mem_range.1 hj))
      rwa [Finset.card_range, nsmul_eq_mul] at this
    have sumpc : ∀ M' ≤ n, ∑ m ∈ Finset.range M', ∑ t ∈ Finset.Ico (ix m) (ix (m + 1)),
        dist (vp t) (vp (t + 1)) = ∑ t ∈ Finset.Ico 0 (ix M'), dist (vp t) (vp (t + 1)) := by
      intro M'
      induction M' with
      | zero => intro _; simp [ix0]
      | succ M' ih =>
        intro hM'
        rw [Finset.sum_range_succ, ih (by omega)]
        exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) (ixmono M' (by omega))
    have Spc : ∑ m ∈ Finset.range n, pc m = cst E μ (ω a) 0 (s : ℂ) := by
      simp only [hpc]
      rw [← Finset.sum_div, sumpc n le_rfl, ixk, hcst, pathLength_eq_sum 0, ← hlast',
        Finset.range_eq_Ico]
    have Sa : ∑ m ∈ Finset.range n, Δa m = al last - al 0 := by
      have := Finset.sum_range_sub (fun m => al (ix m)) n
      rwa [ixk, ix0] at this
    rw [Finset.sum_sub_distrib, Spc, Sa] at total
    have h1 := abs_le.1 hall
    have h2 := abs_le.1 hal0
    have h3 : 2 * A ≤ gain := by
      have := mul_le_mul_of_nonneg_right hθK hA0.le
      rw [hgain]
      linarith
    have e : (K : ℝ) * (θ ^ 2 * A / 8) = 2 * gain := by rw [hgain]; ring
    linarith [h1.1, h2.2]
  -- so the norm of the deviation is large
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨Cd, -, hdev⟩ := exists_expBound_dev.{u}
  have hb' := hdev Ω P ω hω E hE μ hμ s hs1
  have hint := hb'.integral_abs_le_expNorm
  set X : Ω → ℝ := fun a => tau E μ ω s a - s with hX
  have Xm : Measurable X := (measurable_tau hω hE μ s).sub_const _
  have Xi : Integrable X P := hb'.integrable_self
  have Pg : (1 : ℝ) / 2 ≤ P.real {a | gain ≤ |X a|} := by
    have Gm : MeasurableSet {a | gain ≤ |X a|} :=
      measurableSet_le measurable_const (measurable_norm.comp Xm)
    have h1 : P {a | gain ≤ |X a|}ᶜ ≤ ENNReal.ofReal (1 / 2) := by
      refine le_trans (measure_mono_ae ?_) PBad
      filter_upwards [main] with a ha
      intro h
      by_contra hc'
      exact h (ha hc')
    have h2 : P.real {a | gain ≤ |X a|}ᶜ ≤ 1 / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    rw [probReal_compl_eq_one_sub Gm] at h2
    linarith
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun a => abs_nonneg (X a)) Xi.abs gain
  have h1 : gain * (1 / 2) ≤ expNorm P X :=
    (mul_le_mul_of_nonneg_left Pg hgain0.le).trans (mk.trans hint)
  -- but the norm is at most `Cr n ^ (7 / 10) A`
  have h2 : expNorm P X ≤ Cr * (n : ℝ) ^ (7 / 10 : ℝ) * A := by
    have hnL : 1 ≤ n * L := Nat.mul_pos hn1 hLn1
    have e1 : expNorm P X = q (n * L) := rfl
    have e2 := q_le_Rq (q := q) (α := α) hnL
    rw [← hs] at e2
    have e3 := hrat l s l1 hls
    rw [← hA] at e3
    have e4 : s / l = n := by
      rw [hsl]
      field_simp
    rw [e4] at e3
    rw [e1]
    exact e2.trans e3
  have h3 : K * θ ^ 2 / 32 ≤ Cr * (n : ℝ) ^ (7 / 10 : ℝ) := by
    have h4 := h1.trans h2
    have e : gain * (1 / 2) = K * θ ^ 2 / 32 * A := by rw [hgain]; ring
    rw [e] at h4
    exact le_of_mul_le_mul_right h4 hA0
  -- which is false for many blocks
  have e1 : (n : ℝ) ^ (7 / 10 : ℝ) = (K : ℝ) ^ (7 / 10 : ℝ) * (nb : ℝ) ^ (7 / 10 : ℝ) := by
    rw [hnR, mul_rpow hK0.le hnb0.le]
  have e2 : (K : ℝ) = (K : ℝ) ^ (7 / 10 : ℝ) * (K : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← rpow_add hK0]
    norm_num
  have h4 : (nb : ℝ) ^ (7 / 10 : ℝ) ≤ nb := by
    have := rpow_le_rpow_of_exponent_le hnb1R (show (7 / 10 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have h5 : (K : ℝ) ^ (3 / 10 : ℝ) * δ ^ 2 ≤ 512 * Cr * (nb : ℝ) ^ 3 := by
    have e3 : K * θ ^ 2 / 32 = K * δ ^ 2 / (512 * nb ^ 2) := by
      rw [hθ]
      field_simp
      ring
    have h6 : Cr * (n : ℝ) ^ (7 / 10 : ℝ) ≤ Cr * ((K : ℝ) ^ (7 / 10 : ℝ) * nb) := by
      rw [e1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h4 (rpow_nonneg hK0.le _)) hCr.le
    have h7 := h3.trans h6
    rw [e3, div_le_iff₀ (by positivity)] at h7
    have h8 : (K : ℝ) ^ (7 / 10 : ℝ) * ((K : ℝ) ^ (3 / 10 : ℝ) * δ ^ 2)
        ≤ (K : ℝ) ^ (7 / 10 : ℝ) * (512 * Cr * (nb : ℝ) ^ 3) := by
      rw [← mul_assoc, ← e2]
      exact h7.trans_eq (by ring)
    exact le_of_mul_le_mul_left h8 (rpow_pos_of_pos hK0 _)
  have h9 : (nb : ℝ) ^ 3 ≤ 8 * b ^ 3 * (K : ℝ) ^ (3 / 20 : ℝ) := by
    have h10 := pow_le_pow_left₀ hnb0.le hnbhi 3
    have e3 : ((K : ℝ) ^ (1 / 20 : ℝ)) ^ 3 = (K : ℝ) ^ (3 / 20 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hK0.le]
      norm_num
    rw [mul_pow, e3, mul_pow] at h10
    linarith
  have h11 : (K : ℝ) ^ (3 / 10 : ℝ) = (K : ℝ) ^ (3 / 20 : ℝ) * (K : ℝ) ^ (3 / 20 : ℝ) := by
    rw [← rpow_add hK0]
    norm_num
  have h12 : (K : ℝ) ^ (3 / 20 : ℝ) * δ ^ 2 ≤ 4096 * Cr * b ^ 3 := by
    have h13 := h5.trans (mul_le_mul_of_nonneg_left h9 (by positivity))
    rw [h11] at h13
    refine le_of_mul_le_mul_left ?_ (rpow_pos_of_pos hK0 (3 / 20))
    rw [← mul_assoc]
    exact h13.trans_eq (by ring)
  have h14 := hKbig
  rw [div_lt_iff₀ (by positivity)] at h14
  exact absurd h12 (not_le.2 h14)

end Ch2
end ProximityRoutesKPZ
