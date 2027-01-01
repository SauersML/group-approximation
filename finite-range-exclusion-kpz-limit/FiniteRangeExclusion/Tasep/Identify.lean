/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import FiniteRangeExclusion.Tasep.DetLimit

/-!
# The limit kernel is the kernel of the KPZ fixed point

For data on `[0, ∞)`, the limit of the TASEP kernel is the expression of Matetski, Quastel and
Remenik in `sKernel`, `hitKernel` and `heatKernel`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal Real

namespace FiniteRangeExclusion.Tasep

open Donsker Airy

theorem airy_eq_S (x : ℝ) : FiniteRangeExclusion.airy x = S 1 0 x := by
  have h1 : 0 < (1 : ℝ) * 1 + 0 := by norm_num
  rw [S_eq zero_le_one (Or.inl one_pos) h1]
  unfold FiniteRangeExclusion.airy lineInt
  congr 2
  rw [← integral_neg_eq_self (integrand 1 0 x 1)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  unfold integrand phase
  dsimp only
  congr 1
  have e : (s : ℂ) + Complex.I = Complex.I * (1 - (s : ℂ) * Complex.I) := by
    linear_combination (s : ℂ) * Complex.I_sq
  have e' : ((1 : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * Complex.I = 1 - (s : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, e']
  generalize (1 : ℂ) - (s : ℂ) * Complex.I = w
  push_cast
  linear_combination (w ^ 3 * (Complex.I ^ 2 - 1) / 3 + (x : ℂ) * w) * Complex.I_sq

/-- `sKernel` is the kernel `S`. -/
theorem sKernel_eq_S {t : ℝ} (ht : 0 < t) (x v u : ℝ) : sKernel t x v u = S t x (u - v) := by
  set κ : ℝ := t ^ (-(1 / 3 : ℝ)) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos ht _
  have h4 : t ^ (-(4 / 3 : ℝ)) = κ ^ 4 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    norm_num
  have h3 : κ ^ 3 * t = 1 := by
    have : κ ^ 3 = t⁻¹ := by
      rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]
      congr 1
      norm_num
    rw [this, inv_mul_cancel₀ ht.ne']
  have htk : t = (κ ^ 3)⁻¹ := eq_inv_of_mul_eq_one_right h3
  set U : ℝ := u - v with hU
  set y : ℝ := κ * U + κ ^ 4 * x ^ 2 with hy
  set c : ℝ := 2 * x ^ 3 / (3 * t ^ 2) + U * x / t with hc
  have hη : 0 < t * (κ - x / t) + x := by
    have : t * (κ - x / t) + x = t * κ := by
      field_simp
      ring
    rw [this]
    exact mul_pos ht hκ0
  have h1 : 0 < (1 : ℝ) * 1 + 0 := by norm_num
  have hline : lineInt t x U (κ - x / t)
      = (κ : ℂ) * (Complex.exp c * lineInt 1 0 y 1) := by
    unfold lineInt
    have hs := Measure.integral_comp_mul_left (integrand t x U (κ - x / t)) κ
    rw [abs_of_pos (inv_pos.2 hκ0), Complex.real_smul, Complex.ofReal_inv] at hs
    have e : ∀ r : ℝ, integrand t x U (κ - x / t) (κ * r)
        = Complex.exp c * integrand 1 0 y 1 r := by
      intro r
      unfold integrand
      rw [← Complex.exp_add]
      congr 1
      unfold phase
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ0.ne'
      have hxt : x / t = x * κ ^ 3 := by
        rw [htk]
        field_simp
      have hc' : c = 2 * x ^ 3 * κ ^ 6 / 3 + U * x * κ ^ 3 := by
        rw [hc, htk]
        field_simp
      rw [hxt, hc', hy]
      conv_lhs => rw [htk]
      push_cast
      field_simp
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul] at hs
    rw [hs, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hκ0.ne'), one_mul]
  have hS : S t x U = κ * (Real.exp c * S 1 0 y) := by
    rw [S_eq ht.le (Or.inl ht) hη, hline, S_eq zero_le_one (Or.inl one_pos) h1,
      Complex.re_ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
    ring
  rw [hS, sKernel, airy_eq_S, h4, ← hκ, mul_assoc]
  have e1 : 2 * x ^ 3 / (3 * t ^ 2) - (v - u) * x / t = c := by
    rw [hc, hU]
    ring
  have e2 : -κ * (v - u) + κ ^ 4 * x ^ 2 = y := by
    rw [hy, hU]
    ring
  rw [e1, e2]

section Hit

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The integrand of `hitKernel` is `limitVal`. -/
theorem limitVal_eq (hW : StandardBM P W) {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ) (x a u : ℝ)
    (ω : Ω × Ω) [Decidable (hitTimes (fun y => -h y) (-a) (fun y => -W y ω.1)).Nonempty] :
    limitVal h (fun σ z => S T (x - σ) (u + z)) a (twoSided (√2) W ω)
      = if (hitTimes (fun y => -h y) (-a) (fun y => -W y ω.1)).Nonempty then
          sKernel T (x - (sInf (hitTimes (fun y => -h y) (-a) (fun y => -W y ω.1)) : ℝ≥0))
            (-a + √2 * -W (sInf (hitTimes (fun y => -h y) (-a) (fun y => -W y ω.1))) ω.1) u
        else 0 := by
  have hb : ∀ σ : ℝ≥0, twoSided (√2) W ω σ = √2 * W σ ω.1 := by
    intro σ
    unfold twoSided
    rw [Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 σ.coe_nonneg), hW.zero, add_zero]
  set A := hitTimes (fun y => -h y) (-a) (fun y => -W y ω.1) with hA
  have hset : {σ : ℝ≥0 | -a ≤ twoSided (√2) W ω σ - h σ} = A := by
    ext σ
    rw [hA]
    unfold hitTimes
    simp only [mem_ofPred_eq, hb]
    constructor <;> intro hh <;> linarith
  have hhit : hit (fun σ : ℝ≥0 => twoSided (√2) W ω σ - h σ) (-a)
      = sInf ((fun y : ℝ≥0 => (y : ℝ≥0∞)) '' A) := by
    unfold hit
    rw [hset]
  unfold limitVal
  rw [hhit]
  by_cases hne : A.Nonempty
  · have e : sInf ((fun y : ℝ≥0 => (y : ℝ≥0∞)) '' A) = ((sInf A : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_sInf hne, sInf_image]
    rw [if_pos hne, e, if_pos ENNReal.coe_lt_top, ENNReal.coe_toReal, sKernel_eq_S hT, hb]
    congr 1
    ring
  · rw [if_neg hne, not_nonempty_iff_eq_empty.1 hne, image_empty, sInf_empty,
      if_neg (lt_irrefl _)]

/-- **The limit kernel of TASEP is the kernel of the KPZ fixed point** for one-sided data. -/
theorem limitKernel_eq [IsProbabilityMeasure P] (hW : StandardBM P W) {T : ℝ} (hT : 0 < T)
    (h : ℝ → ℝ) {k : ℕ} {X : Fin k → ℝ} (hX : StrictAnti X) (x y : Fin k × ℝ) :
    limitKernel P W T h X x y
      = (if -X x.1 < -X y.1 then -heatKernel (-X y.1 - -X x.1) x.2 y.2 else 0)
        + ∫ v, sKernel T (-(-X x.1)) v x.2
            * hitKernel P (fun s ω => -W s ω) (fun z => -h z) T (-X y.1) v y.2 := by
  have hint : ∫ v, sKernel T (-(-X x.1)) v x.2
        * hitKernel P (fun s ω => -W s ω) (fun z => -h z) T (-X y.1) v y.2
      = limitMain P W T h (X x.1) x.2 (X y.1) y.2 := by
    unfold limitMain
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [neg_neg, sKernel_eq_S hT, sub_neg_eq_add]
    congr 1
    unfold hitKernel
    classical
    rw [integral_congr_ae (ae_of_all _ fun ω : Ω × Ω => limitVal_eq hW hT h (-X y.1) a y.2 ω),
      integral_fun_fst, probReal_univ, one_smul]
  rw [hint]
  unfold limitKernel heatKernel
  have hlt : -X x.1 < -X y.1 ↔ x.1 < y.1 := by rw [neg_lt_neg_iff, hX.lt_iff_gt]
  have e : -X y.1 - -X x.1 = X x.1 - X y.1 := by ring
  rw [e]
  by_cases hp : x.1 < y.1
  · rw [if_pos hp, if_pos (hlt.2 hp)]
    ring
  · rw [if_neg hp, if_neg (hlt.not.2 hp)]
    ring

end Hit

end FiniteRangeExclusion.Tasep
