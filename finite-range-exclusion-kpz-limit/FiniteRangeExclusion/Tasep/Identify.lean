/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Bridge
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
    rw [integral_congr_ae (ae_of_all _ fun ω : Ω × Ω => limitVal_eq hW hT h (-X y.1) a y.2 ω)]
    symm
    refine (integral_fun_fst (μ := P) (ν := P) (fun ω : Ω =>
      if (hitTimes (fun z => -h z) (-a) fun y => -W y ω).Nonempty then
        sKernel T (-X y.1 - ↑(sInf (hitTimes (fun z => -h z) (-a) fun y => -W y ω)))
          (-a + √2 * -W (sInf (hitTimes (fun z => -h z) (-a) fun y => -W y ω)) ω) y.2
      else 0)).trans ?_
    rw [probReal_univ, one_smul]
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
