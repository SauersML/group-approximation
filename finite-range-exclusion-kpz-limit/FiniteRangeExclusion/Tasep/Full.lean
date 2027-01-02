/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Splice
public import FiniteRangeExclusion.Tasep.Infinite

/-!
# The two sided kernel with barriers on the whole line
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Airy Donsker

/-- The Airy values along a barrier of linear growth decay. -/
theorem decays_S {t : ℝ} (ht : 0 < t) (x u : ℝ) {β : ℝ≥0 → ℝ} (hβ : Continuous β) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ y : ℝ≥0, |β y| ≤ A * (1 + y)) :
    ∃ C : ℝ, Decays t β (fun y p => S t (x - y) (u - p)) A C := by
  obtain ⟨C, hC, b⟩ := exists_abs_S_le_cubic ht x (A := |u| + A) (by positivity)
  refine ⟨C, hβ, ?_, hA0, hC, fun y => (le_abs_self _).trans (hA y), fun y p hp => ?_⟩
  · have := continuous_airyValue ht x u 0
    simpa only [sub_zero] using this
  refine b y _ y.coe_nonneg ?_
  have h1 : p ≤ A * (1 + y) := hp.trans ((le_abs_self _).trans (hA y))
  have h2 := neg_abs_le u
  have h3 : 0 ≤ |u| * (y : ℝ) := mul_nonneg (abs_nonneg u) y.coe_nonneg
  have h4 : (|u| + A) * (1 + (y : ℝ)) = |u| + |u| * y + A * (1 + y) := by ring
  linarith

section BM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  {t A C : ℝ} {β : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ → ℝ}

/-- Starting below the barrier, the walk is stopped at once. -/
theorem scatterBM_of_le [IsProbabilityMeasure P] (hW : StandardBM P W)
    (hβ : Continuous β) {T : ℝ≥0} (hT : 0 < T) {v : ℝ} (hv : v ≤ β 0) :
    scatterBM P W β V T v = V 0 v := by
  have e : ∀ ω, hitValue β V T (fun y => W y ω) v = V 0 v := by
    intro ω
    have h0 : hit (fun y => β y - √2 * W y ω) v = ((0 : ℝ≥0) : ℝ≥0∞) := by
      refine le_antisymm (hit_le ?_) (by simp)
      rw [hW.zero, mul_zero, sub_zero]
      exact hv
    unfold hitValue
    rw [h0, if_pos (ENNReal.coe_lt_coe.2 hT)]
    simp only [ENNReal.toNNReal_coe, hW.zero, mul_zero, add_zero]
  unfold scatterBM
  simp only [e]
  rw [integral_const, probReal_univ, one_smul]

theorem Decays.aestronglyMeasurable_scatterBM [IsProbabilityMeasure P] (hW : StandardBM P W)
    (h : Decays t β V A C) {T : ℝ≥0} (hT : 0 < T) :
    AEStronglyMeasurable (scatterBM P W β V T) volume := by
  set s : ℕ → ℝ≥0 := fun i => T / (i + 1) with hs
  have hs0 : ∀ i, 0 < s i := fun i => div_pos hT (by positivity)
  have hsz : Tendsto s atTop (𝓝 0) := by
    have hh : Tendsto (fun i : ℕ => (i : ℝ≥0) + 1) atTop atTop :=
      tendsto_atTop_mono (fun i => le_self_add) tendsto_natCast_atTop_atTop
    exact Tendsto.const_div_atTop hh T
  have hns : ∀ i, ((i + 1 : ℕ) : ℝ≥0) * s i = T := by
    intro i
    simp only [hs, Nat.cast_add_one]
    exact mul_div_cancel₀ T (by positivity)
  have hn : Tendsto (fun i => ((i + 1 : ℕ) : ℝ≥0) * s i) atTop (𝓝 T) := by
    simp only [hns]
    exact tendsto_const_nhds
  have hk : ∀ i k, k ≤ i + 1 → (k : ℝ≥0) * s i ≤ T := fun i k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) zero_le).trans_eq (hns i)
  have hH : ∀ i k, k ≤ i + 1 → β (k * s i) ≤ A * (1 + T) := by
    intro i k hki
    refine (h.barrier_le _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      h.nonneg_slope)
    exact_mod_cast hk i k hki
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun i => scatter (s i) (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) (i + 1) 0)
    (fun i => (measurable_scatter (s i) (√2) (fun k => (h.cont_value.comp
      (continuous_const.prodMk continuous_id)).measurable) _ _).aestronglyMeasurable) ?_
  exact ae_tendsto_scatter hW h.cont_barrier h.cont_value h.nonneg_const hs0 hsz
    (n := fun i => i + 1) hT hn hH (fun i k _ p hp => h.bounded _ p hp)

/-- **The limit of the two sided kernel.** -/
theorem tendsto_integral_twoSided [IsProbabilityMeasure P] (hW : StandardBM P W) (ht : 0 < t)
    (x x' u u' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) (hA : ∀ y, |h y| ≤ A * (1 + |y|))
    {L R : ℕ → ℝ≥0} (hL0 : ∀ i, 0 < L i) (hR0 : ∀ i, 0 < R i) (hL : Tendsto L atTop atTop)
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun i => ∫ v, S t (-x - L i) (u - v)
        * scatterBM P W (fun y => h ((y : ℝ) - L i))
            (fun y p => S t (x' - ((y : ℝ) - L i)) (u' - p)) (L i + R i) v) atTop
      (𝓝 (∫ w, (scatterInf P W (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
              * S t x' (u' - w)
          + S t (-x) (u - w)
              * scatterInf P W (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w
          - scatterInf P W (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
            * scatterInf P W (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w))) := by
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  have e := fun i => integral_mul_scatterBM hW ht x x' u u' hh hA (hL0 i) (hR0 i)
  simp only [e]
  set βm : ℝ≥0 → ℝ := fun y => h (-(y : ℝ)) with hβm
  set βp : ℝ≥0 → ℝ := fun y => h y with hβp
  set Vm : ℝ≥0 → ℝ → ℝ := fun y p => S t (-x - y) (u - p) with hVm
  set Vp : ℝ≥0 → ℝ → ℝ := fun y p => S t (x' - y) (u' - p) with hVp
  obtain ⟨Cm, dm⟩ : ∃ C, Decays t βm Vm A C := by
    refine decays_S ht (-x) u (hh.comp NNReal.continuous_coe.neg) hA0 fun y => ?_
    have := hA (-(y : ℝ))
    rwa [abs_neg, NNReal.abs_eq] at this
  obtain ⟨Cp, dp⟩ : ∃ C, Decays t βp Vp A C := by
    refine decays_S ht x' u' (hh.comp NNReal.continuous_coe) hA0 fun y => ?_
    have := hA (y : ℝ)
    rwa [NNReal.abs_eq] at this
  set Aw : ℝ → ℝ := fun w => S t (-x) (u - w) with hAw
  set Bw : ℝ → ℝ := fun w => S t x' (u' - w) with hBw
  have hAs : LeftSmall Aw := leftSmall_S ht _ _
  have hBs : LeftSmall Bw := leftSmall_S ht _ _
  obtain ⟨lA, hlA0, hlA⟩ := hAs.exists_integrable_mul_exp
  obtain ⟨lB, _, hlB⟩ := hBs.exists_integrable_mul_exp
  set l : ℝ := max lA lB + 1 with hl
  have hl0 : 0 < l := by
    have := le_max_left lA lB
    linarith
  obtain ⟨Km, hKm, bm⟩ := dm.exists_bound hW ht hl0.le
  obtain ⟨Kp, hKp, bp⟩ := dp.exists_bound hW ht hl0.le
  set c : ℝ := max Km Kp with hc
  have hc0 : 0 ≤ c := hKm.trans (le_max_left _ _)
  set D : ℝ → ℝ := fun w => |(Iic (h 0)).indicator Aw w * Bw w|
    + c * (|Bw w| * Real.exp (-(l * w))) + c * (|Aw w| * Real.exp (-(l * w)))
    + c * c * (Ioi (h 0)).indicator (fun w => Real.exp (-(2 * l) * w)) w with hD
  have hDi : Integrable D := by
    have i1 : Integrable fun w => |(Iic (h 0)).indicator Aw w * Bw w| :=
      ((hAs.indicator_Iic (h 0)).integrable_mul hBs.toExpGrowth).abs
    have i2 : Integrable fun w => c * (|Bw w| * Real.exp (-(l * w))) :=
      (hlB l (by linarith [le_max_right lA lB])).const_mul c
    have i3 : Integrable fun w => c * (|Aw w| * Real.exp (-(l * w))) :=
      (hlA l (by linarith [le_max_left lA lB])).const_mul c
    have i4 : Integrable fun w => c * c
        * (Ioi (h 0)).indicator (fun w => Real.exp (-(2 * l) * w)) w :=
      ((exp_neg_integrableOn_Ioi (h 0) (by linarith : 0 < 2 * l)).integrable_indicator
        measurableSet_Ioi).const_mul (c * c)
    exact ((i1.add i2).add i3).add i4
  have bm' : ∀ᵐ w : ℝ, ∀ i, |scatterBM P W βm Vm (L i) w| ≤ c * Real.exp (-(l * w)) :=
    ae_all_iff.2 fun i => (bm _ (hL0 i)).mono fun w hw =>
      hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  have bp' : ∀ᵐ w : ℝ, ∀ i, |scatterBM P W βp Vp (R i) w| ≤ c * Real.exp (-(l * w)) :=
    ae_all_iff.2 fun i => (bp _ (hR0 i)).mono fun w hw =>
      hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  refine tendsto_integral_of_dominated_convergence D (fun i => ?_) hDi (fun i => ?_) ?_
  · have m1 := dm.aestronglyMeasurable_scatterBM hW (hL0 i)
    have m2 := dp.aestronglyMeasurable_scatterBM hW (hR0 i)
    exact ((m1.mul hBs.measurable.aestronglyMeasurable).add
      (hAs.measurable.aestronglyMeasurable.mul m2)).sub (m1.mul m2)
  · filter_upwards [bm', bp'] with w hm hp
    have p1 : 0 ≤ |(Iic (h 0)).indicator Aw w * Bw w| := abs_nonneg _
    have p2 : 0 ≤ c * (|Bw w| * Real.exp (-(l * w))) := by positivity
    have p3 : 0 ≤ c * (|Aw w| * Real.exp (-(l * w))) := by positivity
    have p4 : 0 ≤ c * c * (Ioi (h 0)).indicator (fun w => Real.exp (-(2 * l) * w)) w :=
      mul_nonneg (mul_nonneg hc0 hc0) (indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)
    rw [Real.norm_eq_abs, hD]
    dsimp only
    rcases le_or_gt w (h 0) with hw | hw
    · have e1 : scatterBM P W βm Vm (L i) w = Aw w := by
        have h0 : βm 0 = h 0 := by simp [hβm]
        rw [scatterBM_of_le hW dm.cont_barrier (hL0 i) (by rw [h0]; exact hw)]
        simp [hVm, hAw]
      have e2 : scatterBM P W βp Vp (R i) w = Bw w := by
        have h0 : βp 0 = h 0 := by simp [hβp]
        rw [scatterBM_of_le hW dp.cont_barrier (hR0 i) (by rw [h0]; exact hw)]
        simp [hVp, hBw]
      have e3 : Aw w * Bw w + Aw w * Bw w - Aw w * Bw w = Aw w * Bw w := by ring
      rw [indicator_of_mem (mem_Iic.2 hw)] at p1 ⊢
      change |scatterBM P W βm Vm (L i) w * Bw w + Aw w * scatterBM P W βp Vp (R i) w
        - scatterBM P W βm Vm (L i) w * scatterBM P W βp Vp (R i) w| ≤ _
      rw [e1, e2, e3]
      linarith
    · have e4 : Real.exp (-(l * w)) * Real.exp (-(l * w)) = Real.exp (-(2 * l) * w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have q1 : |scatterBM P W βm Vm (L i) w * Bw w| ≤ c * (|Bw w| * Real.exp (-(l * w))) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)).trans_eq ?_
        ring
      have q2 : |Aw w * scatterBM P W βp Vp (R i) w| ≤ c * (|Aw w| * Real.exp (-(l * w))) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)).trans_eq ?_
        ring
      have q3 : |scatterBM P W βm Vm (L i) w * scatterBM P W βp Vp (R i) w|
          ≤ c * c * Real.exp (-(2 * l) * w) := by
        rw [abs_mul, ← e4]
        refine (mul_le_mul (hm i) (hp i) (abs_nonneg _)
          ((abs_nonneg _).trans (hm i))).trans_eq ?_
        ring
      rw [indicator_of_mem (mem_Ioi.2 hw)]
      change |scatterBM P W βm Vm (L i) w * Bw w + Aw w * scatterBM P W βp Vp (R i) w
        - scatterBM P W βm Vm (L i) w * scatterBM P W βp Vp (R i) w| ≤ _
      refine (abs_sub _ _).trans ?_
      have := abs_add_le (scatterBM P W βm Vm (L i) w * Bw w)
        (Aw w * scatterBM P W βp Vp (R i) w)
      linarith
  · filter_upwards [ae_tendsto_scatterBM hW dm hL0 hL, ae_tendsto_scatterBM hW dp hR0 hR]
      with w h1 h2
    exact ((h1.mul_const _).add (h2.const_mul _)).sub (h1.mul h2)

end BM

end FiniteRangeExclusion.Tasep
