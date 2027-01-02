/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.HitGrid
public import FiniteRangeExclusion.Tasep.HitAE

/-!
# Brownian scattering as the limit of grid scattering
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Donsker

theorem tendsto_div_succ (T : ℝ≥0) :
    Tendsto (fun i : ℕ => T / ((i : ℝ≥0) + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (T : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop _
  rw [← NNReal.tendsto_coe]
  simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    NNReal.coe_zero] using h

/-- A uniform bound for scattering, from the exponential martingale of the walk. -/
theorem abs_scatter_le (s : ℝ≥0) {b : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {K H lam : ℝ} (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (n j : ℕ) (hb : ∀ k, j ≤ k → k ≤ j + n → b k ≤ H)
    (hB : ∀ k, j ≤ k → k ≤ j + n → ∀ v ≤ b k, |B k v| ≤ K) (v : ℝ) :
    |scatter s (√2) b B n j v| ≤ K * Real.exp (lam * (H - v)) * Real.exp (lam ^ 2 * s * n) := by
  have base : ∀ (k : ℕ) (w : ℝ), j ≤ k → k ≤ j + n → w ≤ b k → ∀ m : ℕ,
      |B k w| ≤ K * Real.exp (lam * (H - w)) * Real.exp (lam ^ 2 * s * m) := by
    intro k w h1 h2 hw m
    have e1 : 1 ≤ Real.exp (lam * (H - w)) :=
      Real.one_le_exp (mul_nonneg hlam (sub_nonneg.2 (hw.trans (hb k h1 h2))))
    have e2 : 1 ≤ Real.exp (lam ^ 2 * s * m) := Real.one_le_exp (by positivity)
    refine (hB k h1 h2 w hw).trans ?_
    exact (le_mul_of_one_le_right hK e1).trans
      (le_mul_of_one_le_right (mul_nonneg hK (Real.exp_nonneg _)) e2)
  have hpos : ∀ (w : ℝ) (m : ℕ),
      0 ≤ K * Real.exp (lam * (H - w)) * Real.exp (lam ^ 2 * s * m) := fun w m =>
    mul_nonneg (mul_nonneg hK (Real.exp_nonneg _)) (Real.exp_nonneg _)
  suffices key : ∀ (m i : ℕ), j ≤ i → i + m ≤ j + n → ∀ w : ℝ,
      |scatter s (√2) b B m i w|
        ≤ K * Real.exp (lam * (H - w)) * Real.exp (lam ^ 2 * s * m) from
    key n j le_rfl le_rfl v
  intro m
  induction m with
  | zero =>
    intro i h1 h2 w
    change |(Iic (b i)).indicator (B i) w| ≤ _
    by_cases hw : w ∈ Iic (b i)
    · rw [indicator_of_mem hw]
      exact base i w h1 (by omega) hw 0
    · rw [indicator_of_notMem hw, abs_zero]
      exact hpos _ _
  | succ m ih =>
    intro i h1 h2 w
    change |(Iic (b i)).indicator (B i) w
      + (Ioi (b i)).indicator (shift s (√2) (scatter s (√2) b B m (i + 1))) w| ≤ _
    by_cases hw : w ≤ b i
    · rw [indicator_of_mem (mem_Iic.2 hw), indicator_of_notMem (notMem_Ioi.2 hw), add_zero]
      exact base i w h1 (by omega) hw _
    rw [indicator_of_notMem (mt mem_Iic.1 hw), indicator_of_mem (mem_Ioi.2 (not_le.1 hw)),
      zero_add]
    set C : ℝ := K * Real.exp (lam * (H - w)) * Real.exp (lam ^ 2 * s * m) with hC
    have hg := integrable_exp_mul_gaussianReal (μ := 0) (v := s) (-(lam * √2))
    have hstep : ∀ z : ℝ, ‖scatter s (√2) b B m (i + 1) (w + √2 * z)‖
        ≤ C * Real.exp (-(lam * √2) * z) := by
      intro z
      rw [Real.norm_eq_abs]
      refine (ih (i + 1) (by omega) (by omega) _).trans_eq ?_
      have e : Real.exp (lam * (H - (w + √2 * z)))
          = Real.exp (lam * (H - w)) * Real.exp (-(lam * √2) * z) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e, hC]
      ring
    have h3 : |shift s (√2) (scatter s (√2) b B m (i + 1)) w|
        ≤ C * ∫ z, Real.exp (-(lam * √2) * z) ∂(gaussianReal 0 s) := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hg.const_mul C) (ae_of_all _ hstep)
    refine h3.trans_eq ?_
    have h4 : ∫ z, Real.exp (-(lam * √2) * z) ∂(gaussianReal 0 s)
        = Real.exp (lam ^ 2 * s) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := s)) (-(lam * √2))
      unfold mgf at this
      simp only [id_eq] at this
      rw [this, zero_mul, zero_add]
      congr 1
      rw [neg_sq, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    have e : Real.exp (lam ^ 2 * s * ((m + 1 : ℕ) : ℝ))
        = Real.exp (lam ^ 2 * s * m) * Real.exp (lam ^ 2 * s) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h4, hC, e]
    ring

/-- A level is the hitting time `T > 0` only if it is the value at `T`. -/
theorem eq_of_hit_eq {g : ℝ≥0 → ℝ} (hg : Continuous g) {v : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (h : hit g v = T) : v = g T := by
  have hcl : IsClosed {y : ℝ≥0 | v ≤ g y} := isClosed_le continuous_const hg
  have hne : {y : ℝ≥0 | v ≤ g y}.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold hit at h
    rw [hc, image_empty, sInf_empty] at h
    exact ENNReal.top_ne_coe h
  have hmem : v ≤ g T := by
    have h1 := hcl.csInf_mem hne (OrderBot.bddBelow _)
    have e : sInf {y : ℝ≥0 | v ≤ g y} = T := by
      refine ENNReal.coe_injective ?_
      rw [ENNReal.coe_sInf hne, ← h]
      unfold hit
      rw [sInf_image]
    rwa [e] at h1
  refine le_antisymm hmem (not_lt.1 fun hlt => ?_)
  have h1 : ∀ᶠ y in 𝓝[<] T, v < g y :=
    (hg.tendsto T |>.mono_left nhdsWithin_le_nhds).eventually_const_lt hlt
  have : (𝓝[<] T).NeBot := nhdsWithin_Iio_neBot' ⟨0, hT⟩ le_rfl
  obtain ⟨y, hy, hyT⟩ := (h1.and self_mem_nhdsWithin).exists
  have := hit_le hy.le
  rw [h] at this
  exact absurd (ENNReal.coe_le_coe.1 this) (not_le.2 hyT)

section BM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The value of Brownian scattering for one path. -/
noncomputable def hitValue (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (T : ℝ≥0) (w : ℝ≥0 → ℝ)
    (v : ℝ) : ℝ :=
  if hit (fun y => β y - √2 * w y) v < T then
    V (hit (fun y => β y - √2 * w y) v).toNNReal
      (v + √2 * w (hit (fun y => β y - √2 * w y) v).toNNReal)
  else 0

variable (P W) in
/-- Brownian scattering off the barrier `β` up to the time `T`. -/
noncomputable def scatterBM (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (T : ℝ≥0) (v : ℝ) : ℝ :=
  ∫ ω, hitValue β V T (fun y => W y ω) v ∂P

set_option maxHeartbeats 1600000 in
/-- Grid scattering converges to Brownian scattering, for almost every starting point. -/
theorem ae_tendsto_scatter [IsProbabilityMeasure P] (hW : StandardBM P W) {β : ℝ≥0 → ℝ}
    (hβ : Continuous β) {V : ℝ≥0 → ℝ → ℝ} (hV : Continuous (Function.uncurry V)) {K H : ℝ}
    (hK : 0 ≤ K) {s : ℕ → ℝ≥0} (hs : ∀ i, 0 < s i) (hs0 : Tendsto s atTop (𝓝 0))
    {n : ℕ → ℕ} {T : ℝ≥0} (hT0 : 0 < T)
    (hT : Tendsto (fun i => (n i : ℝ≥0) * s i) atTop (𝓝 T))
    (hH : ∀ i k, k ≤ n i → β (k * s i) ≤ H)
    (hVb : ∀ i k, k ≤ n i → ∀ v ≤ β (k * s i), |V (k * s i) v| ≤ K) :
    ∀ᵐ v : ℝ, Tendsto (fun i => scatter (s i) (√2) (fun k => β (k * s i))
        (fun k => V (k * s i)) (n i) 0 v) atTop (𝓝 (scatterBM P W β V T v)) := by
  set g : Ω → ℝ≥0 → ℝ := fun ω y => β y - √2 * W y ω with hg
  have hgc : ∀ ω, Continuous (g ω) := fun ω =>
    hβ.sub (continuous_const.mul (hW.continuous ω))
  have hgm : ∀ y, Measurable fun ω => g ω y := fun y =>
    measurable_const.sub (measurable_const.mul (hW.measurable y))
  have h1 : ∀ᵐ v : ℝ, ∀ᵐ ω ∂P, ContinuousAt (hit (g ω)) v := by
    have h := ae_ae_continuousAt_hit (P := P) hgm hgc
    have mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
    simpa only [neg_neg] using mp
  have h2 : ∀ᵐ v : ℝ, ∀ᵐ ω ∂P, v ≠ g ω T := by
    have hmeas : MeasurableSet {q : Ω × ℝ | q.2 ≠ g q.1 T} :=
      (measurableSet_eq_fun measurable_snd ((hgm T).comp measurable_fst)).compl
    refine (Measure.ae_ae_comm hmeas).1 (ae_of_all _ fun ω => ?_)
    rw [ae_iff]
    have e : {v : ℝ | ¬ v ≠ g ω T} = {g ω T} := by
      ext v
      simp
    rw [e, Real.volume_singleton]
  filter_upwards [h1, h2] with v hv1 hv2
  have hbm : ∀ i, scatter (s i) (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0 v
      = ∫ ω, pathVal (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0 v
          (fun k => W (((k : ℕ) + 1 : ℕ) * s i) ω - W ((k : ℕ) * s i) ω) ∂P := by
    intro i
    -- cut off the values above the barrier, which are never used
    set B' : ℕ → ℝ → ℝ := fun k => if k ≤ n i then (Iic (β (k * s i))).indicator (V (k * s i))
      else 0 with hB'
    have hB'g : ∀ k, ExpGrowth (B' k) := by
      intro k
      have hm : Measurable (V (k * s i)) :=
        (hV.comp (continuous_const.prodMk continuous_id)).measurable
      refine ⟨?_, K, 0, hK, le_rfl, fun w => ?_⟩
      · simp only [hB']
        split_ifs
        · exact hm.indicator measurableSet_Iic
        · exact measurable_const
      simp only [hB', zero_mul, Real.exp_zero, mul_one]
      split_ifs with hk
      swap
      · rwa [Pi.zero_apply, abs_zero]
      by_cases hw : w ∈ Iic (β (k * s i))
      · rw [indicator_of_mem hw]
        exact hVb i k hk w hw
      · rwa [indicator_of_notMem hw, abs_zero]
    have hval : ∀ k ≤ n i, ∀ w ≤ β (k * s i), B' k w = V (k * s i) w := by
      intro k hk w hw
      simp only [hB', if_pos hk]
      exact indicator_of_mem (mem_Iic.2 hw) _
    have hsc : ∀ (m j : ℕ), j + m ≤ n i →
        scatter (s i) (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) m j
          = scatter (s i) (√2) (fun k => β (k * s i)) B' m j := by
      intro m
      induction m with
      | zero =>
        intro j hj
        funext w
        change (Iic _).indicator _ w = (Iic _).indicator _ w
        by_cases hw : w ∈ Iic (β (j * s i))
        · rw [indicator_of_mem hw, indicator_of_mem hw, hval j (by omega) w hw]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]
      | succ m ih =>
        intro j hj
        funext w
        simp only [scatter]
        rw [ih (j + 1) (by omega)]
        congr 1
        by_cases hw : w ∈ Iic (β (j * s i))
        · rw [indicator_of_mem hw, indicator_of_mem hw, hval j (by omega) w hw]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]
    have hpv : ∀ (m j : ℕ), j + m ≤ n i → ∀ (w : ℝ) (z : Fin m → ℝ),
        pathVal (√2) (fun k => β (k * s i)) B' m j w z
          = pathVal (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) m j w z := by
      intro m
      induction m with
      | zero =>
        intro j hj w z
        unfold pathVal
        by_cases hw : w ∈ Iic (β (j * s i))
        · rw [indicator_of_mem hw, indicator_of_mem hw, hval j (by omega) w hw]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]
      | succ m ih =>
        intro j hj w z
        unfold pathVal
        split_ifs with hw
        · exact hval j (by omega) w hw
        · exact ih (j + 1) (by omega) _ _
    rw [hsc (n i) 0 (by omega), scatter_eq_integral_bm (s i) (√2) hW hB'g]
    exact integral_congr_ae (ae_of_all _ fun ω => hpv (n i) 0 (by omega) _ _)
  simp only [hbm]
  unfold scatterBM
  have hbound : ∀ i (ω : Ω), |pathVal (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) (n i) 0 v
      (fun k => W (((k : ℕ) + 1 : ℕ) * s i) ω - W ((k : ℕ) * s i) ω)| ≤ K := by
    intro i ω
    have hx : (fun k : Fin (n i) => W (((k : ℕ) + 1 : ℕ) * s i) ω - W ((k : ℕ) * s i) ω)
        = fun k : Fin (n i) => (fun m : ℕ => W (m * s i) ω) ((k : ℕ) + 1)
          - (fun m : ℕ => W (m * s i) ω) (k : ℕ) := rfl
    have hv : v = v + √2 * (fun m : ℕ => W (m * s i) ω) 0 := by
      simp only [Nat.cast_zero, zero_mul, hW.zero, mul_zero, add_zero]
    classical
    by_cases hex : ∃ k, k ≤ n i ∧ v + √2 * W (k * s i) ω ≤ β (k * s i)
    · have hf := Nat.find_spec hex
      have h := pathVal_of_first (√2) (fun k => β (k * s i)) (fun k => V (k * s i))
        (fun m : ℕ => W (m * s i) ω) v (n i) 0 (Nat.find hex) hf.1
        (by rw [zero_add]; exact hf.2)
        (fun m hm => by
          rw [zero_add]
          exact not_le.1 fun h => Nat.find_min hex hm ⟨by omega, h⟩)
      rw [← hv, ← hx, zero_add] at h
      rw [h]
      exact hVb i _ hf.1 _ hf.2
    · have h := pathVal_of_not (√2) (fun k => β (k * s i)) (fun k => V (k * s i))
        (fun m : ℕ => W (m * s i) ω) v (n i) 0 (fun m hm => by
          rw [zero_add]
          exact not_le.1 fun h => hex ⟨m, hm, h⟩)
      rw [← hv, ← hx] at h
      rw [h, abs_zero]
      exact hK
  refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun i => ?_)
    (integrable_const K) (fun i => ae_of_all _ fun ω => ?_) ?_
  · have m : Measurable fun ω (k : Fin (n i)) =>
        W (((k : ℕ) + 1 : ℕ) * s i) ω - W ((k : ℕ) * s i) ω :=
      measurable_pi_iff.2 fun k => (hW.measurable _).sub (hW.measurable _)
    have hp := measurable_pathVal (√2) (b := fun k => β (k * s i))
      (B := fun k => V (k * s i))
      (fun k => (hV.comp (continuous_const.prodMk continuous_id)).measurable) (n i) 0
    exact (hp.comp (measurable_const.prodMk m)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact hbound i ω
  filter_upwards [hv1, hv2] with ω a1 a2
  exact tendsto_pathVal (hW.continuous ω) (hW.zero ω) hβ hV hs hs0 hT a1
    fun h => a2 (eq_of_hit_eq (hgc ω) hT0 h)

end BM

end FiniteRangeExclusion.Tasep
