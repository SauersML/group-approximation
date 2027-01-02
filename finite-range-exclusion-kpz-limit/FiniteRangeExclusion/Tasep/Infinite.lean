/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Continuum

/-!
# Brownian scattering up to an infinite time

Bounds for Brownian scattering that are uniform in the time horizon, and the limit as the
horizon goes to infinity.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Donsker

/-- The exponential supermartingale bound for grid scattering. -/
theorem abs_scatter_le_exp (s : ℝ≥0) {b : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {K lam : ℝ} (hK : 0 ≤ K)
    (n j : ℕ) (hB : ∀ k, j ≤ k → k ≤ j + n → ∀ v ≤ b k,
      |B k v| ≤ K * Real.exp (-(lam * v) - lam ^ 2 * s * k)) (v : ℝ) :
    |scatter s (√2) b B n j v| ≤ K * Real.exp (-(lam * v) - lam ^ 2 * s * j) := by
  have hpos : ∀ (w : ℝ) (k : ℕ), 0 ≤ K * Real.exp (-(lam * w) - lam ^ 2 * s * k) :=
    fun w k => mul_nonneg hK (Real.exp_nonneg _)
  suffices key : ∀ (m i : ℕ), j ≤ i → i + m ≤ j + n → ∀ w : ℝ,
      |scatter s (√2) b B m i w| ≤ K * Real.exp (-(lam * w) - lam ^ 2 * s * i) from
    key n j le_rfl le_rfl v
  intro m
  induction m with
  | zero =>
    intro i h1 h2 w
    change |(Iic (b i)).indicator (B i) w| ≤ _
    by_cases hw : w ∈ Iic (b i)
    · rw [indicator_of_mem hw]
      exact hB i h1 (by omega) w hw
    · rw [indicator_of_notMem hw, abs_zero]
      exact hpos _ _
  | succ m ih =>
    intro i h1 h2 w
    change |(Iic (b i)).indicator (B i) w
      + (Ioi (b i)).indicator (shift s (√2) (scatter s (√2) b B m (i + 1))) w| ≤ _
    by_cases hw : w ≤ b i
    · rw [indicator_of_mem (mem_Iic.2 hw), indicator_of_notMem (notMem_Ioi.2 hw), add_zero]
      exact hB i h1 (by omega) w hw
    rw [indicator_of_notMem (mt mem_Iic.1 hw), indicator_of_mem (mem_Ioi.2 (not_le.1 hw)),
      zero_add]
    set C : ℝ := K * Real.exp (-(lam * w) - lam ^ 2 * s * ((i + 1 : ℕ) : ℝ)) with hC
    have hg := integrable_exp_mul_gaussianReal (μ := 0) (v := s) (-(lam * √2))
    have hstep : ∀ z : ℝ, ‖scatter s (√2) b B m (i + 1) (w + √2 * z)‖
        ≤ C * Real.exp (-(lam * √2) * z) := by
      intro z
      rw [Real.norm_eq_abs]
      refine (ih (i + 1) (by omega) (by omega) _).trans_eq ?_
      rw [hC, mul_assoc K, ← Real.exp_add]
      congr 2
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
    rw [h4, hC, mul_assoc K, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- A cubic beats a linear function. -/
theorem linear_sub_cube_le {t c τ : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    c * τ - τ ^ 3 / (3 * t ^ 2) ≤ c * (1 + 3 * t ^ 2 * c) := by
  have h3 : 0 < 3 * t ^ 2 := by positivity
  have h0 : 0 ≤ τ ^ 3 / (3 * t ^ 2) := by positivity
  rcases le_or_gt τ (1 + 3 * t ^ 2 * c) with h | h
  · have := mul_le_mul_of_nonneg_left h hc
    linarith
  · have h1 : 1 ≤ τ := le_trans (le_add_of_nonneg_right (by positivity)) h.le
    have h2 : c * τ ≤ τ ^ 3 / (3 * t ^ 2) := by
      rw [le_div_iff₀ h3]
      have e : c * τ * (3 * t ^ 2) = (3 * t ^ 2 * c) * τ := by ring
      have e2 : τ ^ 3 = (τ * τ) * τ := by ring
      rw [e, e2]
      refine mul_le_mul_of_nonneg_right ?_ hτ
      have : τ ≤ τ * τ := le_mul_of_one_le_left hτ h1
      linarith
    have : 0 ≤ c * (1 + 3 * t ^ 2 * c) := by positivity
    linarith

/-- The value at the hitting time lies below the barrier. -/
theorem le_of_hit_eq {g : ℝ≥0 → ℝ} (hg : Continuous g) {v : ℝ} {T : ℝ≥0}
    (h : hit g v = T) : v ≤ g T := by
  have hcl : IsClosed {y : ℝ≥0 | v ≤ g y} := isClosed_le continuous_const hg
  have hne : {y : ℝ≥0 | v ≤ g y}.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold hit at h
    rw [hc, image_empty, sInf_empty] at h
    exact ENNReal.top_ne_coe h
  have h1 := hcl.csInf_mem hne (OrderBot.bddBelow _)
  have e : sInf {y : ℝ≥0 | v ≤ g y} = T := by
    refine ENNReal.coe_injective ?_
    rw [ENNReal.coe_sInf hne, ← h]
    unfold hit
    rw [sInf_image]
  rwa [e] at h1

section BM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The value of Brownian scattering without a time horizon. -/
noncomputable def hitValueInf (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (w : ℝ≥0 → ℝ) (v : ℝ) : ℝ :=
  if hit (fun y => β y - √2 * w y) v < ⊤ then
    V (hit (fun y => β y - √2 * w y) v).toNNReal
      (v + √2 * w (hit (fun y => β y - √2 * w y) v).toNNReal)
  else 0

variable (P W) in
/-- Brownian scattering off the barrier `β`. -/
noncomputable def scatterInf (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ ω, hitValueInf β V (fun y => W y ω) v ∂P

/-- The hypotheses on a barrier of linear growth and values of cubic decay. -/
structure FarDecay (t : ℝ) (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ) (A C : ℝ) : Prop where
  cont_barrier : Continuous β
  cont_value : Continuous (Function.uncurry V)
  nonneg_slope : 0 ≤ A
  nonneg_const : 0 ≤ C
  barrier_le : ∀ y : ℝ≥0, β y ≤ A * (1 + y)
  value_le : ∀ (y : ℝ≥0) (p : ℝ), p ≤ β y →
    |V y p| ≤ C * Real.exp (-((y : ℝ) ^ 3 / (3 * t ^ 2)))

variable {t A C : ℝ} {β : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ → ℝ}

theorem FarDecay.bounded (h : FarDecay t β V A C) (y : ℝ≥0) (p : ℝ) (hp : p ≤ β y) :
    |V y p| ≤ C := by
  refine (h.value_le y p hp).trans (mul_le_of_le_one_right h.nonneg_const
    (Real.exp_le_one_iff.2 ?_))
  have : 0 ≤ (y : ℝ) ^ 3 / (3 * t ^ 2) := by positivity
  linarith

theorem FarDecay.abs_hitValue_le (h : FarDecay t β V A C) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (T : ℝ≥0) (v : ℝ) : |hitValue β V T w v| ≤ C := by
  unfold hitValue
  split_ifs with hl
  swap
  · rw [abs_zero]
    exact h.nonneg_const
  have hg : Continuous fun y => β y - √2 * w y :=
    h.cont_barrier.sub (continuous_const.mul hw)
  have e := (ENNReal.coe_toNNReal hl.ne_top).symm
  have := le_of_hit_eq hg e
  exact h.bounded _ _ (by linarith)

theorem ae_aestronglyMeasurable_hitValue [IsProbabilityMeasure P] (hW : StandardBM P W)
    (h : FarDecay t β V A C) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ v : ℝ, AEStronglyMeasurable (fun ω => hitValue β V T (fun y => W y ω) v) P := by
  set g : Ω → ℝ≥0 → ℝ := fun ω y => β y - √2 * W y ω with hg
  have hgc : ∀ ω, Continuous (g ω) := fun ω =>
    h.cont_barrier.sub (continuous_const.mul (hW.continuous ω))
  have hgm : ∀ y, Measurable fun ω => g ω y := fun y =>
    measurable_const.sub (measurable_const.mul (hW.measurable y))
  have h1 : ∀ᵐ v : ℝ, ∀ᵐ ω ∂P, ContinuousAt (hit (g ω)) v := by
    have hh := ae_ae_continuousAt_hit (P := P) hgm hgc
    have mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hh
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
  set s : ℕ → ℝ≥0 := fun i => T / (i + 1) with hs
  have hs0 : ∀ i, 0 < s i := fun i => div_pos hT (by positivity)
  have hsz : Tendsto s atTop (𝓝 0) := by
    exact tendsto_div_succ T
  have hn : Tendsto (fun i => ((i + 1 : ℕ) : ℝ≥0) * s i) atTop (𝓝 T) := by
    refine tendsto_const_nhds.congr fun i => ?_
    simp only [hs, Nat.cast_add_one]
    exact (mul_div_cancel₀ T (by positivity)).symm
  filter_upwards [h1, h2] with v hv1 hv2
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun i ω => pathVal (√2) (fun k => β (k * s i)) (fun k => V (k * s i)) (i + 1) 0 v
      (fun k => W (((k : ℕ) + 1 : ℕ) * s i) ω - W ((k : ℕ) * s i) ω)) (fun i => ?_) ?_
  · have m : Measurable fun ω (k : Fin (i + 1)) =>
        W (((k : ℕ) + 1 : ℕ) * s i) ω - W ((k : ℕ) * s i) ω :=
      measurable_pi_iff.2 fun k => (hW.measurable _).sub (hW.measurable _)
    have hp := measurable_pathVal (√2) (b := fun k => β (k * s i))
      (B := fun k => V (k * s i))
      (fun k => (h.cont_value.comp (continuous_const.prodMk continuous_id)).measurable) (i + 1) 0
    exact (hp.comp (measurable_const.prodMk m)).aestronglyMeasurable
  filter_upwards [hv1, hv2] with ω a1 a2
  exact tendsto_pathVal (hW.continuous ω) (hW.zero ω) h.cont_barrier h.cont_value hs0 hsz hn a1
    fun hh => a2 (eq_of_hit_eq (hgc ω) hT hh)

/-- A bound for scattering that depends only on the constants of the decay. -/
theorem exists_uniform_scatterBM_bound [IsProbabilityMeasure P] (hW : StandardBM P W)
    (ht : 0 < t) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ≥0 → ℝ) (V : ℝ≥0 → ℝ → ℝ), FarDecay t β V A C → ∀ T : ℝ≥0, 0 < T →
      ∀ᵐ v : ℝ, |scatterBM P W β V T v| ≤ K * Real.exp (-(lam * v)) := by
  set c : ℝ := lam * A + lam ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set K : ℝ := C * Real.exp (lam * A) * Real.exp (c * (1 + 3 * t ^ 2 * c)) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_nonneg _)
  refine ⟨K, hK0, fun β V h T hT => ?_⟩
  set s : ℕ → ℝ≥0 := fun i => T / (i + 1) with hs
  have hs0 : ∀ i, 0 < s i := fun i => div_pos hT (by positivity)
  have hsz : Tendsto s atTop (𝓝 0) := by
    exact tendsto_div_succ T
  have hns : ∀ i, ((i + 1 : ℕ) : ℝ≥0) * s i = T := by
    intro i
    simp only [hs, Nat.cast_add_one]
    exact mul_div_cancel₀ T (by positivity)
  have hn : Tendsto (fun i => ((i + 1 : ℕ) : ℝ≥0) * s i) atTop (𝓝 T) := by
    simp only [hns]
    exact tendsto_const_nhds
  have hk : ∀ (i k : ℕ), k ≤ i + 1 → (k : ℝ≥0) * s i ≤ T := fun i k hk =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) zero_le).trans_eq (hns i)
  have hH : ∀ (i k : ℕ), k ≤ i + 1 → β (k * s i) ≤ A * (1 + T) := by
    intro i k hki
    refine (h.barrier_le _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hA)
    exact_mod_cast hk i k hki
  filter_upwards [ae_tendsto_scatter hW h.cont_barrier h.cont_value h.nonneg_const hs0 hsz
    (n := fun i => i + 1) hT hn hH (fun i k _ p hp => h.bounded _ p hp)] with v hv
  refine le_of_tendsto' hv.abs fun i => ?_
  have := abs_scatter_le_exp (s i) (b := fun k => β (k * s i)) (B := fun k => V (k * s i))
    (K := K) (lam := lam) hK0 (i + 1) 0 (fun k _ _ p hp => ?_) v
  · simpa only [Nat.cast_zero, mul_zero, sub_zero] using this
  set τ : ℝ := (((k : ℝ≥0) * s i : ℝ≥0) : ℝ) with hτ
  have hτ0 : 0 ≤ τ := NNReal.coe_nonneg _
  have eτ : (s i : ℝ) * k = τ := by
    rw [hτ, NNReal.coe_mul, NNReal.coe_natCast, mul_comm]
  have hp' : p ≤ A * (1 + τ) := hp.trans (h.barrier_le _)
  refine (h.value_le _ p hp).trans ?_
  rw [← hτ, hK, mul_assoc (lam ^ 2), eτ]
  have e : C * Real.exp (lam * A) * Real.exp (c * (1 + 3 * t ^ 2 * c))
        * Real.exp (-(lam * p) - lam ^ 2 * τ)
      = C * Real.exp (lam * A + c * (1 + 3 * t ^ 2 * c) + (-(lam * p) - lam ^ 2 * τ)) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.nonneg_const
  have h1 := linear_sub_cube_le ht hc0 hτ0
  have h2 := mul_le_mul_of_nonneg_left hp' hlam
  have h3 : lam * (A * (1 + τ)) = lam * A + c * τ - lam ^ 2 * τ := by
    rw [hc]
    ring
  linarith

/-- A bound for scattering that does not depend on the time horizon. -/
theorem FarDecay.exists_bound [IsProbabilityMeasure P] (hW : StandardBM P W) (ht : 0 < t)
    (h : FarDecay t β V A C) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ≥0, 0 < T →
      ∀ᵐ v : ℝ, |scatterBM P W β V T v| ≤ K * Real.exp (-(lam * v)) := by
  obtain ⟨K, hK, b⟩ := exists_uniform_scatterBM_bound hW ht h.nonneg_slope h.nonneg_const hlam
  exact ⟨K, hK, b β V h⟩

/-- Scattering up to a horizon converges as the horizon goes to infinity. -/
theorem ae_tendsto_scatterBM [IsProbabilityMeasure P] (hW : StandardBM P W)
    (h : FarDecay t β V A C) {T : ℕ → ℝ≥0} (hT0 : ∀ i, 0 < T i) (hT : Tendsto T atTop atTop) :
    ∀ᵐ v : ℝ, Tendsto (fun i => scatterBM P W β V (T i) v) atTop
      (𝓝 (scatterInf P W β V v)) := by
  have hm : ∀ᵐ v : ℝ, ∀ i,
      AEStronglyMeasurable (fun ω => hitValue β V (T i) (fun y => W y ω) v) P :=
    ae_all_iff.2 fun i => ae_aestronglyMeasurable_hitValue hW h (hT0 i)
  filter_upwards [hm] with v hv
  refine tendsto_integral_of_dominated_convergence (fun _ => C) hv (integrable_const C)
    (fun i => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · rw [Real.norm_eq_abs]
    exact h.abs_hitValue_le (hW.continuous ω) _ _
  unfold hitValue hitValueInf
  set τ := hit (fun y => β y - √2 * W y ω) v with hτ
  by_cases hf : τ < ⊤
  · rw [if_pos hf]
    have e := (ENNReal.coe_toNNReal hf.ne).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually_gt_atTop τ.toNNReal] with i hi
    rw [if_pos]
    rw [e]
    exact ENNReal.coe_lt_coe.2 hi
  · rw [if_neg hf]
    refine tendsto_const_nhds.congr fun i => ?_
    rw [if_neg]
    exact fun hc => hf (hc.trans ENNReal.coe_lt_top)

end BM

end FiniteRangeExclusion.Tasep
