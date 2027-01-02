/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Back from the spread start to the start at height zero

If the start is spread over all heights and one of the factors is a narrow bump in the height at the
origin, then only starts near height `0` count.  There a uniformly continuous function has nearly
the same mean as for the start at height `0`.  The mass of the bump is the same for both rules, and
it is bounded below, so it may be divided out.
-/

@[expose] public section


set_option autoImplicit false

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace FiniteRangeExclusion.Growth.Law

variable {Θ J S : Type} [Fintype J]

/-! ### Products of functions, one for each time -/

lemma continuous_several {f : J → (S → ℝ) → ℝ} (hf : ∀ j, Continuous (f j)) :
    Continuous (several f) := by
  unfold several
  exact continuous_finsetProd _ fun j _ ↦
    (hf j).comp (continuous_pi fun s ↦ continuous_apply (j, s))

lemma hasCompactSupport_several [Fintype S] {f : J → (S → ℝ) → ℝ}
    (hf : ∀ j, HasCompactSupport (f j)) : HasCompactSupport (several f) := by
  choose R hR using fun j ↦ (HasCompactSupport.isCompact (hf j)).isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : J × S → ℝ) (∑ j, |R j|)) fun z hz ↦ ?_
  have hz' : ∃ i, ∑ j, |R j| < |z i| := by
    by_contra hcon
    refine hz (mem_closedBall.2 ((dist_pi_le_iff
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)).2 fun i ↦ ?_))
    rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    exact not_lt.1 fun h ↦ hcon ⟨i, h⟩
  obtain ⟨⟨j, s⟩, h⟩ := hz'
  refine Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_)
  have h1 : dist (z (j, s)) ((0 : S → ℝ) s) ≤ R j :=
    (dist_le_pi_dist (fun s ↦ z (j, s)) 0 s).trans (mem_closedBall.1 (hR j hmem))
  rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h1
  have h2 : |R j| ≤ ∑ j, |R j| :=
    Finset.single_le_sum (f := fun j ↦ |R j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  linarith [le_abs_self (R j)]

/-- The factor for the time `j₀` is multiplied by a function of the height at `s₀`. -/
noncomputable def times [DecidableEq J] (j₀ : J) (s₀ : S) (g : ℝ → ℝ) (f : J → (S → ℝ) → ℝ) :
    J → (S → ℝ) → ℝ :=
  fun j w ↦ (if j = j₀ then g (w s₀) else 1) * f j w

lemma several_times [DecidableEq J] (j₀ : J) (s₀ : S) (g : ℝ → ℝ) (f : J → (S → ℝ) → ℝ)
    (z : J × S → ℝ) : several (times j₀ s₀ g f) z = g (z (j₀, s₀)) * several f z := by
  unfold several times
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ j₀)]

omit [Fintype J] in
lemma times_mem_bumps [Fintype S] [DecidableEq J] (j₀ : J) (s₀ : S) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {f : J → (S → ℝ) → ℝ} (hf : ∀ j, f j ∈ bumps S) (j : J) :
    times j₀ s₀ g f j ∈ bumps S := by
  have h1 : ContDiff ℝ ∞ fun w : S → ℝ ↦ if j = j₀ then g (w s₀) else 1 := by
    by_cases h : j = j₀
    · simp only [if_pos h]
      exact hg.comp (contDiff_apply ℝ ℝ s₀)
    · simp only [if_neg h]
      exact contDiff_const
  exact ⟨h1.mul (hf j).1, HasCompactSupport.mul_left (hf j).2⟩

/-! ### The mean over the spread start -/

lemma integral_spread (ν : Measure ℝ) [SFinite ν] (P : Measure (J × S → ℝ)) [SFinite P]
    [Countable S] {φ : (J × S → ℝ) → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂spread ν P = ∫ q, φ (fun i ↦ q.1 + q.2 i) ∂(ν.prod P) := by
  have hc : Continuous fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i := by fun_prop
  exact integral_map hc.measurable.aemeasurable hφ.aestronglyMeasurable

/-- With a narrow bump in the height number `i₀`, the mean over the spread start is nearly the mass
of the bump times the mean for the start at height `0`. -/
lemma abs_integral_spread_sub_le [Fintype S] (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    (P : Measure (J × S → ℝ)) [IsProbabilityMeasure P] {i₀ : J × S} (h0 : ∀ᵐ z ∂P, z i₀ = 0)
    (χ : ContDiffBump (0 : ℝ)) {φ : (J × S → ℝ) → ℝ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {δ : ℝ}
    (hδ : ∀ (u : ℝ) (z : J × S → ℝ), |u| ≤ χ.rOut → |φ (fun i ↦ u + z i) - φ z| ≤ δ) :
    |∫ z, χ (z i₀) * φ z ∂spread ν P - (∫ u, χ u ∂ν) * ∫ z, φ z ∂P| ≤ δ * ∫ u, χ u ∂ν := by
  have hχ : Integrable χ ν := χ.integrable
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hs hφ
  have hφP : Integrable φ P := hφ.integrable_of_hasCompactSupport hs
  have hshift : Continuous fun (q : ℝ × (J × S → ℝ)) i ↦ q.1 + q.2 i := by fun_prop
  have hc1 : Continuous fun q : ℝ × (J × S → ℝ) ↦ χ q.1 * φ (fun i ↦ q.1 + q.2 i) :=
    (χ.continuous.comp continuous_fst).mul (hφ.comp hshift)
  have I1 : Integrable (fun q : ℝ × (J × S → ℝ) ↦ χ q.1 * φ (fun i ↦ q.1 + q.2 i)) (ν.prod P) := by
    refine Integrable.mono' (hχ.mul_prod (integrable_const (μ := P) C))
      hc1.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_mul_of_nonneg_left (hC _) χ.nonneg
  have I2 : Integrable (fun q : ℝ × (J × S → ℝ) ↦ χ q.1 * φ q.2) (ν.prod P) := hχ.mul_prod hφP
  have e0 : ∀ᵐ q ∂(ν.prod P), q.2 i₀ = 0 := Measure.quasiMeasurePreserving_snd.ae h0
  have e1 : ∫ z, χ (z i₀) * φ z ∂spread ν P =
      ∫ q, χ q.1 * φ (fun i ↦ q.1 + q.2 i) ∂(ν.prod P) := by
    rw [integral_spread ν P (φ := fun z ↦ χ (z i₀) * φ z)
      ((χ.continuous.comp (continuous_apply i₀)).mul hφ)]
    refine integral_congr_ae (e0.mono fun q hq ↦ ?_)
    change χ (q.1 + q.2 i₀) * _ = χ q.1 * _
    rw [hq, add_zero]
  have e2 : (∫ u, χ u ∂ν) * ∫ z, φ z ∂P = ∫ q, χ q.1 * φ q.2 ∂(ν.prod P) :=
    (integral_prod_mul (fun u ↦ χ u) φ).symm
  have e3 : ∫ q : ℝ × (J × S → ℝ), χ q.1 * δ ∂(ν.prod P) = δ * ∫ u, χ u ∂ν := by
    rw [integral_prod_mul (fun u ↦ χ u) (fun _ : J × S → ℝ ↦ δ), integral_const, probReal_univ,
      one_smul, mul_comm]
  rw [e1, e2, ← integral_sub I1 I2, ← e3, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hχ.mul_prod (integrable_const (μ := P) δ))
    (ae_of_all _ fun q ↦ ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg χ.nonneg, Real.norm_eq_abs]
  by_cases hq : |q.1| ≤ χ.rOut
  · exact mul_le_mul_of_nonneg_left (hδ q.1 q.2 hq) χ.nonneg
  · have h1 : χ q.1 = 0 := by
      refine χ.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      exact (not_le.1 hq).le
    rw [h1, zero_mul, zero_mul]

/-- **Start at height `0`.**  If the spread laws agree in the limit on products of smooth functions
with compact support, then so do the laws for the start at height `0`. -/
theorem agree_of_spread [Fintype S] {l : Filter Θ} {ν : Θ → Measure ℝ}
    {P P' : Θ → ProbabilityMeasure (J × S → ℝ)} {j₀ : J} {s₀ : S} (hν : Spreads l ν)
    (h0 : ∀ᶠ T in l, (∀ᵐ z ∂(P T : Measure (J × S → ℝ)), z (j₀, s₀) = 0) ∧
      ∀ᵐ z ∂(P' T : Measure (J × S → ℝ)), z (j₀, s₀) = 0)
    (h : Agree l (bumps S) (fun _ _ ↦ 0)
      (fun T ↦ spread (ν T) (P T : Measure (J × S → ℝ)))
      fun T ↦ spread (ν T) (P' T : Measure (J × S → ℝ))) :
    Agree l (bumps S) (fun _ _ ↦ 0) (fun T ↦ (P T : Measure (J × S → ℝ)))
      fun T ↦ (P' T : Measure (J × S → ℝ)) := by
  classical
  intro f hf
  have hφc : Continuous (several f) := continuous_several fun j ↦ (hf j).1.continuous
  have hφs : HasCompactSupport (several f) := hasCompactSupport_several fun j ↦ (hf j).2
  change (∀ᶠ T in l, Integrable (fun z ↦ several f z - 0) (P T : Measure (J × S → ℝ)) ∧
      Integrable (fun z ↦ several f z - 0) (P' T : Measure (J × S → ℝ))) ∧
    Tendsto (fun T ↦ ∫ z, (several f z - 0) ∂(P T : Measure (J × S → ℝ)) -
      ∫ z, (several f z - 0) ∂(P' T : Measure (J × S → ℝ))) l (𝓝 0)
  simp only [sub_zero]
  refine ⟨Eventually.of_forall fun T ↦ ⟨hφc.integrable_of_hasCompactSupport hφs,
    hφc.integrable_of_hasCompactSupport hφs⟩, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.1
    (HasCompactSupport.uniformContinuous_of_continuous hφs hφc) (ε / 4) (by positivity)
  obtain ⟨χ, hin, hout⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = r / 4 ∧ χ.rOut = r / 2 :=
    ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, rfl, rfl⟩
  have hδ : ∀ (u : ℝ) (z : J × S → ℝ), |u| ≤ χ.rOut →
      |several f (fun i ↦ u + z i) - several f z| ≤ ε / 4 := by
    intro u z hu
    have hd : dist (fun i ↦ u + z i) z ≤ r / 2 := by
      refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
      rw [Real.dist_eq, add_sub_cancel_right, ← hout]
      exact hu
    have := hr' (hd.trans_lt (by linarith))
    rw [Real.dist_eq] at this
    exact this.le
  obtain ⟨b, hb, hbT⟩ := hν.mass (r / 4) (by positivity)
  have hT := (h (times j₀ s₀ χ f) (times_mem_bumps j₀ s₀ χ.contDiff hf)).2
  have hT' : Tendsto (fun T ↦ ∫ z, χ (z (j₀, s₀)) * several f z
        ∂spread (ν T) (P T : Measure (J × S → ℝ)) -
      ∫ z, χ (z (j₀, s₀)) * several f z
        ∂spread (ν T) (P' T : Measure (J × S → ℝ))) l (𝓝 0) := by
    refine hT.congr fun T ↦ ?_
    simp only [several_times, sub_zero]
  filter_upwards [Metric.tendsto_nhds.1 hT' (ε / 4 * b) (by positivity), hbT, hν.finite, h0]
    with T h1 h2 h3 h4
  have k1 := abs_integral_spread_sub_le (ν T) (P T : Measure (J × S → ℝ)) h4.1 χ hφc hφs hδ
  have k2 := abs_integral_spread_sub_le (ν T) (P' T : Measure (J × S → ℝ)) h4.2 χ hφc hφs hδ
  have hc : b ≤ ∫ u, χ u ∂ν T := by
    have h5 := χ.measure_closedBall_le_integral (ν T)
    rw [hin, Real.closedBall_eq_Icc, zero_sub, zero_add] at h5
    exact h2.trans h5
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have h6 : ε * b ≤ ε * ∫ u, χ u ∂ν T := mul_le_mul_of_nonneg_left hc hε.le
  have hpos : 0 < ∫ u, χ u ∂ν T := hb.trans_le hc
  have h7 : 0 < ε * ∫ u, χ u ∂ν T := mul_pos hε hpos
  rw [abs_le] at k1 k2
  rw [abs_lt] at h1 ⊢
  constructor
  · refine lt_of_mul_lt_mul_left ?_ hpos.le
    rw [mul_sub, mul_neg]
    linarith [k1.1, k1.2, k2.1, k2.2, h1.1, h1.2, mul_comm ε (∫ u, χ u ∂ν T)]
  · refine lt_of_mul_lt_mul_left ?_ hpos.le
    rw [mul_sub]
    linarith [k1.1, k1.2, k2.1, k2.2, h1.1, h1.2, mul_comm ε (∫ u, χ u ∂ν T)]

end FiniteRangeExclusion.Growth.Law
