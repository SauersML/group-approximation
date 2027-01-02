/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Full
public import FiniteRangeExclusion.Tasep.Bridge

/-!
# The limit kernel is the extended kernel of the KPZ fixed point
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

open Airy Donsker

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- A Brownian motion has a version with all paths continuous and started at `0` that agrees with it
for almost every path. -/
theorem exists_standardBM_version [IsProbabilityMeasure P] (hW : IsBrownianReal W P) :
    ∃ B : ℝ≥0 → Ω → ℝ, StandardBM P B ∧ ∀ᵐ ω ∂P, ∀ t, B t ω = W t ω := by
  classical
  have am : ∀ t, AEMeasurable (W t) P := fun t =>
    (hW.toIsPreBrownianReal.hasLaw {t}).aemeasurable.eval ⟨t, Finset.mem_singleton_self t⟩
  set X : ℝ≥0 → Ω → ℝ := fun t => (am t).mk (W t) with hX
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have good : ∀ᵐ ω ∂P, Continuous (W · ω) ∧ W 0 ω = 0 ∧ ∀ n, X (q n) ω = W (q n) ω := by
    refine hW.cont.and (hW.toIsPreBrownianReal.eval_zero_ae_eq_zero.and ?_)
    exact ae_all_iff.2 fun n => (am (q n)).ae_eq_mk.symm
  set bad := toMeasurable P
    {ω | ¬ (Continuous (W · ω) ∧ W 0 ω = 0 ∧ ∀ n, X (q n) ω = W (q n) ω)} with hbad
  have bad0 : P bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 good
  have ok : ∀ ω ∉ bad, Continuous (W · ω) ∧ W 0 ω = 0 ∧ ∀ n, X (q n) ω = W (q n) ω := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  set B : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ bad then 0 else W t ω with hB
  have eq : ∀ᵐ ω ∂P, ∀ t, B t ω = W t ω := by
    have : ∀ᵐ ω ∂P, ω ∉ bad := measure_eq_zero_iff_ae_notMem.1 bad0
    filter_upwards [this] with ω hω t
    simp only [hB, if_neg hω]
  refine ⟨B, ⟨?_, fun ω => ?_, fun ω => ?_, fun t => ?_⟩, eq⟩
  · exact hW.toIsPreBrownianReal.congr fun t => eq.mono fun ω h => (h t).symm
  · simp only [hB]
    split_ifs with h
    · exact continuous_const
    · exact (ok ω h).1
  · simp only [hB]
    split_ifs with h
    · rfl
    · exact (ok ω h).2.1
  have hmem : t ∈ closure (range q) := by
    rw [hq.closure_range]
    exact mem_univ t
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff_seq_limit.1 hmem
  choose n hn using hy
  have hm : ∀ k, Measurable (badᶜ.indicator (X (q (n k)))) := fun k =>
    (am (q (n k))).measurable_mk.indicator (measurableSet_toMeasurable _ _).compl
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases h : ω ∈ bad
  · have e : ∀ k, badᶜ.indicator (X (q (n k))) ω = B t ω := by
      intro k
      rw [indicator_of_notMem (notMem_compl_iff.2 h)]
      simp only [hB, if_pos h]
    simp only [e]
    exact tendsto_const_nhds
  have e : ∀ k, badᶜ.indicator (X (q (n k))) ω = W (y k) ω := by
    intro k
    rw [indicator_of_mem (mem_compl h), (ok ω h).2.2, hn]
  have e' : B t ω = W t ω := by simp only [hB, if_neg h]
  simp only [e, e']
  exact ((ok ω h).1.tendsto t).comp hyt

/-- The kernel of Brownian scattering is the scattering of `Challenge`. -/
theorem hitKernel_eq_scatterInf {B : ℝ≥0 → Ω → ℝ} (eq : ∀ᵐ ω ∂P, ∀ t, B t ω = W t ω)
    {h : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (x v u : ℝ) :
    hitKernel P W h t x v u
      = scatterInf P B (fun y => h y) (fun y p => S t (x - y) (u - p)) v := by
  unfold hitKernel scatterInf
  refine integral_congr_ae ?_
  filter_upwards [eq] with ω hω
  have ew : (fun y => B y ω) = fun y => W y ω := funext hω
  rw [ew]
  unfold hitValueInf
  have es : hitTimes h v (fun y => W y ω) = {y : ℝ≥0 | v ≤ h y - √2 * W y ω} := by
    ext y
    unfold hitTimes
    simp only [mem_setOf_eq]
    constructor <;> intro hy <;> linarith
  rw [es]
  set A : Set ℝ≥0 := {y : ℝ≥0 | v ≤ h y - √2 * W y ω} with hA
  have eh : hit (fun y : ℝ≥0 => h y - √2 * W y ω) v
      = sInf ((fun y : ℝ≥0 => (y : ℝ≥0∞)) '' A) := rfl
  rw [eh]
  rcases A.eq_empty_or_nonempty with he | hne
  · rw [he, image_empty, sInf_empty (α := ℝ≥0∞),
      if_neg Set.not_nonempty_empty, if_neg (lt_irrefl _)]
  have ei : sInf ((fun y : ℝ≥0 => (y : ℝ≥0∞)) '' A) = ((sInf A : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_sInf hne, sInf_image]
  rw [ei, if_pos hne, if_pos ENNReal.coe_lt_top, ENNReal.toNNReal_coe, sKernel_eq_S ht]

/-- **The extended kernel is the limit of the one sided kernels of the shifted data.** -/
theorem tendsto_extKernel [IsProbabilityMeasure P] (hW : IsBrownianReal W P) {t : ℝ} (ht : 0 < t)
    (x x' u u' : ℝ) {h : ℝ → ℝ} (hh : Continuous h) (hg : LinearGrowth h) :
    ∃ B : ℝ≥0 → Ω → ℝ, StandardBM P B ∧
      ∀ L R : ℕ → ℝ≥0, (∀ i, 0 < L i) → (∀ i, 0 < R i) → Tendsto L atTop atTop →
        Tendsto R atTop atTop →
        Tendsto (fun i => (if x < x' then -heatKernel (x' - x) u u' else 0)
          + ∫ v, S t (-x - L i) (u - v)
              * scatterBM P B (fun y => h ((y : ℝ) - L i))
                  (fun y p => S t (x' - ((y : ℝ) - L i)) (u' - p)) (L i + R i) v) atTop
          (𝓝 (extKernel P W h t x u x' u')) := by
  obtain ⟨B, hB, eq⟩ := exists_standardBM_version hW
  refine ⟨B, hB, fun L R hL0 hR0 hL hR => ?_⟩
  obtain ⟨A, hA⟩ := hg
  have key := tendsto_integral_twoSided hB ht x x' u u' hh hA hL0 hR0 hL hR
  unfold extKernel
  refine tendsto_const_nhds.add ?_
  have e : (∫ v, (hitKernel P W (fun y => h (-y)) t (-x) v u * sKernel t x' v u' +
      sKernel t (-x) v u * hitKernel P W h t x' v u' -
      hitKernel P W (fun y => h (-y)) t (-x) v u * hitKernel P W h t x' v u'))
      = ∫ w, (scatterInf P B (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
              * S t x' (u' - w)
          + S t (-x) (u - w)
              * scatterInf P B (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w
          - scatterInf P B (fun y => h (-(y : ℝ))) (fun y p => S t (-x - y) (u - p)) w
            * scatterInf P B (fun y => h y) (fun y p => S t (x' - y) (u' - p)) w) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [hitKernel_eq_scatterInf eq ht, sKernel_eq_S ht]
  rw [e]
  exact key

end FiniteRangeExclusion.Tasep
