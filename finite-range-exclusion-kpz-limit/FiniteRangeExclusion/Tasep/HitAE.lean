/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Hitting
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Continuity of hitting times at almost every level

A hitting time is monotone in the level, so it jumps at countably many levels; by Fubini it is
continuous, for almost every level, for almost every path.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

/-- Continuity of a monotone function, tested on the rationals. -/
theorem continuousAt_iff_iSup_iInf_rat {f : ℝ → ℝ≥0∞} (hf : Monotone f) (v : ℝ) :
    ContinuousAt f v ↔ (⨆ q : ℚ, if (q : ℝ) < v then f q else ⊥)
      = ⨅ q : ℚ, if v < (q : ℝ) then f q else ⊤ := by
  set L := ⨆ q : ℚ, if (q : ℝ) < v then f q else ⊥ with hL
  set R := ⨅ q : ℚ, if v < (q : ℝ) then f q else ⊤ with hR
  have hLv : L ≤ f v := iSup_le fun q => by
    split_ifs with h
    · exact hf h.le
    · exact bot_le
  have hvR : f v ≤ R := le_iInf fun q => by
    split_ifs with h
    · exact hf h.le
    · exact le_top
  have hLq : ∀ q : ℚ, (q : ℝ) < v → f q ≤ L := fun q hq =>
    le_iSup_of_le q (by rw [if_pos hq])
  have hRq : ∀ q : ℚ, v < (q : ℝ) → R ≤ f q := fun q hq =>
    iInf_le_of_le q (by rw [if_pos hq])
  constructor
  · intro hc
    have h1 : f v ≤ L := by
      refine le_of_forall_lt fun b hb => ?_
      have h2 : ∀ᶠ u in 𝓝[<] v, b < f u :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hb
      obtain ⟨u, hu, huv⟩ := (h2.and self_mem_nhdsWithin).exists
      obtain ⟨q, huq, hqv⟩ := exists_rat_btwn (show u < v from huv)
      exact (hu.trans_le (hf huq.le)).trans_le (hLq q hqv)
    have h3 : R ≤ f v := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      have h2 : ∀ᶠ u in 𝓝[>] v, f u < b :=
        (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hb
      obtain ⟨u, hu, huv⟩ := (h2.and self_mem_nhdsWithin).exists
      obtain ⟨q, hvq, hqu⟩ := exists_rat_btwn (show v < u from huv)
      exact ((hRq q hvq).trans (hf hqu.le)).trans hu.le
    rw [le_antisymm hLv h1, le_antisymm h3 hvR]
  · intro h
    have e1 : L = f v := le_antisymm hLv (hvR.trans h.ge)
    have e2 : R = f v := le_antisymm (h.ge.trans hLv) hvR
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rw [← e1, hL] at hb
      obtain ⟨q, hq⟩ := lt_iSup_iff.1 hb
      split_ifs at hq with hqv
      · filter_upwards [Ioi_mem_nhds hqv] with u hu
        exact hq.trans_le (hf (le_of_lt hu))
      · exact absurd hq not_lt_bot
    · rw [← e2, hR] at hb
      obtain ⟨q, hq⟩ := iInf_lt_iff.1 hb
      split_ifs at hq with hqv
      · filter_upwards [Iio_mem_nhds hqv] with u hu
        exact (hf (le_of_lt hu)).trans_lt hq
      · exact absurd hq not_top_lt

/-- The hitting time of a family of continuous paths is measurable in the sample. -/
theorem measurable_hit {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ≥0 → ℝ}
    (hm : ∀ y, Measurable fun ω => g ω y) (hc : ∀ ω, Continuous (g ω)) (v : ℝ) :
    Measurable fun ω => hit (g ω) v := by
  refine measurable_of_Iic fun b => ?_
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift b to ℝ≥0 using hb
  set d : ℕ → ℝ≥0 := fun k => min (denseSeq ℝ≥0 k) b with hd
  have key : (fun ω => hit (g ω) v) ⁻¹' Iic (b : ℝ≥0∞)
      = ⋂ n : ℕ, ({ω | v ≤ g ω b} ∪ ⋃ k, {ω | v - 1 / (n + 1) < g ω (d k)}) := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_union, mem_ofPred_eq, mem_iUnion]
    have hK : IsCompact (Iic b) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    obtain ⟨y0, hy0, hmax⟩ := hK.exists_isMaxOn ⟨b, le_refl b⟩ (hc ω).continuousOn
    have h1 : hit (g ω) v ≤ b ↔ v ≤ g ω y0 := by
      constructor
      · intro h
        by_contra hv
        have hv' : g ω y0 < v := not_le.1 hv
        have h2 : ∀ᶠ y in 𝓝 b, g ω y < v := by
          refine (hc ω).continuousAt.eventually_lt_const ?_
          exact (hmax (le_refl b)).trans_lt hv'
        have h3 : ∀ᶠ y in 𝓝[>] b, g ω y < v := h2.filter_mono nhdsWithin_le_nhds
        obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h3
        have h4 : hit (g ω) v < (u : ℝ≥0∞) ∨ (u : ℝ≥0∞) ≤ hit (g ω) v := lt_or_ge _ _
        rcases h4 with h4 | h4
        · obtain ⟨y, hy, hyu⟩ := hit_lt_iff.1 h4
          have hyu' : y < u := ENNReal.coe_lt_coe.1 hyu
          rcases le_or_gt y b with hyb | hyb
          · exact absurd (hy.trans (hmax hyb)) hv
          · exact absurd hy (not_le.2 (hsub ⟨hyb, hyu'.le⟩))
        · exact absurd (h4.trans h) (not_le.2 (ENNReal.coe_lt_coe.2 hu))
      · intro h
        exact (hit_le h).trans (ENNReal.coe_le_coe.2 hy0)
    rw [h1]
    constructor
    · intro h n
      right
      have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
      have h2 : ∀ᶠ y in 𝓝 y0, v - 1 / (n + 1) < g ω y :=
        (hc ω).continuousAt.eventually_const_lt (by linarith)
      have h3 : ∃ k, v - 1 / (n + 1) < g ω (d k) := by
        have hcont : ContinuousAt (fun y => min y b) y0 :=
          (continuous_id.min continuous_const).continuousAt
        have h4 : ∀ᶠ y in 𝓝 y0, v - 1 / (n + 1) < g ω (min y b) := by
          have h5 : Tendsto (fun y => min y b) (𝓝 y0) (𝓝 y0) := by
            have := hcont.tendsto
            rwa [min_eq_left (mem_Iic.1 hy0)] at this
          exact h5.eventually h2
        obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 h4
        obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open hUo ⟨y0, hyU⟩
        exact ⟨k, hU _ hk⟩
      exact h3
    · intro h
      by_contra hv
      have hv' : g ω y0 < v := not_le.1 hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hv')
      rcases h n with h2 | ⟨k, hk⟩
      · exact absurd (h2.trans (hmax (le_refl b))) hv
      · have : g ω (d k) ≤ g ω y0 := hmax (mem_Iic.2 (min_le_right _ _))
        linarith
  rw [key]
  refine MeasurableSet.iInter fun n => MeasurableSet.union ?_ (MeasurableSet.iUnion fun k => ?_)
  · exact measurableSet_le measurable_const (hm b)
  · exact measurableSet_lt measurable_const (hm _)

/-- **Almost every level is a continuity level of almost every path.** -/
theorem ae_ae_continuousAt_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {g : Ω → ℝ≥0 → ℝ} (hm : ∀ y, Measurable fun ω => g ω y) (hc : ∀ ω, Continuous (g ω)) :
    ∀ᵐ a : ℝ, ∀ᵐ ω ∂P, ContinuousAt (hit (g ω)) (-a) := by
  have hmeas : MeasurableSet {q : Ω × ℝ | ContinuousAt (hit (g q.1)) (-q.2)} := by
    have e : {q : Ω × ℝ | ContinuousAt (hit (g q.1)) (-q.2)}
        = {q : Ω × ℝ | (⨆ r : ℚ, if (r : ℝ) < -q.2 then hit (g q.1) r else ⊥)
          = ⨅ r : ℚ, if -q.2 < (r : ℝ) then hit (g q.1) r else ⊤} := by
      ext q
      exact continuousAt_iff_iSup_iInf_rat (hit_mono _) _
    rw [e]
    refine measurableSet_eq_fun (Measurable.iSup fun r => ?_) (Measurable.iInf fun r => ?_)
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.neg)
        ((measurable_hit hm hc r).comp measurable_fst) measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd.neg measurable_const)
        ((measurable_hit hm hc r).comp measurable_fst) measurable_const
  refine (Measure.ae_ae_comm hmeas).1 (ae_of_all _ fun ω => ?_)
  rw [ae_iff]
  have h := (countable_not_continuousAt_hit (g ω)).preimage (neg_injective (G := ℝ))
  exact h.measure_zero _

end FiniteRangeExclusion.Tasep
