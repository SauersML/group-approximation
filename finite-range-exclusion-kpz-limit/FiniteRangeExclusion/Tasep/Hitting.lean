/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.Real.Cardinality

/-!
# Hitting times are continuous for almost every level

`hit g v` is the first `y ≥ 0` with `v ≤ g y`. It is monotone in `v`, so it has countably many
jumps, and at every other level it is stable under locally uniform changes of `g`. This replaces
the strong Markov property: the kernel integrates over the level.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology NNReal ENNReal

namespace FiniteRangeExclusion.Tasep

/-- The first time at which `g` is at or above the level `v`; `⊤` if never. -/
noncomputable def hit (g : ℝ≥0 → ℝ) (v : ℝ) : ℝ≥0∞ :=
  sInf ((fun y : ℝ≥0 => (y : ℝ≥0∞)) '' {y | v ≤ g y})

theorem hit_le {g : ℝ≥0 → ℝ} {v : ℝ} {y : ℝ≥0} (h : v ≤ g y) : hit g v ≤ y :=
  sInf_le ⟨y, h, rfl⟩

theorem hit_lt_iff {g : ℝ≥0 → ℝ} {v : ℝ} {b : ℝ≥0∞} :
    hit g v < b ↔ ∃ y : ℝ≥0, v ≤ g y ∧ (y : ℝ≥0∞) < b := by
  unfold hit
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hb⟩
    exact ⟨y, hy, hb⟩
  · rintro ⟨y, hy, hb⟩
    exact ⟨_, ⟨y, hy, rfl⟩, hb⟩

theorem hit_mono (g : ℝ≥0 → ℝ) : Monotone (hit g) := fun _ _ h =>
  sInf_le_sInf (image_mono fun _ hy => h.trans hy)

/-- At a level where `hit` is continuous it depends continuously on the function and level. -/
theorem tendsto_hit {ι : Type*} {l : Filter ι} {g : ℝ≥0 → ℝ} {gn : ι → ℝ≥0 → ℝ} {v : ℝ}
    {vn : ι → ℝ} (hg : ∀ b : ℝ≥0, TendstoUniformlyOn gn g l (Iic b)) (hv : Tendsto vn l (𝓝 v))
    (hc : ContinuousAt (hit g) v) (hcont : Continuous g) :
    Tendsto (fun i => hit (gn i) (vn i)) l (𝓝 (hit g v)) := by
  have hpt : ∀ y, Tendsto (fun i => gn i y) l (𝓝 (g y)) := fun y =>
    (hg y).tendsto_at (le_refl y)
  rw [tendsto_order]
  constructor
  · intro b hb
    have h1 : ∀ᶠ v' in 𝓝[<] v, b < hit g v' :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hb
    obtain ⟨v', hv', hvv⟩ := (h1.and self_mem_nhdsWithin).exists
    replace hvv : v' < v := hvv
    obtain ⟨c, hbc, hcv⟩ := exists_between hv'
    lift c to ℝ≥0 using (hcv.trans_le le_top).ne
    have hlt : ∀ y ∈ Iic c, g y < v' := by
      intro y hy
      by_contra h
      exact absurd ((hit_le (not_lt.1 h)).trans (ENNReal.coe_le_coe.2 hy)) (not_le.2 hcv)
    have hne : (Iic c).Nonempty := ⟨0, Set.mem_Iic.2 bot_le⟩
    have hK : IsCompact (Iic c) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    obtain ⟨y0, hy0, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    set e : ℝ := (v' - g y0) / 2 with he
    have he0 : 0 < e := by
      have := hlt y0 hy0
      rw [he]
      linarith
    have h2 := Metric.tendstoUniformlyOn_iff.1 (hg c) e he0
    have h3 : ∀ᶠ i in l, (v + v') / 2 < vn i := hv.eventually_const_lt (by linarith)
    have h4 : ∀ᶠ i in l, v' - e < vn i := hv.eventually_const_lt (by linarith)
    filter_upwards [h2, h4] with i hi hvi
    refine hbc.trans_le (not_lt.1 fun h => ?_)
    obtain ⟨y, hy, hyc⟩ := hit_lt_iff.1 h
    have hyc' : y ∈ Iic c := (ENNReal.coe_lt_coe.1 hyc).le
    have h5 := hi y hyc'
    rw [Real.dist_eq, abs_lt] at h5
    have h6 : g y ≤ g y0 := hmax hyc'
    have h7 : g y0 = v' - 2 * e := by
      rw [he]
      ring
    linarith
  · intro b hb
    have h1 : ∀ᶠ v' in 𝓝[>] v, hit g v' < b :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hb
    obtain ⟨v', hv', hvv⟩ := (h1.and self_mem_nhdsWithin).exists
    replace hvv : v < v' := hvv
    obtain ⟨y, hy, hyb⟩ := hit_lt_iff.1 hv'
    have h2 : ∀ᶠ i in l, vn i ≤ gn i y := by
      have := (hpt y).sub hv
      have h3 : 0 < g y - v := by linarith
      filter_upwards [this.eventually_const_lt h3] with i hi
      linarith
    exact h2.mono fun i hi => (hit_le hi).trans_lt hyb

/-- The first time on the grid `S` at which `g` is above the level `v`. -/
noncomputable def hitOn (S : Set ℝ≥0) (g : ℝ≥0 → ℝ) (v : ℝ) : ℝ≥0∞ :=
  sInf ((fun y : ℝ≥0 => (y : ℝ≥0∞)) '' {y | y ∈ S ∧ v < g y})

theorem hitOn_lt_iff {S : Set ℝ≥0} {g : ℝ≥0 → ℝ} {v : ℝ} {b : ℝ≥0∞} :
    hitOn S g v < b ↔ ∃ y : ℝ≥0, y ∈ S ∧ v < g y ∧ (y : ℝ≥0∞) < b := by
  unfold hitOn
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hb⟩
    exact ⟨y, hy.1, hy.2, hb⟩
  · rintro ⟨y, hS, hy, hb⟩
    exact ⟨_, ⟨y, ⟨hS, hy⟩, rfl⟩, hb⟩

/-- Discrete hitting times on finer and finer grids converge to the hitting time. -/
theorem tendsto_hitOn {ι : Type*} {l : Filter ι} {S : ι → Set ℝ≥0} {g : ℝ≥0 → ℝ}
    {gn : ι → ℝ≥0 → ℝ} {v : ℝ} {vn : ι → ℝ}
    (hg : ∀ b : ℝ≥0, ∀ e > 0, ∀ᶠ i in l, ∀ y ∈ S i, y ≤ b → |gn i y - g y| < e)
    (hS : ∀ y : ℝ≥0, ∃ u : ι → ℝ≥0, (∀ᶠ i in l, u i ∈ S i) ∧ Tendsto u l (𝓝 y))
    (hv : Tendsto vn l (𝓝 v)) (hc : ContinuousAt (hit g) v) (hcont : Continuous g) :
    Tendsto (fun i => hitOn (S i) (gn i) (vn i)) l (𝓝 (hit g v)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have h1 : ∀ᶠ v' in 𝓝[<] v, b < hit g v' :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hb
    obtain ⟨v', hv', hvv⟩ := (h1.and self_mem_nhdsWithin).exists
    replace hvv : v' < v := hvv
    obtain ⟨c, hbc, hcv⟩ := exists_between hv'
    lift c to ℝ≥0 using (hcv.trans_le le_top).ne
    have hlt : ∀ y ∈ Iic c, g y < v' := by
      intro y hy
      by_contra h
      exact absurd ((hit_le (not_lt.1 h)).trans (ENNReal.coe_le_coe.2 hy)) (not_le.2 hcv)
    have h2 := hg c ((v - v') / 2) (by linarith)
    have h3 : ∀ᶠ i in l, (v + v') / 2 < vn i := hv.eventually_const_lt (by linarith)
    filter_upwards [h2, h3] with i hi hvi
    refine hbc.trans_le (not_lt.1 fun h => ?_)
    obtain ⟨y, hyS, hy, hyc⟩ := hitOn_lt_iff.1 h
    have hyc' : y ≤ c := (ENNReal.coe_lt_coe.1 hyc).le
    have h5 := abs_lt.1 (hi y hyS hyc')
    have h6 := hlt y hyc'
    linarith
  · intro b hb
    have h1 : ∀ᶠ v' in 𝓝[>] v, hit g v' < b :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hb
    obtain ⟨v', hv', hvv⟩ := (h1.and self_mem_nhdsWithin).exists
    replace hvv : v < v' := hvv
    obtain ⟨y, hy, hyb⟩ := hit_lt_iff.1 hv'
    obtain ⟨u, huS, hu⟩ := hS y
    obtain ⟨c, hyc⟩ := exists_gt y
    have hgu : Tendsto (fun i => g (u i)) l (𝓝 (g y)) := (hcont.tendsto y).comp hu
    have h2 := hg c ((g y - v) / 3) (by linarith)
    have h3 : ∀ᶠ i in l, vn i < v + (g y - v) / 3 := hv.eventually_lt_const (by linarith)
    have h4 : ∀ᶠ i in l, g y - (g y - v) / 3 < g (u i) := hgu.eventually_const_lt (by linarith)
    have h5 : ∀ᶠ i in l, u i ≤ c := hu.eventually_le_const hyc
    have h6 : ∀ᶠ i in l, (u i : ℝ≥0∞) < b :=
      (ENNReal.tendsto_coe.2 hu).eventually_lt_const hyb
    filter_upwards [huS, h2, h3, h4, h5, h6] with i hiS hi2 hi3 hi4 hi5 hi6
    refine hitOn_lt_iff.2 ⟨u i, hiS, ?_, hi6⟩
    have := abs_lt.1 (hi2 (u i) hiS hi5)
    linarith

/-- The jumps of `hit g` are countably many. -/
theorem countable_not_continuousAt_hit (g : ℝ≥0 → ℝ) :
    {v | ¬ ContinuousAt (hit g) v}.Countable :=
  (hit_mono g).countable_not_continuousAt

end FiniteRangeExclusion.Tasep
