/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.ManifoldDegree.LocalDegree

/-!
# A Hausdorff manifold has balls

`hasBalls_of_chartedSpace`: if a Hausdorff space `M` has charts in a finite dimensional real vector
space `E`, then every point of `M` has arbitrarily small open neighbourhoods `V` such that some
continuous map `M → E`, defined on all of `M`, takes `V` homeomorphically onto a convex open set.

The map is a chart, multiplied by a function that is `1` on `V` and `0` far away.

No human expert has reviewed this.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

open Topology

namespace AsphericalHopfQuestion.ManifoldDegree

noncomputable section

/-- The cut-off function: `1` up to `r` and `0` from `2 * r` on. -/
def fade (r t : ℝ) : ℝ := max 0 (min 1 (2 - t / r))

theorem continuous_fade (r : ℝ) : Continuous (fade r) := by
  unfold fade
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_id.div_const r)))

theorem fade_near {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) : fade r t = 1 := by
  have h : t / r ≤ 1 := (div_le_one hr).2 ht
  unfold fade
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem fade_far {r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ t) : fade r t = 0 := by
  have h : 2 ≤ t / r := (le_div_iff₀ hr).2 ht
  unfold fade
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type}
  [TopologicalSpace M] [T2Space M]

open Classical in
/-- Around each point of the source of a chart there is a ball. -/
theorem exists_isBall_of_chart (φ : OpenPartialHomeomorph M E) {y : M} (hy : y ∈ φ.source)
    {O : Set M} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ (p : C(M, E)) (V : Set M), IsBall p V ∧ y ∈ V ∧ V ⊆ O := by
  obtain ⟨c, hc⟩ : ∃ c, φ y = c := ⟨_, rfl⟩
  -- a closed ball in the target whose points come from `O`
  have hmem : c ∈ φ.target ∩ φ.symm ⁻¹' O := by
    rw [← hc]
    refine ⟨φ.map_source hy, ?_⟩
    show φ.symm (φ y) ∈ O
    rw [φ.left_inv hy]
    exact hyO
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((φ.isOpen_inter_preimage_symm hO).mem_nhds hmem)
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r = ε := ⟨ε / 2, half_pos hε, by ring⟩
  have htarget : ∀ z, ‖z - c‖ ≤ 2 * r → z ∈ φ.target ∧ φ.symm z ∈ O := by
    intro z hz
    have h : z ∈ Metric.closedBall c ε := by
      rw [mem_closedBall_iff_norm, ← hrε]
      exact hz
    exact hball h
  -- the points far away
  obtain ⟨K, hK⟩ : ∃ K : Set M, φ.symm '' Metric.closedBall c (2 * r) = K := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [← hK]
    refine (isCompact_closedBall c (2 * r)).image_of_continuousOn
      (φ.continuousOn_symm.mono fun z hz ↦ ?_)
    exact (htarget z (mem_closedBall_iff_norm.1 hz)).1
  have hKs : ∀ x ∈ K, x ∈ φ.source := by
    intro x hx
    rw [← hK] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact φ.map_target (htarget z (mem_closedBall_iff_norm.1 hz)).1
  have hfar : ∀ x ∈ φ.source, x ∉ K → 2 * r ≤ ‖φ x - c‖ := by
    intro x hx hxK
    by_contra! hlt
    refine hxK ?_
    rw [← hK]
    exact ⟨φ x, mem_closedBall_iff_norm.2 hlt.le, φ.left_inv hx⟩
  -- the map
  let g : M → E := fun x ↦ if x ∈ φ.source then fade r ‖φ x - c‖ • (φ x - c) else 0
  have hg₁ : ∀ x ∈ φ.source, g x = fade r ‖φ x - c‖ • (φ x - c) := fun x hx ↦ if_pos hx
  have hg₂ : ∀ x, x ∉ K → g x = 0 := by
    intro x hxK
    by_cases hx : x ∈ φ.source
    · rw [hg₁ x hx, fade_far hr (hfar x hx hxK), zero_smul]
    · exact if_neg hx
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ φ.source
    · have h₁ : ContinuousAt (fun x ↦ φ x - c) x := (φ.continuousAt hx).sub continuousAt_const
      have h₂ : ContinuousAt (fun x ↦ fade r ‖φ x - c‖ • (φ x - c)) x :=
        ((continuous_fade r).continuousAt.comp h₁.norm).smul h₁
      refine h₂.congr ?_
      filter_upwards [φ.open_source.mem_nhds hx] with z hz
      exact (hg₁ z hz).symm
    · have hxK : x ∈ Kᶜ := fun h ↦ hx (hKs x h)
      have h₀ : ContinuousAt (fun _ : M ↦ (0 : E)) x := continuousAt_const
      refine h₀.congr ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with z hz
      exact (hg₂ z hz).symm
  -- the ball
  obtain ⟨V, hV⟩ : ∃ V : Set M, φ.source ∩ φ ⁻¹' Metric.ball c r = V := ⟨_, rfl⟩
  have hVmem : ∀ x, x ∈ V ↔ x ∈ φ.source ∧ ‖φ x - c‖ < r := fun x ↦ by
    rw [← hV]
    exact and_congr_right fun _ ↦ mem_ball_iff_norm
  have hVo : IsOpen V := by
    rw [← hV]
    exact φ.isOpen_inter_preimage Metric.isOpen_ball
  have hVs : V ⊆ φ.source := fun x hx ↦ ((hVmem x).1 hx).1
  have hgV : ∀ x ∈ V, g x = φ x - c := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := (hVmem x).1 hx
    rw [hg₁ x h₁, fade_near hr h₂.le, one_smul]
  refine ⟨⟨g, hg⟩, V, ⟨hVo, ?_, ?_⟩, ?_, ?_⟩
  · -- on `V` the map is the chart, followed by a translation
    have h₁ : IsOpenEmbedding (φ.source.domRestrict φ ∘ Set.inclusion hVs) :=
      φ.isOpenEmbedding_restrict.comp
        (IsOpenEmbedding.inclusion hVs (hVo.preimage continuous_subtypeVal))
    have h₂ := (Homeomorph.addRight (-c)).isOpenEmbedding.comp h₁
    have h₃ : V.domRestrict g
        = (Homeomorph.addRight (-c)) ∘ (φ.source.domRestrict φ ∘ Set.inclusion hVs) := by
      funext x
      show g x.1 = φ x.1 + -c
      rw [hgV x.1 x.2, sub_eq_add_neg]
    show IsOpenEmbedding (V.domRestrict g)
    rw [h₃]
    exact h₂
  · have h₁ : g '' V = Metric.ball 0 r := by
      ext z
      rw [mem_ball_zero_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hgV x hx]
        exact ((hVmem x).1 hx).2
      · intro hz
        have hz' : ‖c + z - c‖ < r := by
          rw [add_sub_cancel_left]
          exact hz
        obtain ⟨h₁, -⟩ := htarget (c + z) (by linarith)
        have h₂ : φ (φ.symm (c + z)) = c + z := φ.right_inv h₁
        have h₃ : φ.symm (c + z) ∈ V := (hVmem _).2 ⟨φ.map_target h₁, by rw [h₂]; exact hz'⟩
        refine ⟨φ.symm (c + z), h₃, ?_⟩
        rw [hgV _ h₃, h₂, add_sub_cancel_left]
    show Convex ℝ (g '' V)
    rw [h₁]
    exact convex_ball 0 r
  · refine (hVmem y).2 ⟨hy, ?_⟩
    rw [hc, sub_self, norm_zero]
    exact hr
  · intro x hx
    obtain ⟨h₁, h₂⟩ := (hVmem x).1 hx
    have h₃ := (htarget (φ x) (by linarith)).2
    rwa [φ.left_inv h₁] at h₃

variable (E M) in
/-- **A Hausdorff space with charts in `E` has balls.** -/
theorem hasBalls_of_chartedSpace [ChartedSpace E M] : HasBalls E M := fun y _ hO hyO ↦
  exists_isBall_of_chart (chartAt E y) (mem_chart_source E y) hO hyO

end

end AsphericalHopfQuestion.ManifoldDegree
