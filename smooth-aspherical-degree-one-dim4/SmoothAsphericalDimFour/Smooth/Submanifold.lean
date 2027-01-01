/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Submanifolds given by slice charts

Let `X` be a manifold without boundary and `S ⊆ X`.  A *slice chart* of `S` is a smooth chart
`e : X → ℝ^d × F` with smooth inverse in which `S` is the set `ℝ^d × 0`.  If every point of `S` lies in a
slice chart, then `S` is a smooth `d`-manifold (`SliceChart.chartedSpace`, `SliceChart.isManifold`), its
inclusion in `X` is smooth (`SliceChart.contMDiff_val`), and a smooth map into `X` with values in `S` is
smooth as a map into `S` (`SliceChart.contMDiff_codRestrict`).
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}

/-- A smooth chart of `X` in which `S` is the slice with second coordinate `0`. -/
structure SliceChart (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    (S : Set X) (d : ℕ) where
  /-- The chart. -/
  e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d) × F)
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) 𝓘(ℝ, E) ∞ e.symm e.target
  mem_iff : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0

namespace SliceChart

variable {S : Set X}

theorem symm_mem (s : SliceChart E F S d) {y : EuclideanSpace ℝ (Fin d)}
    (h : (y, (0 : F)) ∈ s.e.target) : s.e.symm (y, 0) ∈ S := by
  rw [s.mem_iff _ (s.e.map_target h), s.e.right_inv h]

theorem mk_fst_eq (s : SliceChart E F S d) {x : X} (hx : x ∈ s.e.source) (hS : x ∈ S) :
    ((s.e x).1, (0 : F)) = s.e x :=
  Prod.ext rfl ((s.mem_iff x hx).1 hS).symm

open Classical in
/-- The chart of `S` that a slice chart gives.  The point `z₀` is the value of the inverse outside of
the target. -/
def chart (s : SliceChart E F S d) (z₀ : S) :
    OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin d)) where
  toFun z := (s.e z).1
  invFun y := if h : (y, (0 : F)) ∈ s.e.target then ⟨s.e.symm (y, 0), s.symm_mem h⟩ else z₀
  source := {z | (z : X) ∈ s.e.source}
  target := {y | (y, (0 : F)) ∈ s.e.target}
  map_source' z hz := by
    change ((s.e z).1, (0 : F)) ∈ s.e.target
    rw [s.mk_fst_eq hz z.2]
    exact s.e.map_source hz
  map_target' y hy := by
    have hy' : (y, (0 : F)) ∈ s.e.target := hy
    simp only [dif_pos hy']
    exact s.e.map_target hy'
  left_inv' z hz := by
    have h : ((s.e z).1, (0 : F)) ∈ s.e.target := by
      rw [s.mk_fst_eq hz z.2]
      exact s.e.map_source hz
    simp only [dif_pos h]
    apply Subtype.ext
    change s.e.symm ((s.e z).1, 0) = z
    rw [s.mk_fst_eq hz z.2, s.e.left_inv hz]
  right_inv' y hy := by
    have hy' : (y, (0 : F)) ∈ s.e.target := hy
    simp only [dif_pos hy']
    rw [s.e.right_inv hy']
  open_source := s.e.open_source.preimage continuous_subtype_val
  open_target := s.e.open_target.preimage (by fun_prop)
  continuousOn_toFun :=
    continuous_fst.comp_continuousOn
      (s.e.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    have hc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) => s.e.symm (y, (0 : F)))
        {y | (y, (0 : F)) ∈ s.e.target} :=
      s.e.continuousOn_symm.comp (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) =>
        (y, (0 : F))).continuousOn fun _ h => h
    refine hc.congr fun y hy => ?_
    have hy' : (y, (0 : F)) ∈ s.e.target := hy
    simp only [Function.comp_apply, dif_pos hy']

theorem chart_symm_val (s : SliceChart E F S d) (z₀ : S) {y : EuclideanSpace ℝ (Fin d)}
    (h : y ∈ (s.chart z₀).target) : ((s.chart z₀).symm y : X) = s.e.symm (y, 0) := by
  have h' : (y, (0 : F)) ∈ s.e.target := h
  classical
  change (dite ((y, (0 : F)) ∈ s.e.target)
    (fun h => (⟨s.e.symm (y, 0), s.symm_mem h⟩ : S)) (fun _ => z₀)).1 = _
  rw [dif_pos h']

variable (c : ∀ z : S, SliceChart E F S d) (hc : ∀ z : S, (z : X) ∈ (c z).e.source)

/-- The charted space structure on `S` given by a slice chart at each point. -/
@[implicit_reducible]
def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d)) S where
  atlas := range fun z => (c z).chart z
  chartAt z := (c z).chart z
  mem_chart_source z := hc z
  chart_mem_atlas z := mem_range_self z

/-- The transition between two slice charts is smooth. -/
theorem contDiffOn_transition (s t : SliceChart E F S d) (a b : S) :
    ContDiffOn ℝ ∞ ((s.chart a).symm.trans (t.chart b))
      ((s.chart a).symm.trans (t.chart b)).source := by
  set U := ((s.chart a).symm.trans (t.chart b)).source with hU
  have hU1 : ∀ y ∈ U, (y, (0 : F)) ∈ s.e.target := fun y hy => hy.1
  have hU2 : ∀ y ∈ U, s.e.symm (y, (0 : F)) ∈ t.e.source := fun y hy => by
    have h2 : ((s.chart a).symm y : X) ∈ t.e.source := hy.2
    rwa [s.chart_symm_val a hy.1] at h2
  have hi : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) ∞ (fun y => (y, (0 : F))) U :=
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
  have h1 := s.smooth_symm.comp hi hU1
  have h2 := t.smooth.comp h1 hU2
  have h3 := (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := F)
    (n := ∞)).contMDiff.comp_contMDiffOn h2
  refine (contMDiffOn_iff_contDiffOn.1 h3).congr fun y hy => ?_
  change (t.e ((s.chart a).symm y : X)).1 = _
  rw [s.chart_symm_val a hy.1]
  rfl

theorem isManifold :
    letI := chartedSpace c hc
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ S := by
  letI := chartedSpace c hc
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] using
    contDiffOn_transition (c a) (c b) a b

include hc in
/-- The inclusion of `S` in `X` is smooth. -/
theorem contMDiff_val :
    letI := chartedSpace c hc
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (Subtype.val : S → X) := by
  letI := chartedSpace c hc
  haveI := isManifold c hc
  intro z
  have hz : (chartAt (EuclideanSpace ℝ (Fin d)) z).source ∈ 𝓝 z :=
    (chartAt _ z).open_source.mem_nhds (mem_chart_source _ z)
  have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (chartAt (EuclideanSpace ℝ (Fin d)) z) (chartAt (EuclideanSpace ℝ (Fin d)) z).source :=
    contMDiffOn_chart
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) ∞
      (fun w : S => (chartAt (EuclideanSpace ℝ (Fin d)) z w, (0 : F)))
      (chartAt (EuclideanSpace ℝ (Fin d)) z).source :=
    (contDiff_id.prodMk contDiff_const).contMDiff.comp_contMDiffOn h1
  have h3 := (c z).smooth_symm.comp h2 fun w hw =>
    (chartAt (EuclideanSpace ℝ (Fin d)) z).map_source hw
  refine (h3.congr fun w hw => ?_).contMDiffAt hz
  change (w : X) = (c z).e.symm (((c z).e w).1, 0)
  rw [(c z).mk_fst_eq hw w.2, (c z).e.left_inv hw]

include hc in
/-- A smooth map into `X` with values in `S` is smooth as a map into `S`. -/
theorem contMDiff_codRestrict {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
    {g : Y → X} (hg : ContMDiff I 𝓘(ℝ, E) ∞ g) (hS : ∀ y, g y ∈ S) :
    letI := chartedSpace c hc
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (fun y => (⟨g y, hS y⟩ : S)) := by
  letI := chartedSpace c hc
  intro y
  have hcont : Continuous fun y => (⟨g y, hS y⟩ : S) := hg.continuous.subtype_mk hS
  rw [contMDiffAt_iff_target]
  refine ⟨hcont.continuousAt, ?_⟩
  set z : S := ⟨g y, hS y⟩ with hz
  have hW : g ⁻¹' (c z).e.source ∈ 𝓝 y :=
    ((c z).e.open_source.preimage hg.continuous).mem_nhds (hc z)
  have h1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) ∞ ((c z).e ∘ g)
      (g ⁻¹' (c z).e.source) := (c z).smooth.comp hg.contMDiffOn fun _ h => h
  have h2 := (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (F := F)
    (n := ∞)).contMDiff.comp_contMDiffOn h1
  exact h2.contMDiffAt hW

end SliceChart

end SmoothAsphericalDimFour.Smooth
