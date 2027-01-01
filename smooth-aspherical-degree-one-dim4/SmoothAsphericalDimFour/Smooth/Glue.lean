/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A space covered by open copies of smooth manifolds

Let `Z` be a topological space and `ι k : M k → Z` open embeddings of smooth manifolds without boundary,
all modelled on `E`, whose images cover `Z`.  Suppose that where two of them overlap, the change from one
to the other is smooth.  Then `Z` is a smooth manifold (`exists_isManifold_of_cover`).
-/

@[expose] public section

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isManifold_of_cover {K Z : Type*} [TopologicalSpace Z] {M : K → Type*}
    [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)] (ι : ∀ k, M k → Z) (hι : ∀ k, IsOpenEmbedding (ι k))
    (hcov : ∀ z, ∃ k x, ι k x = z)
    (htr : ∀ k l (x : M k) (y : M l), ι k x = ι l y →
      ∃ h : M k → M l, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h x ∧ ∀ᶠ x' in 𝓝 x, ι l (h x') = ι k x') :
    ∃ _ : ChartedSpace E Z, IsManifold 𝓘(ℝ, E) ∞ Z := by
  classical
  choose K₀ X₀ hX using hcov
  have hne : ∀ z, Nonempty (M (K₀ z)) := fun z => ⟨X₀ z⟩
  let inc : ∀ z : Z, OpenPartialHomeomorph (M (K₀ z)) Z := fun z =>
    haveI := hne z
    (hι (K₀ z)).toOpenPartialHomeomorph (ι (K₀ z))
  have inc_coe : ∀ z, ⇑(inc z) = ι (K₀ z) := fun z => by
    haveI := hne z
    exact (hι (K₀ z)).toOpenPartialHomeomorph_apply (ι (K₀ z))
  have inc_source : ∀ z, (inc z).source = univ := fun z => by
    haveI := hne z
    exact (hι (K₀ z)).toOpenPartialHomeomorph_source (ι (K₀ z))
  have inc_target : ∀ z, (inc z).target = range (ι (K₀ z)) := fun z => by
    haveI := hne z
    exact (hι (K₀ z)).toOpenPartialHomeomorph_target (ι (K₀ z))
  have inc_left : ∀ z x, (inc z).symm (ι (K₀ z) x) = x := fun z x => by
    have h := (inc z).left_inv (x := x) (by rw [inc_source]; trivial)
    rwa [inc_coe] at h
  have inc_right : ∀ z w, w ∈ (inc z).target → ι (K₀ z) ((inc z).symm w) = w := fun z w hw => by
    have h := (inc z).right_inv hw
    rwa [inc_coe] at h
  let ch : Z → OpenPartialHomeomorph Z E := fun z => (inc z).symm.trans (chartAt E (X₀ z))
  let C : ChartedSpace E Z :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun z => by
        have h1 : z ∈ (inc z).target := by
          rw [inc_target]
          exact ⟨X₀ z, hX z⟩
        have h2 : (inc z).symm z = X₀ z := by
          conv_lhs => rw [← hX z]
          rw [hX z]
          have := inc_left z (X₀ z)
          rwa [hX z] at this
        refine ⟨h1, ?_⟩
        change (inc z).symm z ∈ (chartAt E (X₀ z)).source
        rw [h2]
        exact mem_chart_source E (X₀ z)
      chart_mem_atlas := fun z => mem_range_self z }
  refine ⟨C, ?_⟩
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  set U := ((ch a).symm.trans (ch b)).source with hU
  have hUo : IsOpen U := ((ch a).symm.trans (ch b)).open_source
  set φ := chartAt E (X₀ a) with hφ
  set ψ := chartAt E (X₀ b) with hψ
  have hyφ : y ∈ φ.target := hy.1.1
  have hsymm : (ch a).symm y = ι (K₀ a) (φ.symm y) := by
    change (inc a) (φ.symm y) = _
    rw [inc_coe]
  have hyb : ι (K₀ a) (φ.symm y) ∈ (inc b).target := by
    have h : (ch a).symm y ∈ (inc b).target := hy.2.1
    rwa [hsymm] at h
  have hyψ : (inc b).symm (ι (K₀ a) (φ.symm y)) ∈ ψ.source := by
    have h : (inc b).symm ((ch a).symm y) ∈ ψ.source := hy.2.2
    rwa [hsymm] at h
  set p := φ.symm y with hp
  set q := (inc b).symm (ι (K₀ a) p) with hq
  have hpq : ι (K₀ a) p = ι (K₀ b) q := (inc_right b _ hyb).symm
  obtain ⟨h, hsm, hev⟩ := htr (K₀ a) (K₀ b) p q hpq
  have hhp : h p = q := (hι (K₀ b)).injective (hev.self_of_nhds.trans hpq)
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm y :=
    contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds hyφ)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (h p) := by
    rw [hhp]
    exact contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hyψ)
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ ∘ h ∘ φ.symm) y :=
    h2.comp y (hsm.comp y h1)
  refine (contMDiffAt_iff_contDiffAt.1 h3).congr_of_eventuallyEq ?_
  have hev' : ∀ᶠ y' in 𝓝 y, ι (K₀ b) (h (φ.symm y')) = ι (K₀ a) (φ.symm y') :=
    (φ.continuousAt_symm hyφ).eventually hev
  filter_upwards [hev'] with y' hy'
  change ψ ((inc b).symm ((inc a) (φ.symm y'))) = ψ (h (φ.symm y'))
  rw [inc_coe, ← hy', inc_left]

end SmoothAsphericalDimFour.Smooth
