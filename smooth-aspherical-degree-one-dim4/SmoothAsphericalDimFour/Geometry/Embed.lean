/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Manifold
public import SmoothAsphericalDimFour.Geometry.Place

/-!
# The smooth open embedding `λ : O → W⁺`

`exists_embedding`: a graph `a ↦ (a, z a)` over an open set, which is locally all of `W`, is a smooth
open embedding into the smooth manifold around `W`.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {d : ℕ}

/-- A graph that is locally all of `W` is a smooth open embedding into `W`. -/
theorem exists_embedding {W S : Set (A × B)}
    (c : ∀ w : W, Smooth.SliceChart (A × B) (ℝ × ℝ) W d)
    (hc : ∀ w : W, (w : A × B) ∈ (c w).e.source) (hWS : W ⊆ S) {O : Set A} (hO : IsOpen O)
    {z : A → B} (hz : ContDiffOn ℝ ∞ z O) (hmem : ∀ a ∈ O, (a, z a) ∈ W)
    (hloc : ∀ a ∈ O, ∀ᶠ p in 𝓝 (a, z a), p ∈ S → p.2 = z p.1) :
    letI := Smooth.SliceChart.chartedSpace c hc
    let U : TopologicalSpace.Opens A := ⟨O, hO⟩
    ∃ l : U → W, (∀ a : U, (l a : A × B) = (a.1, z a.1)) ∧
      ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ l ∧ IsOpenEmbedding l := by
  letI := Smooth.SliceChart.chartedSpace c hc
  intro U
  set g : U → A × B := fun a => (a.1, z a.1) with hg
  have hgm : ∀ a : U, g a ∈ W := fun a => hmem a.1 a.2
  have hgs : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A × B) ∞ g := by
    intro a
    have h1 : ContDiffAt ℝ ∞ (fun x : A => (x, z x)) a.1 :=
      contDiffAt_id.prodMk (hz.contDiffAt (hO.mem_nhds a.2))
    exact h1.contMDiffAt.comp a contMDiff_subtype_val.contMDiffAt
  have hls := Smooth.SliceChart.contMDiff_codRestrict c hc hgs hgm
  set l : U → W := fun a => ⟨g a, hgm a⟩ with hl
  have hlc : Continuous l := hls.continuous
  refine ⟨l, fun a => rfl, hls, IsOpenEmbedding.of_continuous_injective_isOpenMap hlc ?_ ?_⟩
  · intro a b h
    exact Subtype.ext (congrArg (fun w : W => (w : A × B).1) h)
  intro V hV
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  have h1 : ∀ᶠ w : W in 𝓝 (l a), (w : A × B).2 = z (w : A × B).1 := by
    have h := (continuous_subtype_val.tendsto (l a)).eventually (hloc a.1 a.2)
    exact h.mono fun w hw => hw (hWS w.2)
  have hf : Continuous fun w : W => (w : A × B).1 := continuous_fst.comp continuous_subtype_val
  have h2 : ∀ᶠ w : W in 𝓝 (l a), (w : A × B).1 ∈ Subtype.val '' V :=
    (hf.tendsto (l a)).eventually
      ((U.isOpen.isOpenMap_subtype_val V hV).mem_nhds (mem_image_of_mem _ ha))
  filter_upwards [h1, h2] with w hw1 hw2
  obtain ⟨b, hb, hbw⟩ := hw2
  refine ⟨b, hb, Subtype.ext ?_⟩
  exact Prod.ext hbw ((congrArg z hbw).trans hw1.symm)

end SmoothAsphericalDimFour.Geometry
