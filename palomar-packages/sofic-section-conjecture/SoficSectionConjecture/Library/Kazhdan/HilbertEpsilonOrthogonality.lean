/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Quantitative orthogonality of Hilbert subspaces
-/

@[expose] public section

namespace GroupApproximation

universe v

namespace HilbertEpsilonOrthogonality

open Topology

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two subspaces are `epsilon`-orthogonal when every cross inner product is
bounded by `epsilon` times the product of the norms. -/
def EpsilonOrthogonal (U V : Submodule ℝ E) (epsilon : ℝ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V,
    |inner ℝ u v| ≤ epsilon * ‖u‖ * ‖v‖

theorem symm {U V : Submodule ℝ E} {epsilon : ℝ}
    (h : EpsilonOrthogonal U V epsilon) :
    EpsilonOrthogonal V U epsilon := by
  intro v hv u hu
  rw [real_inner_comm]
  calc
    |inner ℝ u v| ≤ epsilon * ‖u‖ * ‖v‖ := h u hu v hv
    _ = epsilon * ‖v‖ * ‖u‖ := by ring

/-- Epsilon-orthogonality passes through an increasing dense family of
orthogonal projections.  This is the analytic directed-limit step in the
universal class-two argument: the substantive finite-stage estimate is kept
as the explicit hypothesis `hproj`, while density removes the finite-stage
cutoff. -/
theorem of_monotone_starProjection
    {ι : Type*} [SemilatticeSup ι] (hι : Nonempty ι)
    {U V : Submodule ℝ E} {epsilon : ℝ}
    (W : ι → Submodule ℝ E) [∀ i, (W i).HasOrthogonalProjection]
    (hW : Monotone W) (hdense : ⊤ ≤ (⨆ i, W i).topologicalClosure)
    (hproj : ∀ i u, u ∈ U → ∀ v, v ∈ V →
      |inner ℝ ((W i).starProjection u) ((W i).starProjection v)| ≤
        epsilon * ‖(W i).starProjection u‖ * ‖(W i).starProjection v‖) :
    EpsilonOrthogonal U V epsilon := by
  haveI := hι
  intro u hu v hv
  have huT : Filter.Tendsto (fun i ↦ (W i).starProjection u) Filter.atTop (𝓝 u) :=
    Submodule.starProjection_tendsto_self W hW u hdense
  have hvT : Filter.Tendsto (fun i ↦ (W i).starProjection v) Filter.atTop (𝓝 v) :=
    Submodule.starProjection_tendsto_self W hW v hdense
  have hleft : Filter.Tendsto
      (fun i ↦ |inner ℝ ((W i).starProjection u) ((W i).starProjection v)|)
      Filter.atTop (𝓝 |inner ℝ u v|) :=
    (huT.inner hvT).abs
  have hright : Filter.Tendsto
      (fun i ↦ epsilon * ‖(W i).starProjection u‖ * ‖(W i).starProjection v‖)
      Filter.atTop (𝓝 (epsilon * ‖u‖ * ‖v‖)) :=
    ((tendsto_const_nhds.mul huT.norm).mul hvT.norm)
  exact le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall fun i ↦ hproj i u hu v hv)

/-- Epsilon-orthogonality bounds the norm of a sum. -/
theorem norm_add_sq_le {U V : Submodule ℝ E} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (h : EpsilonOrthogonal U V epsilon)
    {u v : E} (hu : u ∈ U) (hv : v ∈ V) :
    ‖u + v‖ ^ 2 ≤
      (1 + epsilon) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hinnerAbs := h u hu v hv
  have hinner : inner ℝ u v ≤ epsilon * ‖u‖ * ‖v‖ :=
    (le_abs_self _).trans hinnerAbs
  have hab : 2 * ‖u‖ * ‖v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hepsab : epsilon * (2 * ‖u‖ * ‖v‖) ≤
      epsilon * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hab hepsilon
  rw [norm_add_sq_real]
  nlinarith

/-- The universal two-vector bound obtained from Cauchy--Schwarz. -/
theorem norm_add_sq_le_two (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hall : EpsilonOrthogonal (⊤ : Submodule ℝ E) ⊤ 1 := by
    intro x _ y _
    simpa using abs_real_inner_le_norm x y
  convert norm_add_sq_le (U := (⊤ : Submodule ℝ E)) (V := ⊤)
    (epsilon := 1) (by norm_num) hall (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ E))
      (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ E)) using 1
  norm_num

end HilbertEpsilonOrthogonality
end GroupApproximation
