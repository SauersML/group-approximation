/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Defs
public import KExclusionFlux.KExclusion.Whole.PaperFlux

/-!
# The flux of K-exclusion has no corners and no line segments: proof

The proof is in the folder `KExclusion`; its last step is `KExclusion.Whole.paperStatement`. This
file only shows that the definitions of the statement are those of that folder, where the attempts
to jump are called rings of a clock.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux

theorem law_eq : law = KExclusion.Whole.law := rfl

theorem epoch_iff (ω : Clocks) (i : ℤ) (t : ℝ≥0) :
    Epoch ω i t ↔ KExclusion.Whole.RingsAt ω i t := Iff.rfl

theorem wedgeRuns_iff (K : ℕ) (k : ℤ) (ω : Clocks) (ξ : ℝ≥0 → ℤ → ℤ) :
    WedgeRuns K k ω ξ ↔ KExclusion.Whole.WedgeRuns K k ω ξ :=
  ⟨fun h ↦ ⟨h.start, h.still, h.jump⟩, fun h ↦ ⟨h.start, h.still, h.ring⟩⟩

theorem isShape_iff (K : ℕ) (g : ℝ → ℝ) : IsShape K g ↔ KExclusion.Whole.IsShape K g :=
  ⟨fun h ↦ Filter.Eventually.mono h fun ω h1 ξ h2 ↦
      h1 ξ fun k ↦ (wedgeRuns_iff K k ω (ξ k)).2 (h2 k),
    fun h ↦ Filter.Eventually.mono h fun ω h1 ξ h2 ↦
      h1 ξ fun k ↦ (wedgeRuns_iff K k ω (ξ k)).1 (h2 k)⟩

theorem isFlux_iff (K : ℕ) (f : ℝ → ℝ) : IsFlux K f ↔ KExclusion.Whole.IsPaperFlux K f :=
  exists_congr fun g ↦ and_congr (isShape_iff K g) Iff.rfl

/-- **The flux of K-exclusion has no corners and no line segments**, for every whole number
`K ≥ 1`. Almost surely there is exactly one process `ξ^k` for every `k`; there is a function `f` as
in [S]; and every such `f` is strictly concave on `[0, K]` and has a continuous derivative there, at
the ends from one side. -/
theorem flux_no_corners_no_segments (K : ℕ) (hK : 1 ≤ K) :
    (∀ᵐ ω ∂law, ∀ k, ∃! ξ, WedgeRuns K k ω ξ) ∧ (∃ f, IsFlux K f) ∧
      ∀ f, IsFlux K f →
        StrictConcaveOn ℝ (Icc (0 : ℝ) K) f ∧ ContDiffOn ℝ 1 f (Icc (0 : ℝ) K) := by
  obtain ⟨h1, ⟨f, hf⟩, h2⟩ := KExclusion.Whole.paperStatement K hK
  refine ⟨?_, ⟨f, (isFlux_iff K f).2 hf⟩, fun f' hf' ↦ h2 f' ((isFlux_iff K f').1 hf')⟩
  refine Filter.Eventually.mono h1 fun ω h k ↦ ?_
  exact (existsUnique_congr fun ξ ↦ wedgeRuns_iff K k ω ξ).2 (h k)

end KExclusionFlux
