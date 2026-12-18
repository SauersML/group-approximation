/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Main
public import KExclusionFlux.KExclusion.Price.Corner
public import KExclusionFlux.KExclusion.Price.Starts
public import KExclusionFlux.KExclusion.Smooth
public import KExclusionFlux.KExclusion.Whole.Bridge

/-!
# What is left of the statement about the flux

`KExclusion/Whole/Statement` says that the flux of K-exclusion exists, is strictly concave and has a
continuous derivative on `[0, K]`, the ends included.  This file proves it from two statements that
are hypotheses here (`statement_of`):

* `RoughRows K p`, for every density `p` between `0` and `K` at which the flux has no derivative: at
  late times the height difference over the distance `l`, minus `p * l`, has a mean square of at
  least `l ^ (1 - ε)`, for every `ε > 0` and every large `l`;
* `NoCone`: prices of ways don't have a cone of directions with one price.

The second one is the theorem `noCone` in `Price/Around`.  That heights are least prices of ways is
not a hypothesis: it is the theorem `heightsArePrices` in `Price/Starts`.  All parts come together
in `KExclusion/Whole/NoCorners`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace KExclusionFlux.KExclusion

open Price

/-- **The speed of K-exclusion has a continuous derivative on `[0, K]`,** if the rows are rough and
there is no cone. -/
theorem contDiffOn_speed {K : ℕ} (hK : 1 ≤ K)
    (hr : ∀ p ∈ Ioo 0 (K : ℝ), ¬ DifferentiableAt ℝ (speed K) p → RoughRows K p)
    (hN : NoCone) : ContDiffOn ℝ 1 (speed K) (Icc 0 (K : ℝ)) := by
  have hf := shape_speed K
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h0 : speed K 0 = 0 :=
    le_antisymm (hf.le_left 0 ⟨le_rfl, hK0.le⟩) (hf.nonneg 0 ⟨le_rfl, hK0.le⟩)
  have h1 : speed K (K : ℝ) = 0 := by
    refine le_antisymm ?_ (hf.nonneg _ ⟨hK0.le, le_rfl⟩)
    have h2 := hf.le_right _ ⟨hK0.le, le_rfl⟩
    rwa [sub_self] at h2
  refine contDiffOn_of_concaveOn (B := 1) hK0 hf.concave.concaveOn (fun p hp ↦ ?_) (fun u hu ↦ ?_)
    fun u hu ↦ ?_
  · exact (heightsArePrices hp.1.le hp.2.le).differentiableAt_speed (hr p hp) hp hN
  · rw [h0, sub_zero, sub_zero, one_mul]
    exact hf.le_left u ⟨hu.1.le, hu.2⟩
  · rw [h1, sub_zero, one_mul]
    exact hf.le_right u ⟨hu.1, hu.2.le⟩

/-- **The statement about the flux follows from the two parts.** -/
theorem statement_of (hr : ∀ (K : ℕ) (p : ℝ), p ∈ Ioo 0 (K : ℝ) →
    ¬ DifferentiableAt ℝ (speed K) p → RoughRows K p) (hN : NoCone) :
    Whole.Statement :=
  Whole.statement_iff.2 fun K hK ↦
    (contDiffOn_speed hK (hr K) hN).congr fun _ h ↦ flux_eq_speed h.1 h.2

end KExclusionFlux.KExclusion
