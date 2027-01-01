/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Fredholm.Discrete

/-!
# Step kernels

A finite determinant is the Fredholm determinant of a step kernel: this is how a determinant
on a lattice becomes a determinant on the line.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace FiniteRangeExclusion.Fredholm

theorem fredholmDet_step {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (g : X → ι) (hg : Measurable g) {δ : ℝ} (hδ : 0 < δ)
    (h : μ.map g = ENNReal.ofReal δ • Measure.count) (K : ι → ι → ℝ) :
    fredholmDet μ (fun x y => δ⁻¹ * K (g x) (g y)) = (1 - Matrix.of K).det := by
  have hf : IsFiniteMeasure (μ.map g) := by
    rw [h]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  set L : ι → ι → ℝ := fun a b => δ⁻¹ * K a b with hL
  have hLm : Measurable (Function.uncurry L) := measurable_of_finite _
  rw [← fredholmDet_map μ g hg L hLm, h, fredholmDet_smul _ _ hδ.le, ← fredholmDet_count K]
  congr 1
  funext a b
  rw [hL]
  exact mul_inv_cancel_left₀ hδ.ne' (K a b)

end FiniteRangeExclusion.Fredholm
