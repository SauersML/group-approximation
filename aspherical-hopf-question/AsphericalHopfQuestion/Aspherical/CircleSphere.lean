/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Charts of `Circle × S`

`exists_chart_circle_sphere`: the product of the circle and the unit sphere of `ℝ^(n+2)` looks
like `ℝ^(n+2)` at every point.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

/-- **`Circle × S` is a manifold.** -/
theorem exists_chart_circle_sphere {n : ℕ}
    (x : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    ∃ e : OpenPartialHomeomorph (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace ℝ (Fin (n + 2))), x ∈ e.source := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  haveI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n + 1))) :=
    Prod.continuousSMul
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n + 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 2)) := ContinuousLinearEquiv.ofFinrankEq hd
  exact ⟨((chartAt (EuclideanSpace ℝ (Fin 1)) x.1).prod
    (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x.2)).transHomeomorph L.toHomeomorph,
    ⟨mem_chart_source (EuclideanSpace ℝ (Fin 1)) x.1,
      mem_chart_source (EuclideanSpace ℝ (Fin (n + 1))) x.2⟩⟩

end AsphericalHopfQuestion.Aspherical
