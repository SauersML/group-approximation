/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Poisson
public import ProximityRoutesKPZ.Chains
public import ProximityRoutesKPZ.SmallBall

/-!
# What is proved so far

`exists_poissonProcess` of the file `Challenge` is proved. The theorem `kpz_exponents` is not yet
proved; see `PROGRESS.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace ProximityRoutesKPZ

/-- A Poisson point process of rate `1` in the plane exists. -/
theorem exists_poissonProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (ω : Ω → Set ℂ), IsPoissonProcess P ω :=
  ⟨PoissonConstruction.Config, inferInstance, PoissonConstruction.configLaw, inferInstance,
    PoissonConstruction.points, PoissonConstruction.isPoisson⟩

end ProximityRoutesKPZ
