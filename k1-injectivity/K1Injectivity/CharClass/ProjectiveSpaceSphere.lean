/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.AlgTop.PuncturedNormedSphereMore
public import K1Injectivity.CharClass.ProjectiveSpaceTwoCover
public import K1Injectivity.Singular.Spheres

/-! # The intersection of the Mayer–Vietoris cover is a sphere -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open Matrix
open K1Injectivity.STW59
open K1Injectivity.AlgTop

namespace CPn

/-- **The intersection of the Mayer–Vietoris cover of `ℂP^{d+1}` is homotopy equivalent
to `S^{2d+1}`.** -/
def interHomotopyEquivSphere (d : ℕ) :
    ContinuousMap.HomotopyEquiv
      ↥(chartSet (d + 1) ∩ {x : CP (d + 1) | x ≠ basePoint (d + 1)})
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (d + 1)))) 1) :=
  ((chartPuncturedHomeo (d + 1)).symm.toHomotopyEquiv).trans
    (complexPuncturedHomotopyEquivSphere d)

/-- The other piece of the cover is contractible: it is homeomorphic to a real vector
space. -/
theorem contractibleSpace_chartSet (d : ℕ) : ContractibleSpace ↥(chartSet d) :=
  (chartHomeo d).symm.contractibleSpace

end CPn

end K1Injectivity.CharClass
