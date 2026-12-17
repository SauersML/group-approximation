/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.AlgTop.PuncturedNormedSphereMore
public import K1Injectivity.CharClass.BundlePairs
public import K1Injectivity.CharClass.ProjectiveSpaceInputs
public import K1Injectivity.Singular.Spheres

/-! # The unit vectors of `ℂ^{d+1}` have the cohomology of `S^{2d+1}` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace Gysin

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

def puncturedHomotopyEquivUnitVectors (ι : Type) [Fintype ι] [DecidableEq ι] :
    ContinuousMap.HomotopyEquiv ↥({v : ι → ℂ | v ≠ 0}) ↥(unitVectors ι) :=
  ((Homeomorph.punitProd ↥({v : ι → ℂ | v ≠ 0})).symm.toHomotopyEquiv.trans
      (Bundle.prodPuncturedHomotopyEquivSphere (X := PUnit) (ι := ι))).trans
    (Homeomorph.punitProd ↥(unitVectors ι)).toHomotopyEquiv

/-- **The unit vectors of `ℂ^{d+1}` are the odd sphere**, homotopy equivalently.
Through the punctured space, so the `WithLp` seam is crossed by a linear
equivalence that need only preserve being nonzero. -/
def unitVectorsHomotopyEquivSphere (d : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(unitVectors (Fin (d + 1)))
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (d + 1)))) 1) :=
  (puncturedHomotopyEquivUnitVectors (Fin (d + 1))).symm.trans
    (AlgTop.complexPuncturedHomotopyEquivSphere d)

/-- **The unit vectors have the cohomology of `S^{2d+1}`.** -/
theorem hasSphereCohomology_unitVectors (d : ℕ) :
    HasSphereCohomology (TopCat.of ↥(unitVectors (Fin (d + 1)))) (2 * d + 1) := by
  refine HasSphereCohomology.of_linearEquiv
    (fun k => (pullEquivOfHomotopyEquiv (unitVectorsHomotopyEquivSphere d) k).symm) ?_
  exact hasSphereCohomology_sphere (2 * d + 1) (by omega)

end

end Gysin
end CharClass
end K1Injectivity
