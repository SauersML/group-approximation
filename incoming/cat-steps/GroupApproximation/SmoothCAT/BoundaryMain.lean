import GroupApproximation.SmoothCAT.ChartCone
import GroupApproximation.SmoothCAT.ConePoint
import GroupApproximation.SmoothCAT.ConicEnd
import GroupApproximation.SmoothCAT.Discs
import GroupApproximation.SmoothCAT.EasyT
import GroupApproximation.SmoothCAT.LensDisc
import GroupApproximation.SmoothCAT.LensMotion
import GroupApproximation.SmoothCAT.Rim
import GroupApproximation.SmoothCAT.Shells

/-!
# The boundary at infinity of a conic CAT(-1) space of dimension 4 is a sphere

This file puts the parts together.
-/

namespace SmoothCAT

theorem conicBoundary : ConicBoundary :=
  conicBoundary_of_parts
    (stepsOfDiscs_of_parts lensesAreDiscs (lensesAreServed (chartOfCone coneOfPoint))
      (fun m h => translationsAreEasy m (fun i hi => h i (by omega)) m le_rfl)
      (criticalIsolated (chartOfCone coneOfPoint)) (rimIsServed (chartOfCone coneOfPoint)))
    discsOfSteps boundaryOfSteps

end SmoothCAT
