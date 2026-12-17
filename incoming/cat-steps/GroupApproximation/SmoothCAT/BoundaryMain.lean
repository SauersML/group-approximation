import GroupApproximation.SmoothCAT.ChartCone
import GroupApproximation.SmoothCAT.ConePoint
import GroupApproximation.SmoothCAT.ConicEnd
import GroupApproximation.SmoothCAT.Discs
import GroupApproximation.SmoothCAT.LensDisc
import GroupApproximation.SmoothCAT.LensMotion
import GroupApproximation.SmoothCAT.Rim
import GroupApproximation.SmoothCAT.Shells

/-!
# The boundary at infinity of a conic CAT(-1) space of dimension 4 is a sphere

This file puts the parts together. The only part that is still a hypothesis is `EasyParts`: small steps near a point
that is served by a translation are good.
-/

namespace SmoothCAT

/-- The steps near a point that is served by a translation, from the lenses in lower dimensions. -/
def EasyParts : Prop := ∀ m, (∀ i < m, ShapeOfCone i) → TranslationsAreEasy m m

theorem conicBoundary_of_easy (h : EasyParts) : ConicBoundary :=
  conicBoundary_of_parts
    (stepsOfDiscs_of_parts lensesAreDiscs (lensesAreServed (chartOfCone coneOfPoint)) h
      (criticalIsolated (chartOfCone coneOfPoint)) (rimIsServed (chartOfCone coneOfPoint)))
    discsOfSteps boundaryOfSteps

end SmoothCAT
