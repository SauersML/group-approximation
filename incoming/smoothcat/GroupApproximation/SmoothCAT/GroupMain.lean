import GroupApproximation.SmoothCAT.BoundaryMain
import GroupApproximation.SmoothCAT.ConicCorner
import GroupApproximation.SmoothCAT.ConicCover
import GroupApproximation.SmoothCAT.ConicLinks
import GroupApproximation.SmoothCAT.ConicManifold
import GroupApproximation.SmoothCAT.LinksNearby
import GroupApproximation.SmoothCAT.PLLink
import GroupApproximation.SmoothCAT.PLSphere

/-!
# A closed smooth locally CAT(-1) manifold of dimension 4 with sphere at infinity and without a smooth Riemannian
metric of nonpositive curvature

This file puts the parts together.
-/

namespace SmoothCAT

/-- The closed manifold is smooth, locally CAT(-1) and conic. -/
theorem conicConstruction : ConicConstruction :=
  conicConstruction_of_parts (conicLinks_of plLinkOfVertex sphereOfPLCone) linksSphericalNearby conicBody

/-- There is a closed connected smooth manifold of dimension 4 with a locally CAT(-1) metric whose universal covering
has a sphere of dimension 3 at infinity, and its fundamental group is not isomorphic to a subgroup of the fundamental
group of any closed smooth manifold with a Riemannian metric of nonpositive sectional curvature. -/
theorem groupExample : HasGroupExample 4 :=
  groupExample_of_conic conicBoundary conicConstruction conicOfCover properOfGeodesic

end SmoothCAT
