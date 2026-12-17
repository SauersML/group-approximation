import GroupApproximation.SmoothCAT.Charts
import GroupApproximation.SmoothCAT.MetricParts

/-!
# The parts of the proof that the closed manifold is conic

The links of the closed manifold of `SmoothMain.lean` are spherical complexes, and the cones over them are piecewise
linearly homeomorphic to `ℝ ^ 4`. This file states the parts that make the manifold and its universal cover conic.
`ConicManifold.lean` puts them together.

* `PLLinkOfVertex`, `SphereOfPLCone`: piecewise linear topology, for the proof of `ConicLinks`.
* `LinksSphericalNearby`: for a small side length all links, and all links of links, are CAT(1).
* `ConicLinks`: such a spherical complex is conic.
* `ConicBody`: if the links of the corners are conic, then `body K X` is conic.
* `ConicOfCover`, `ProperOfGeodesic`: the universal cover is conic and proper.
-/

open scoped Topology

namespace SmoothCAT

/-! ### The parts -/

/-- A sphere of dimension `m`, up to homeomorphism. -/
def IsRound (m : ℕ) (L : Type) [TopologicalSpace L] : Prop :=
  Nonempty (L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)

/-- A compact CAT(1) space that is conic of dimension `m` and a sphere. The links of a conic space are of this
kind. -/
structure IsConicSphere (m : ℕ) (L : Type) [MetricSpace L] : Prop where
  compact : CompactSpace L
  spherical : IsSpherical L
  conic : IsConic m sphLaw L
  round : IsRound m L

/-- The cone over `L` is piecewise linearly homeomorphic to `ℝ ^ (m + 1)`. So `L` is a piecewise linear sphere of
dimension `m`. -/
def IsPLCone (m : ℕ) {U : Type} [Fintype U] (L : Cx U) : Prop :=
  ∃ f g, IsPLHomeo f g L.cone (Set.univ : Set (Fin (m + 1) → ℝ))

/-- The link of a vertex in a piecewise linear sphere is a piecewise linear sphere. -/
def PLLinkOfVertex : Prop :=
  ∀ (m : ℕ) (U : Type) [Fintype U] [DecidableEq U] (L : Cx U), IsPLCone (m + 1) L → ∀ u, {u} ∈ L.faces →
    IsPLCone m (linkCx L u)

/-- The spherical complex of a piecewise linear sphere is a sphere. -/
def SphereOfPLCone : Prop :=
  ∀ (m : ℕ) (U : Type) [Fintype U] (L : Cx U) (G : Matrix U U ℝ), IsGram L G → IsPLCone m L →
    ∀ d : MetricSpace (Sph L G), IsLinkMetric L G d → @IsRound m (Sph L G) d.toUniformSpace.toTopologicalSpace

/-- `SphericalNearby` for the complex and all its links at once. -/
def LinksSphericalNearby : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (L : Cx U) (G : Matrix U U ℝ), IsGram L G → NoCircles L G →
    ∀ᶠ G' in 𝓝 G, (∀ a b, G' a b = G' b a) → ∀ L₁ G₁, IsLinkOf L G' L₁ G₁ → LinkIsSpherical L₁ G₁

/-- A spherical complex is conic if it is a piecewise linear sphere and all its links are CAT(1). -/
def ConicLinks : Prop :=
  ∀ (m : ℕ) (U : Type) [Fintype U] [DecidableEq U] (L : Cx U) (G : Matrix U U ℝ), IsGram L G → IsPLCone m L →
    (∀ L₁ G₁, IsLinkOf L G L₁ G₁ → LinkIsSpherical L₁ G₁) →
      ∀ d : MetricSpace (Sph L G), IsLinkMetric L G d → @IsConicSphere m (Sph L G) d

/-- If the links of the corners are conic spheres, then `body K X` is conic. -/
def ConicBody : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : Cx V) (X : V → Cx W)
    (z : ℝ) (m : ℕ), 0 < z → (∀ v, {v} ∈ K.faces) →
      (∀ v, ∀ dL : MetricSpace (Sph (vertexLink K X v) (linkGram z)),
        IsLinkMetric (vertexLink K X v) (linkGram z) dL →
          @IsConicSphere m (Sph (vertexLink K X v) (linkGram z)) dL) →
        ∀ d : MetricSpace (body K X), IsBodyMetric K X z d → @IsConic (m + 1) hypLaw (body K X) d

/-- The universal cover of a conic space is conic. -/
def ConicOfCover : Prop :=
  ∀ (m : ℕ) (D : ℝ → ℝ → ℝ → ℝ) (X M : Type) [MetricSpace X] [MetricSpace M] (cov : X → M),
    IsMetricUniversalCover cov → IsConic (m + 1) D M → IsConic (m + 1) D X

/-- The theorem of Hopf and Rinow, in the form of Cohn-Vossen. -/
def ProperOfGeodesic : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X], IsGeodesicSpace X → ProperSpace X

end SmoothCAT
