import GroupApproximation.SmoothCAT.Conic

/-!
# The boundary of a conic space: the parts

Let `Y` be conic of dimension `m`, and CAT(-1) or CAT(1), and let `o` be a point. For `r < r'` the segments to
`o` map the sphere of radius `r'` around `o` to the sphere of radius `r`. In the second case all radii are less
than `π / 2`.

* `StepOfSpheres m`: except for a discrete set of radii, this map is a uniform limit of homeomorphisms, and the
  spheres are locally flat.
* `BallsAreDiscs m`: in a CAT(1) sphere almost all balls of radius less than `π / 2`, and the closures of their
  complements, are discs.

`StepsOfDiscs`, `DiscsOfSteps` and `BoundaryOfSteps` are the parts to be proved. `conicBoundary_of_parts` puts
them together.
-/

open Set Metric

namespace SmoothCAT

/-- `Y` is CAT(-1) and `D` is the hyperbolic law of cosines, or `Y` is CAT(1) and `D` is the spherical one. -/
def IsCurved (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] : Prop :=
  (D = hypLaw ∧ IsHyperbolic Y) ∨ (D = sphLaw ∧ IsSpherical Y)

/-- Near its point `x` the sphere of radius `r` around `o` has a collar on both sides. -/
def IsFlatAt {Y : Type} [MetricSpace Y] (o : Y) (r : ℝ) (x : sphere o r) : Prop :=
  ∃ U : Set (sphere o r), IsOpen U ∧ x ∈ U ∧ ∃ c : U × Ioo (-1 : ℝ) 1 → Y, Topology.IsOpenEmbedding c ∧
    (∀ p : U × Ioo (-1 : ℝ) 1, (p.2 : ℝ) = 0 → c p = (p.1 : sphere o r)) ∧
    (∀ p : U × Ioo (-1 : ℝ) 1, dist (c p) o ≤ r ↔ (p.2 : ℝ) ≤ 0) ∧
    ∀ p : U × Ioo (-1 : ℝ) 1, r ≤ dist (c p) o ↔ 0 ≤ (p.2 : ℝ)

/-- The set `C` is chosen in the proof: the critical points of the distance from `o`, in the spherical case only
those at distance less than `π / 2` from `o`. (At distance `π / 2` there can be infinitely many: take the join of
two circles, and `o` on one of them.) The point `p` in the last line is the
point of the segment from `x` to `o` at the distance `r` from `o`. -/
def StepOfSpheres (m : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (Y : Type) [MetricSpace Y] [ProperSpace Y], IsCurved D Y → IsConic m D Y → ∀ o : Y,
    ∃ C : Set Y, (∀ R, (D = sphLaw → R ≤ Real.pi / 2) → (C ∩ closedBall o R).Finite) ∧
      ∀ r, 0 < r → (D = sphLaw → r < Real.pi / 2) → (∀ z ∈ C, dist z o ≠ r) →
        (∀ x, IsFlatAt o r x) ∧
        ∀ r', r < r' → (D = sphLaw → r' < Real.pi / 2) → (∀ z ∈ C, dist z o ≠ r') → ∀ ε > 0,
          ∃ h : sphere o r' ≃ₜ sphere o r, ∀ (x : sphere o r') (p : Y),
            dist (x : Y) p = r' - r → dist p o = r → dist (h x : Y) p ≤ ε

/-- Lemma L. The spheres of the source and of the target correspond to each other. -/
def BallsAreDiscs (m : ℕ) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y], IsSpherical Y → IsConic m sphLaw Y →
    Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) → ∀ o : Y,
      ∃ E : Set ℝ, E.Finite ∧ ∀ θ, 0 < θ → θ < Real.pi / 2 → θ ∉ E →
        (∃ f : {x : Y | dist x o ≤ θ} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
          ∀ x : {x : Y | dist x o ≤ θ}, dist (x : Y) o = θ ↔ ‖(f x : EuclideanSpace ℝ (Fin m))‖ = 1) ∧
        ∃ f : {x : Y | θ ≤ dist x o} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
          ∀ x : {x : Y | θ ≤ dist x o}, dist (x : Y) o = θ ↔ ‖(f x : EuclideanSpace ℝ (Fin m))‖ = 1

/-- PART B4 to B10. -/
def StepsOfDiscs : Prop :=
  ∀ m, 1 ≤ m → (∀ i < m, BallsAreDiscs i) → StepOfSpheres m

/-- PART B11, from Brown's collar theorem and the generalized Schoenflies theorem. -/
def DiscsOfSteps : Prop :=
  ∀ m, (1 ≤ m → StepOfSpheres m) → BallsAreDiscs m

/-- PART B12, from Brown's theorem on inverse limits. -/
def BoundaryOfSteps : Prop := StepOfSpheres 4 → ConicBoundary

theorem conicBoundary_of_parts (h1 : StepsOfDiscs) (h2 : DiscsOfSteps) (h3 : BoundaryOfSteps) :
    ConicBoundary := by
  have key : ∀ m, BallsAreDiscs m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih => exact h2 m fun hm => h1 m hm ih
  exact h3 (h1 4 (by norm_num) fun i _ => key i)

end SmoothCAT
