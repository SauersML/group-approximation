import GroupApproximation.HopfDegreeOne.Degree
import GroupApproximation.HopfDegreeOne.Detect
import GroupApproximation.HopfDegreeOne.Domain
import GroupApproximation.HopfDegreeOne.Domination
import GroupApproximation.HopfDegreeOne.Double
import GroupApproximation.HopfDegreeOne.Smooth
import GroupApproximation.HopfDegreeOne.Spheres
import GroupApproximation.HopfDegreeOne.Tests
import GroupApproximation.HopfDegreeOne.Triangulate

/-!
# A self-map of degree one that is not injective on the fundamental group

The parts are put together.  Nothing is assumed.
-/

namespace GroupApproximation.HopfDegreeOne

theorem doubleHomology : DoubleHomology := by
  intro ι _ D k hι hk hnum hD
  have hD' : IsConnected D.carrier := isConnected_iff_connectedSpace.mpr hD
  exact ⟨Domain.homology_double hι hk hnum hD',
    fun _ hf ↦ Domain.hasDegreeOne_comp_self hι hk hnum hD' hf⟩

theorem doubleIsManifold : DoubleIsManifold := by
  intro ι _ D h1 h
  exact D.double_closed_manifold h1 h

theorem doubleIsSmooth : DoubleIsSmooth := by
  intro ι _ D
  exact D.exists_smooth_double

theorem letterDetected : LetterDetected := by
  intro S R Q _ rel φ hrel s hs
  exact PC.loop_not_homotopic_refl φ hrel hs

/-- A finite simplicial complex that dominates itself by a map that kills a loop. -/
theorem selfDominationExists : SelfDominationExists :=
  selfDominationExists_of_parts productSplits PresData.tietzeEquivalence triangulable letterDetected

/-- **A closed orientable manifold with a self-map of degree one that is not a homotopy
equivalence.** -/
theorem degreeOneAnswer : DegreeOneAnswer :=
  degreeOneAnswer_of_parts exists_domain exists_cube doubleIsManifold doubleHomology
    selfDominationExists

/-- The same with a smooth manifold. -/
theorem smoothDegreeOneAnswer : SmoothDegreeOneAnswer :=
  smoothDegreeOneAnswer_of_parts exists_domain exists_cube doubleIsManifold doubleHomology
    selfDominationExists doubleIsSmooth

/-- **The answer to Problem 5.26 of Kirby's list is no.** -/
theorem not_kirbyProblem526 : ¬ KirbyProblem526 :=
  degreeOneAnswer.not_kirbyProblem526

end GroupApproximation.HopfDegreeOne
