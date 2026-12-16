/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Degree
public import DegreeOneSelfMap.Construction.Detect
public import DegreeOneSelfMap.Construction.Domain
public import DegreeOneSelfMap.Construction.Domination
public import DegreeOneSelfMap.Construction.Double
public import DegreeOneSelfMap.Construction.Smooth
public import DegreeOneSelfMap.Construction.Spheres
public import DegreeOneSelfMap.Construction.Triangulate

/-!
# A self-map of degree one that is not injective on the fundamental group

The parts are put together.  Nothing is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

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

/-- **A closed orientable smooth manifold with a self-map of degree one that is not a homotopy
equivalence,** in every sufficiently large dimension. -/
theorem smoothDegreeOneAnswer : SmoothDegreeOneAnswer :=
  smoothDegreeOneAnswer_of_parts exists_domain exists_cube doubleIsManifold doubleHomology
    selfDominationExists doubleIsSmooth

end DegreeOneSelfMap.Construction
