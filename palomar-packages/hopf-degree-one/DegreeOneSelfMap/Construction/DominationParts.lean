/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Detect
public import DegreeOneSelfMap.Construction.Domination
public import DegreeOneSelfMap.Construction.Spheres
public import DegreeOneSelfMap.Construction.Tietze
public import DegreeOneSelfMap.Construction.Triangulate

/-!
# A finite complex that dominates itself

`Domination` derives `SelfDominationExists` from four statements on complexes of presentations.  All
four are proved: `productSplits`, `PresData.tietzeEquivalence`, `triangulable` and, here,
`letterDetected`.  So `SelfDominationExists` holds, and nothing is assumed (`selfDominationExists`).
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

/-- A letter that is not trivial in some group in which the relators hold gives a loop that is not
homotopic to the constant one. -/
theorem letterDetected : LetterDetected := by
  intro S R Q _ rel φ hrel s hs
  exact PC.loop_not_homotopic_refl φ hrel hs

/-- A finite simplicial complex that dominates itself by a map that kills a loop. -/
theorem selfDominationExists : SelfDominationExists :=
  selfDominationExists_of_parts productSplits PresData.tietzeEquivalence triangulable letterDetected

end DegreeOneSelfMap.Construction
