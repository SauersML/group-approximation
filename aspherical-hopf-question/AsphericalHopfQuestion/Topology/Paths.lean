/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Topology.Spheres

/-!
# The boundary of a path

A path is a singular simplex of dimension one, and its boundary is the end minus the start.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory AlgebraicTopology Limits

namespace AsphericalHopfQuestion.Singular

open AffineBarycentricSubdivision

variable {X : TopCat.{0}}

/-- The singular simplex of dimension one of a path. -/
def pathSimplex {a b : X} (p : Path a b) : singularSimplices X 1 :=
  continuousMapAsSingularSimplex X 1
    (p.toContinuousMap.comp
      (⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ :
        C(Delta 1, unitInterval)))

/-- The face opposite to the first vertex is the end of the interval. -/
theorem interval_coface_zero (y : Delta 0) :
    stdSimplexHomeomorphUnitInterval (cofaceTop 0 0 y) = 1 := by
  have h0 : (cofaceTop 0 0 y : Fin 2 → ℝ) 0 = 0 := cofaceTop_apply_base 0 0 y
  have h : (cofaceTop 0 0 y : Fin 2 → ℝ) 0 + (cofaceTop 0 0 y : Fin 2 → ℝ) 1 = 1 :=
    (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one (cofaceTop 0 0 y))
  rw [h0, zero_add] at h
  exact Subtype.ext h

/-- The face opposite to the second vertex is the start of the interval. -/
theorem interval_coface_one (y : Delta 0) :
    stdSimplexHomeomorphUnitInterval (cofaceTop 0 1 y) = 0 :=
  Subtype.ext (cofaceTop_apply_base 0 1 y)

theorem face_zero_pathSimplex {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 0 (pathSimplex p) = pointSimplex X b := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, pathSimplex, asContinuousMap_asSimplex, pointSimplex,
    asContinuousMap_asSimplex]
  apply ContinuousMap.ext
  intro y
  exact (congrArg p (interval_coface_zero y)).trans p.target

theorem face_one_pathSimplex {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 1 (pathSimplex p) = pointSimplex X a := by
  apply singularSimplices_ext
  rw [faceSimplex_continuousMap, pathSimplex, asContinuousMap_asSimplex, pointSimplex,
    asContinuousMap_asSimplex]
  apply ContinuousMap.ext
  intro y
  exact (congrArg p (interval_coface_one y)).trans p.source

/-- The boundary of a path is its end minus its start. -/
theorem boundary_pathSimplex {a b : X} (p : Path a b) :
    (singularBoundary ℤ X 0).hom (chainGenerator ℤ X 1 (pathSimplex p))
      = chainGenerator ℤ X 0 (pointSimplex X b) - chainGenerator ℤ X 0 (pointSimplex X a) := by
  rw [singularBoundary_one, face_zero_pathSimplex, face_one_pathSimplex]

end AsphericalHopfQuestion.Singular

end
