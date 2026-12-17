/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kun.KunAsymptoticRemoval
public import SoficSectionConjecture.Library.Kun.KunIndicatorRounding

/-!
# Small-boundary output after removal

After G. Kun, *On sofic approximations of Property (T) groups* (arXiv:1606.04471).
-/

@[expose] public noncomputable section

namespace GroupApproximation
namespace KunSmallBoundary

open KazhdanFiniteModel
open KazhdanGNS
open KunRemoval
open KunRounding
open KunIndicatorRounding
open FiniteMultiGraph
open scoped symmDiff

variable {G : Type} [Group G]

/-- Common boundary coefficient for the two removal alternatives. -/
def boundaryCoefficient (S : Finset G) (α c' : ℝ) : ℝ :=
  max (4 * (S.card : ℝ) ^ 2 * α) (8 * (S.card : ℝ) ^ 2 * c')

/-- Parameter for the small-initial-displacement alternative. -/
noncomputable def boundaryAlpha (S : Finset G) (target : ℝ) : ℝ :=
  target ^ 2 / (216 * (S.card : ℝ) ^ 2)

/-- Parameter for the contracted-displacement alternative. -/
noncomputable def boundaryContraction (S : Finset G) (target : ℝ) : ℝ :=
  target ^ 2 / (432 * (S.card : ℝ) ^ 2)

omit [Group G] in
theorem boundaryAlpha_pos (S : Finset G) (hS : S.Nonempty)
    {target : ℝ} (htarget : 0 < target) :
    0 < boundaryAlpha S target := by
  unfold boundaryAlpha
  have hcard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  positivity

omit [Group G] in
theorem boundaryContraction_pos (S : Finset G) (hS : S.Nonempty)
    {target : ℝ} (htarget : 0 < target) :
    0 < boundaryContraction S target := by
  unfold boundaryContraction
  have hcard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  positivity

omit [Group G] in
/-- The chosen parameters force the common squared-boundary coefficient below
the requested boundary-ratio target. -/
theorem boundaryCoefficient_lt (S : Finset G) (hS : S.Nonempty)
    {target : ℝ} (htarget : 0 < target) :
    boundaryCoefficient S (boundaryAlpha S target)
        (boundaryContraction S target) < target ^ 2 / 27 := by
  have hcard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  rw [boundaryCoefficient, max_lt_iff]
  constructor
  · unfold boundaryAlpha
    field_simp
    nlinarith [sq_pos_of_pos htarget]
  · unfold boundaryContraction
    field_simp
    nlinarith [sq_pos_of_pos htarget]

/-- Convert the normalized squared estimate into the requested linear
boundary ratio. -/
theorem boundary_lt_of_coefficient_lt
    {b m : ℕ} {coefficient target : ℝ} (hm : 0 < m)
    (htarget : 0 < target)
    (hbound : ((1 : ℝ) / 3) * ((2 : ℝ) / 3 - (1 : ℝ) / 3) ^ 2 *
      (b : ℝ) ^ 2 ≤ coefficient * (m : ℝ) ^ 2)
    (hcoefficient : coefficient < target ^ 2 / 27) :
    (b : ℝ) < target * m := by
  have hmReal : (0 : ℝ) < m := by exact_mod_cast hm
  have hscaled : coefficient * (m : ℝ) ^ 2 <
      (target ^ 2 / 27) * (m : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hcoefficient (sq_pos_of_pos hmReal)
  have hsquares : (b : ℝ) ^ 2 < (target * m) ^ 2 := by
    norm_num at hbound
    nlinarith
  exact (sq_lt_sq₀ (by positivity)
    (mul_nonneg htarget.le hmReal.le)).mp hsquares

end KunSmallBoundary
end GroupApproximation
