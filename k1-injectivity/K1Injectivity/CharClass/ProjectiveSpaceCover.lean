/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceSphere

/-! # The Mayer–Vietoris cover of complex projective space -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

/-- Complex projective `d`-space, as an object of `TopCat.{0}`.  The carrier is
the projection model `CP d`.  Marked `@[reducible]` so that the coercion
`↥(CPtop d) → CP d` used implicitly throughout this file (e.g. in `coe_chartOpen`)
unfolds during the "instances"-level transparency that coercion insertion uses;
a plain `def` here blocks exactly that unfolding. -/
@[reducible]
noncomputable def CPtop (d : ℕ) : TopCat.{0} := TopCat.of (CP d)

/-- The affine chart `{x : entry x 0 0 ≠ 0}` of `ℂP^{d+1}`, as an open set. -/
def chartOpen (d : ℕ) : Opens (CPtop (d + 1)) :=
  ⟨chartSet (d + 1), isOpen_chartSet⟩

/-- The complement of the base point of `ℂP^{d+1}`, as an open set. -/
def punctOpen (d : ℕ) : Opens (CPtop (d + 1)) :=
  ⟨punctured d, isOpen_punctured⟩

@[simp] theorem coe_chartOpen (d : ℕ) : ↑(chartOpen d) = chartSet (d + 1) := rfl

@[simp] theorem coe_punctOpen (d : ℕ) : ↑(punctOpen d) = punctured d := rfl

/-- **The two opens cover.** -/
theorem chartOpen_sup_punctOpen (d : ℕ) : chartOpen d ⊔ punctOpen d = ⊤ := by
  refine Opens.ext ?_
  rw [Opens.coe_sup, Opens.coe_top, coe_chartOpen, coe_punctOpen]
  exact union_eq_univ d

/-- **The chart is contractible.**  It is homeomorphic to `ℂ^{d+1}`. -/
theorem contractibleSpace_chartOpen (d : ℕ) : ContractibleSpace ↥(chartOpen d) :=
  contractibleSpace_chartSet (d + 1)

/-- **The punctured projective space is the hyperplane.**  `ℂP^{d+1} ∖ {pt}`
deformation retracts onto `ℂP^d`. -/
noncomputable def punctOpenHomotopyEquiv (d : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(punctOpen d) (CPtop d) :=
  punctureHomotopyEquiv d

/-- **The intersection is an odd sphere.**  The chart minus its origin is
`ℂ^{d+1} ∖ {0} ≃ S^{2d+1}`. -/
noncomputable def interSphereHomotopyEquiv (d : ℕ) :
    ContinuousMap.HomotopyEquiv ↥(chartOpen d ⊓ punctOpen d)
      (TopCat.of ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (d + 1)))) 1)) :=
  interHomotopyEquivSphere d

/-- **The base case.**  `ℂP^0` is a single point. -/
instance subsingleton_CPtop_zero : Subsingleton ↥(CPtop 0) :=
  subsingleton_CP_zero

instance nonempty_CPtop (d : ℕ) : Nonempty ↥(CPtop d) :=
  CP.instNonempty d

instance compactSpace_CPtop (d : ℕ) : CompactSpace ↥(CPtop d) :=
  CP.instCompactSpace d

end CharClass
end K1Injectivity
