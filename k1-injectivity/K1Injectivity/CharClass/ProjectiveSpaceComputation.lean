/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.MayerVietorisSequence
public import K1Injectivity.CharClass.ProjectiveSpaceInputs
public import K1Injectivity.CharClass.ProjectiveSpaceRing

/-! # `H^*(ℂP^n; F₂)`, assembled -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory

noncomputable section

/-- **The mod-2 cohomology of complex projective space.**

By induction on `d`.  The base case is that `ℂP^0` is a point.  Each step is one
application of `hasCPCohomology_succ` to the cover of `ℂP^{d+1}` by the affine
chart, which is contractible, and the complement of the base point, which
deformation retracts onto `ℂP^d`; the two meet in `S^{2d+1}`. -/
theorem hasCPCohomology_CPtop
    (mv : ∀ d : ℕ, MVSequence (CPtop (d + 1)) (chartSpace d) (punctSpace d) (interSpace d))
    (hsum : ∀ (d : ℕ) (w : Hmod2 (interSpace d) 0),
      ∃ (a : Hmod2 (chartSpace d) 0) (b : Hmod2 (punctSpace d) 0),
        (mv d).resWU 0 a + (mv d).resWV 0 b = w)
    (d : ℕ) : HasCPCohomology (CPtop d) d := by
  induction d with
  | zero => exact hasCPCohomology_zero
  | succ d ih =>
    exact hasCPCohomology_succ (mv d) d
      (hasPointCohomology_chartSpace d)
      (hasCPCohomology_punctSpace d ih)
      (hasSphereCohomology_interSpace d)
      (hsum d)
      ⟨cohZeroEquiv (CPtop (d + 1))⟩

/-- **The degree-zero hypothesis, from counting alone.**

Every class of `H^0(W)` is a sum of restrictions from `H^0(U)` and `H^0(V)`, as
soon as all four of `H^0` of the ambient space, the two opens and the
intersection are lines.  No identification of the Mayer–Vietoris restrictions
with honest pullbacks is needed, which is what makes the projective-space
computation independent of that identification.

The argument is a count.  If restriction from `U` hits the generator of `H^0(W)`
we are done, and likewise for `V`.  Otherwise both restrictions kill their
generators, so exactness at `H^0(U) ⊕ H^0(V)` produces classes on the ambient
space restricting to `(gen, 0)` and to `(0, gen)`.  Both are nonzero, hence both
are *the* generator of `H^0(X)`, hence equal — but one restricts to the generator
of `H^0(U)` and the other to zero. -/
theorem exists_sum_eq_of_lines {X U V W : TopCat.{0}} (mv : MVSequence X U V W)
    (eX : Hmod2 X 0 ≃ₗ[ZMod 2] ZMod 2) (eU : Hmod2 U 0 ≃ₗ[ZMod 2] ZMod 2)
    (eV : Hmod2 V 0 ≃ₗ[ZMod 2] ZMod 2) (eW : Hmod2 W 0 ≃ₗ[ZMod 2] ZMod 2)
    (w : Hmod2 W 0) :
    ∃ (a : Hmod2 U 0) (b : Hmod2 V 0), mv.resWU 0 a + mv.resWV 0 b = w := by
  rcases eq_zero_or_eq_of_line eW (lineGen_ne_zero eW) w with hw | hw
  · exact ⟨0, 0, by rw [map_zero, map_zero, add_zero, hw]⟩
  subst hw
  rcases eq_zero_or_eq_of_line eW (lineGen_ne_zero eW) (mv.resWU 0 (lineGen eU)) with hU0 | hU0
  · rcases eq_zero_or_eq_of_line eW (lineGen_ne_zero eW) (mv.resWV 0 (lineGen eV)) with hV0 | hV0
    · -- both restrictions kill their generators; exactness gives two classes on `X`
      exfalso
      obtain ⟨x, hxU, hxV⟩ := (mv.exact_sum 0 (lineGen eU) 0).mp (by rw [hU0, map_zero])
      obtain ⟨x', hx'U, hx'V⟩ := (mv.exact_sum 0 0 (lineGen eV)).mp (by rw [hV0, map_zero])
      have hxne : x ≠ 0 := by
        intro h
        rw [h, map_zero] at hxU
        exact lineGen_ne_zero eU hxU.symm
      have hx'ne : x' ≠ 0 := by
        intro h
        rw [h, map_zero] at hx'V
        exact lineGen_ne_zero eV hx'V.symm
      have hxx : x = x' := by
        rw [eq_lineGen_of_ne_zero eX hxne, eq_lineGen_of_ne_zero eX hx'ne]
      rw [hxx, hx'U] at hxU
      exact lineGen_ne_zero eU hxU.symm
    · exact ⟨0, lineGen eV, by rw [map_zero, zero_add, hV0]⟩
  · exact ⟨lineGen eU, 0, by rw [map_zero, add_zero, hU0]⟩

/-- `H^0` of the punctured space is a line: it is homotopy equivalent to `ℂP^d`,
which is nonempty and path connected. -/
def punctCohZeroEquiv (d : ℕ) : Hmod2 (punctSpace d) 0 ≃ₗ[ZMod 2] ZMod 2 :=
  (pullEquivOfHomotopyEquiv (punctOpenHomotopyEquiv d) 0).symm.trans
    (cohZeroEquiv (CPtop d))

/-- **`H^*(ℂP^d; F₂)`, unconditionally.**  A line in `H^{2n}` for every `n ≤ d`,
and nothing in any other degree. -/
theorem hasCPCohomology_CP (d : ℕ) : HasCPCohomology (CPtop d) d :=
  hasCPCohomology_CPtop
    (fun d => mvSequence (chartOpen d) (punctOpen d) (chartOpen_sup_punctOpen d))
    (fun d w => exists_sum_eq_of_lines _ (cohZeroEquiv (CPtop (d + 1)))
      (hasPointCohomology_chartSpace d).1.some (punctCohZeroEquiv d)
      (hasSphereCohomology_interSpace d).1.some w) d

end

end CharClass
end K1Injectivity
