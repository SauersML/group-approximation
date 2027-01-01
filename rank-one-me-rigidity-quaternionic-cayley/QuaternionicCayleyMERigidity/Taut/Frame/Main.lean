/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Hyp
public import QuaternionicCayleyMERigidity.Taut.Boundary.Hyp
public import QuaternionicCayleyMERigidity.Taut.Frame.Assembly
public import QuaternionicCayleyMERigidity.Taut.Frame.Two
public import QuaternionicCayleyMERigidity.Taut.Lattice.Hyp
public import QuaternionicCayleyMERigidity.Taut.Model.Hyp
public import QuaternionicCayleyMERigidity.Taut.Simplex.Hyp

/-!
# Integrable couplings of cocompact lattices in hyperbolic spaces are given by isometries

`theoremOne`: let `H` be the hyperbolic space of dimension `n ≥ 2` over the real numbers, the complex
numbers or the quaternions, of real dimension at least 4, and let `Γ` be a torsion-free cocompact
lattice in the group of the hyperbolic form that preserves the orientation. Then every integrable
ergodic coupling of `Γ` with itself is given by isometries of `H`. No theorem of the literature is a
hypothesis.

For the real numbers this follows from Theorem B of U. Bader, A. Furman and R. Sauer
(arXiv:1006.5193). The proof here is the same for all three kinds of scalars. It uses the barycentre
method of G. Besson, G. Courtois and S. Gallot. The plan, natural maps for couplings with bounded
minors of order one less than the dimension, is from A. Savini (arXiv:2003.05237, withdrawn by the
author in 2022); it follows Sungwoon Kim and Inkang Kim (arXiv:1205.4787), who treat representations.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut

universe u v

/-- The statement on maps with integrable minors, in the form used in `Frame/Assembly.lean`. -/
theorem integrableStatement (K : Type u) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ) :
    IntegrableStatement.{u, v} K n :=
  fun _ 𝓗 h𝓗 _ hΓ _ _ _ _ _ hc hi i _ hD =>
    Simplex.exists_integrable_family 𝓗 h𝓗.frame_eq hΓ hc hi i hD.measurableSet
      hD.isCompact_closure

/-- **Theorem 1.** Let `n ≥ 2` and let the real dimension be at least 4. Every integrable ergodic coupling
with itself of a torsion-free cocompact lattice that preserves the orientation is given by isometries of
the hyperbolic space. -/
theorem theoremOne : TheoremOne.{u, v} := by
  intro K _ _ _ _ n hn hN Γ hΓ hO Ω _ _ _ m hc he hi
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  exact isGivenByIsometries_of_pieces (hypSpaceExists K n) (Bary.hypBarycentreExists K n)
    (hypActionStatement K n) (Boundary.boundaryStatement K n) (degreeStatement K n)
    (integrableStatement K n) hn hN hΓ hO hc he hi

end QuaternionicCayleyMERigidity.Lib.Taut
