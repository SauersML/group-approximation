/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Kazhdan.Kazhdan
public import QuaternionicCayleyMERigidity.Taut.Frame.Defs
public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import QuaternionicCayleyMERigidity.Taut.Model.Metric

/-!
# Rigidity of couplings of lattices in the isometry groups of hyperbolic spaces: the statements

`Hyp K n` is the hyperbolic space of dimension `n` over `K`, the real numbers, the complex numbers or
the quaternions; its real dimension is `N = n * finrank ℝ K`. `hypGroup K n` is the group `O(n,1)`,
`U(n,1)` or `Sp(n,1)`, which acts on it. `Γ` is a torsion-free cocompact lattice in this group.

`TheoremOne` and `TheoremTwo` are definitions of propositions. They are proved in other files:
`theoremOne` in `Frame/Main.lean` and `theoremTwo` in `Frame/MainTwo.lean`.

* `TheoremOne`: let `N ≥ 4`. Every integrable ergodic coupling of `Γ` with itself is given by
  isometries of the hyperbolic space. No theorem of the literature is a hypothesis.
* `TheoremTwo`: for the quaternions and `n ≥ 2` the coupling still has to be ergodic, but it need not
  be integrable, if `Γ` has Kazhdan's property (T). Every lattice in `Sp(n,1)`, `n ≥ 2`, has this
  property by a theorem of B. Kostant. Here it is a hypothesis; it is proved in `Taut/Kazhdan/Main`,
  and `Frame/Quaternionic` has the theorem without it.

For real hyperbolic spaces `TheoremOne` is due to U. Bader, A. Furman and R. Sauer
(arXiv:1006.5193, Theorem B), who also have `N = 3`.

The hypothesis `2 ≤ n` excludes only the quaternionic line, which is the real hyperbolic space of
dimension 4 with another scale. The hypothesis `OrientedInChart` says that `Γ` preserves the
orientation. It holds for all lattices over the complex numbers and the quaternions; over the real
numbers it says that `Γ` acts through the identity component of the isometry group.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut

universe u v

/-- **Theorem 1.** Let `n ≥ 2` and let the real dimension be at least 4. Every integrable ergodic coupling
with itself of a torsion-free cocompact lattice that preserves the orientation is given by isometries of
the hyperbolic space. -/
def TheoremOne : Prop :=
  ∀ (K : Type u) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
    (n : ℕ), 2 ≤ n → 4 ≤ n * Module.finrank ℝ K →
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
    OrientedInChart Γ (Hyp.val : Hyp K n → V K n) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → IsIntegrable Γ Γ m →
      IsGivenByIsometries Γ Γ (Hyp K n) m

/-- **Theorem 2 for ergodic couplings.** Every ergodic coupling of a torsion-free cocompact lattice in
`Sp(n,1)`, `n ≥ 2`, that has Kazhdan's property (T), with itself is given by isometries of the
quaternionic hyperbolic space. -/
def TheoremTwo : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  ∀ Γ : Subgroup (hypGroup ℍ[ℝ] n), IsUniformLattice Γ → HasKazhdanPropertyT.{0, 0} Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → IsGivenByIsometries Γ Γ (Hyp ℍ[ℝ] n) m

end QuaternionicCayleyMERigidity.Lib.Taut
