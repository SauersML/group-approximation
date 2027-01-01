/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Algebra.HyperbolicGroup
public import QuaternionicCayleyMERigidity.Taut.Frame.Statement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Quaternion

/-!
# From integrable couplings to all couplings of a lattice with property (T)

Two statements, and the way from Theorem 1 to Theorem 2 with them:

* `HyperbolicStatement`: a torsion-free cocompact lattice is a hyperbolic group. It is proved in
  `Hyperbolic/Main.lean`.
* `KazhdanStatement`: an ergodic coupling of a hyperbolic group that has property (T) with itself is
  integrable. It is proved in `Integrable/Final.lean`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped Quaternion

namespace QuaternionicCayleyMERigidity.Lib.Taut

universe u v

/-- A torsion-free cocompact lattice is a hyperbolic group: some finite symmetric generating set has a
word metric with Gromov's four-point condition. -/
def HyperbolicStatement (K : Type u) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] (n : ℕ) : Prop :=
  1 ≤ n → ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ → Hyperbolic.IsHyperbolicGroup Γ

/-- An ergodic coupling of a hyperbolic group that has property (T) with itself is integrable. -/
def KazhdanStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ], HasKazhdanPropertyT.{u, u} Γ → Hyperbolic.IsHyperbolicGroup Γ →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → IsIntegrable Γ Γ m

/-- Theorem 2 for ergodic couplings follows from Theorem 1 and the two statements. -/
theorem theoremTwo_of_theoremOne (h1 : TheoremOne.{0, v})
    (ho : ∀ n : ℕ, OrientedAction ℍ[ℝ] n) (hh : ∀ n : ℕ, HyperbolicStatement ℍ[ℝ] n)
    (hk : KazhdanStatement.{0, v}) : TheoremTwo.{v} := by
  intro n hn Γ hΓ hT Ω _ _ _ m hc he
  have hi : IsIntegrable Γ Γ m := hk Γ hT (hh n (by omega) Γ hΓ) Ω m hc he
  refine h1 ℍ[ℝ] n hn ?_ Γ hΓ (fun g => ho n g.1) Ω m hc he hi
  rw [Quaternion.finrank_eq_four]
  omega

end QuaternionicCayleyMERigidity.Lib.Taut
