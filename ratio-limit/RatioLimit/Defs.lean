/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The definitions of the statement

The shared block repeats the definitions of `RatioLimit/Challenge.lean` byte for byte: the registry
compares the two versions constant by constant, and the Challenge may import nothing but Mathlib.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `RatioLimit/Challenge.lean` and `RatioLimit/Defs.lean`)

set_option autoImplicit false

open Filter Topology

namespace RatioLimit

variable {G : Type*} [Group G]

/-- `μ` is a finitely supported probability measure on `G` whose support generates `G` as a
semigroup. (Such a group is finitely generated, hence countable.) -/
structure IsStepLaw (μ : G → ℝ) : Prop where
  /-- No step has a negative probability. -/
  nonneg : ∀ g, 0 ≤ μ g
  /-- Only finitely many steps are possible. -/
  finite_support : (Function.support μ).Finite
  /-- The probabilities have sum `1`. -/
  sum_eq_one : ∑ᶠ g, μ g = 1
  /-- Every element of `G` is a product of one or more possible steps. -/
  generates : Subsemigroup.closure (Function.support μ) = ⊤

/-- The random walk induced by `μ`: the stochastic matrix `P_{x,y} = μ (x⁻¹ y)`. -/
def transition (μ : G → ℝ) (x y : G) : ℝ := μ (x⁻¹ * y)

open Classical in
/-- The `n`-step transition probabilities, that is, the entries of the matrix power `P^n`:
`P^0` is the identity matrix, and `P^(n+1)_{x,y} = ∑_z P^n_{x,z} P_{z,y}`. (If `μ` has finite
support, only finitely many `z` contribute.) -/
noncomputable def stepProb (μ : G → ℝ) : ℕ → G → G → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑ᶠ z, stepProb μ n x z * transition μ z y

/-- The walk is aperiodic: the only common divisor of all times `n ≥ 1` with `P^n_{x,x} > 0`
is `1`. -/
def IsAperiodic (μ : G → ℝ) : Prop :=
  ∀ x : G, ∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → 0 < stepProb μ n x x → d ∣ n) → d = 1

/-- The strong ratio limit property (SRLP): for all `x, y, z` the quotients
`P^m_{x,y} / P^m_{z,y}` converge as `m → ∞`. -/
def StrongRatioLimitProperty (μ : G → ℝ) : Prop :=
  ∀ x y z : G, ∃ L : ℝ, Tendsto (fun m : ℕ => stepProb μ m x y / stepProb μ m z y) atTop (𝓝 L)

-- END SHARED BLOCK

end RatioLimit
