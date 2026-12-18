/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Paths
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Functions of trees that change little under rotations

Every plane binary tree with `i` inner nodes gets the weight `4 ^ (-(i + 1))`; the weights of all
trees have the sum `1 / 2`. `ProfilesExist` says that for every `R ≥ 2` there is a function `ψ ≥ 0` of
trees with mean 1 and mean square at most `R` for these weights, whose squared changes under all
rotations and joins are at most of the order `R ^ (-β)`, for a fixed `β > 0`.

From such functions follows a relaxation time of order at least `n ^ (3/2 + ε)`. This file has only
the definitions and the statement.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset Filter Topology
open scoped BinaryTree

/-- The weighted sum of `F` over the trees with `i` inner nodes. -/
noncomputable def level (F : BinaryTree Unit → ℝ) (i : ℕ) : ℝ :=
  (∑ t ∈ trees i, F t) / 4 ^ (i + 1)

/-- `t'` arises from `t` when the two branches at one node are exchanged. -/
inductive Swap : BinaryTree Unit → BinaryTree Unit → Prop
  | root (l r : BinaryTree Unit) : Swap (l △ r) (r △ l)
  | left {l l' : BinaryTree Unit} (r : BinaryTree Unit) (h : Swap l l') : Swap (l △ r) (l' △ r)
  | right (l : BinaryTree Unit) {r r' : BinaryTree Unit} (h : Swap r r') : Swap (l △ r) (l △ r')

/-- `ψ` has mean 1, mean square at most `R`, and squared changes of at most `D` in the sum. (All
three are written for the weights with the sum `1 / 2`.) The condition `swap` is only needed for
cladograms, where the two branches at a node have no order. -/
structure IsProfile (R D : ℝ) (ψ : BinaryTree Unit → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ ψ t
  swap : ∀ t t', Swap t t' → ψ t = ψ t'
  mean : Tendsto (fun M => ∑ i ∈ range M, level ψ i) atTop (𝓝 (1 / 2))
  square : ∀ M, ∑ i ∈ range M, level (fun t => ψ t ^ 2) i ≤ R / 2
  change : ∀ M, ∑ i ∈ range M, level (fun t => inside ψ t + 2 * join ψ t) i ≤ D

/-- For every `R ≥ 2` there is a profile whose changes are at most of the order `R ^ (-β)`. -/
def ProfilesExist : Prop :=
  ∃ β C : ℝ, 0 < β ∧ ∀ R : ℝ, 2 ≤ R → ∃ ψ : BinaryTree Unit → ℝ, IsProfile R (C * R ^ (-β)) ψ

end SlowWalksOnTriangulations
