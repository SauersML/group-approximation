import GroupApproximation.Tiles.Statement
import Mathlib.Data.ENat.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# How many elements must be added to get a tile?  The statements

A *tile* of a group `G` is a finite set `T` such that `G` is a disjoint union of translates `c T` (`IsTile`).  Take any
nonempty finite set in `G`, and add a few elements such that it becomes a tile.  How many elements must be added in the
worst case?  This number is the *completion number* of `G`.  It is `∞` if no fixed number is enough.

This file contains only definitions.  The proofs are in `CompletionAnswer.lean`.

* `FiniteNormalSubgroupsCostAtLeastTheirOrder`: if `K` is a finite normal subgroup of a group `G` with at least three
  cosets, then the completion number of `G` is at least the order of `K`.
* `ModularGroupNeedsTwo`: the completion number of the matrix group `SL₂(ℤ)` is `2`.
* `ProjectiveModularGroupNeedsOne`: the completion number of `PSL₂(ℤ)`, which is `SL₂(ℤ)` modulo its center `{1, -1}`,
  is `1`.
* `FreeGroupsNeedOne`: the completion number of every free group with at least two free generators is `1`.
* `FiniteFactorsCostTheirOrder`: the completion number of `F₂ × K` is the order of `K`, for every finite group `K`.  So
  every number from `1` on is a completion number.

The first statement is part 1 of the page `completing-finite-sets-counts-direct-factors` of this repository, and the
other four are examples from it.  Not stated here are its other general theorems: commuting directions cost more (part 2),
and the completion number is exactly `|K| + n - 1` if `G / K` is a product of `n` groups from a large class (part 3).
Also not stated: products of several free groups, the groups in which no fixed number is enough, and parts 5 and 6.

The number `1` for free groups and for `PSL₂(ℤ)` is due to MacManus and Mineh (arXiv:2401.09545), who credit the idea to
Akhmedov.
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles

universe u

/-- Every nonempty finite subset of `G` becomes a tile if one adds at most `k` suitable elements. -/
def CompletesWith (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∀ F : Finset G, F.Nonempty → ∃ T : Finset G, F ⊆ T ∧ T.card ≤ F.card + k ∧ IsTile T

/-- The *completion number* of `G`: the smallest `k` such that every nonempty finite subset of `G` becomes a tile if one
adds at most `k` suitable elements.  It is `∞` if there is no such `k`. -/
noncomputable def completionNumber (G : Type*) [Group G] : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = k ∧ CompletesWith G n}

/-- A finite normal subgroup `K` with at least three cosets costs at least its order. -/
def FiniteNormalSubgroupsCostAtLeastTheirOrder : Prop :=
  ∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal] [Finite K],
    (∃ a b : G ⧸ K, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b) → (Nat.card K : ℕ∞) ≤ completionNumber G

/-- The completion number of `SL₂(ℤ)` is `2`. -/
def ModularGroupNeedsTwo : Prop := completionNumber (Matrix.SpecialLinearGroup (Fin 2) ℤ) = 2

/-- The completion number of `PSL₂(ℤ)` is `1`. -/
def ProjectiveModularGroupNeedsOne : Prop := completionNumber (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) = 1

/-- The completion number of a free group with at least two free generators is `1`. -/
def FreeGroupsNeedOne : Prop := ∀ (α : Type u) [Nontrivial α], completionNumber (FreeGroup α) = 1

/-- The completion number of `F₂ × K` is the order of `K`, for every finite group `K`. -/
def FiniteFactorsCostTheirOrder : Prop :=
  ∀ (K : Type u) [Group K] [Finite K], completionNumber (FreeGroup (Fin 2) × K) = Nat.card K

end GroupApproximation.Tiles
