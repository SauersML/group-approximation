/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Finite models with many generators: the statements

Source: *A group without fixed price* (OpenAI, 5 October 2026), Proposition 5.2 (`RandomModels`)
and Theorem 7.1 (`RankBound`).  This file has definitions and statements only.  A `def ... : Prop`
is a statement, not a proof of it.

A *row system* is a map `c : T → Fin 100 → V`: the row `t` has the 100 columns `c t 0, ..., c t 99`.
It gives a group `RowGroup c` with one generator for each `v : V` and one relator for each row,
the product of the generators of its columns, in order.

Differences from the paper:
* The paper has one free group with the basis `a, u_1, ..., u_99`.  Here the free group has any finite
  basis `β`, and finitely many families `u k` of 99 different basis elements are treated at once, by the
  same permutations.  The paper is the case of one family.
* The paper uses right actions.  Here a basis element `b` acts by a permutation `σ b`, and the row of `v`
  is `v, σ (u 1) v, ..., σ (u 99) v`.  A word `g` acts by `FreeGroup.lift σ g`, so from the left.  The
  right action with the same `σ` has the same rows, and there `g` acts by `FreeGroup.lift σ g'`, where `g'`
  is `g` with its letters in reverse order.  `g ↦ g'` is a bijection of the free group that sends `1` to `1`,
  so the condition on the fixed points of all `g ≠ 1` together is the same for both.  Also, `g'` is the inverse
  of `φ g`, where `φ` is the automorphism that inverts each basis element, so `g'` and `φ g` have the same
  fixed points.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable.FixedPrice

open Filter Topology

universe u v

section Rows

variable {V : Type u} {T : Type v}

/-- The relator of the row `t`: the product of the generators of its 100 columns, in order. -/
def rowWord (c : T → Fin 100 → V) (t : T) : FreeGroup V :=
  (List.ofFn fun i => FreeGroup.of (c t i)).prod

/-- The group with generators `V` and the relators of all rows. -/
abbrev RowGroup (c : T → Fin 100 → V) : Type u :=
  PresentedGroup (Set.range (rowWord c))

/-- `N(S)`: the columns that occur in the rows of `S`. -/
def columns (c : T → Fin 100 → V) (S : Set T) : Set V :=
  {v | ∃ t ∈ S, ∃ i, c t i = v}

/-- Every nonempty set `S` of at most `α |V|` rows has more than `96 |S|` columns. -/
def Expands (α : ℝ) (c : T → Fin 100 → V) : Prop :=
  ∀ S : Set T, S.Finite → S.Nonempty → (S.ncard : ℝ) ≤ α * Nat.card V →
    96 * S.ncard < (columns c S).ncard

/-- A row is bad if it has a repeated column, or shares two different columns with another row. -/
def IsBad (c : T → Fin 100 → V) (t : T) : Prop :=
  ¬ Function.Injective (c t) ∨
    ∃ t', t' ≠ t ∧ ∃ x y, x ≠ y ∧ x ∈ Set.range (c t) ∧ y ∈ Set.range (c t) ∧
      x ∈ Set.range (c t') ∧ y ∈ Set.range (c t')

/-- The number of bad rows. -/
noncomputable def badCount (c : T → Fin 100 → V) : ℕ :=
  {t | IsBad c t}.ncard

end Rows

/-- The rows of a family of 99 permutations: the row of `v` is `v, τ 0 v, ..., τ 98 v`. -/
def modelRows {V : Type u} (τ : Fin 99 → Equiv.Perm V) (v : V) : Fin 100 → V :=
  Fin.cons v fun i => τ i v

/-- The constant `K = e^96 96^99 / 95^95` of Proposition 5.2. -/
noncomputable def modelConst : ℝ :=
  Real.exp 96 * 96 ^ 99 / 95 ^ 95

/-- **Proposition 5.2, for several families at once.**  There are permutations of larger and larger
finite sets, one for each basis element, such that each fixed word `g ≠ 1` has few fixed points, the rows
of each family expand, and few rows are bad. -/
def RandomModels : Prop :=
  ∀ (β κ : Type) [Finite β] [Finite κ] (u : κ → Fin 99 ↪ β) (α : ℝ),
    0 < α → α < 1 / 200 → modelConst * α ^ 3 < 1 / 2 →
    ∃ (n : ℕ → ℕ) (σ : ∀ j, β → Equiv.Perm (Fin (n j))),
      Tendsto n atTop atTop ∧
      (∀ g : FreeGroup β, g ≠ 1 →
        Tendsto (fun j => ({v | FreeGroup.lift (σ j) g v = v}.ncard : ℝ) / n j) atTop (𝓝 0)) ∧
      (∀ j k, Expands α (modelRows fun i => σ j (u k i))) ∧
      ∀ k, Tendsto (fun j => (badCount (modelRows fun i => σ j (u k i)) : ℝ) / n j) atTop (𝓝 0)

/-- **Theorem 7.1.**  A row system with as many rows as generators that expands and has few bad rows gives a
group that needs more than `α |V| / 100` generators. -/
def RankBound : Prop :=
  ∀ (V T : Type) [Finite V] [Finite T] (c : T → Fin 100 → V) (α : ℝ),
    Nat.card T = Nat.card V → 0 < α → α < 1 / 200 → 1 ≤ α * Nat.card V →
    100 * (badCount c : ℝ) ≤ α * Nat.card V → Expands α c →
    ∀ S : Finset (RowGroup c), Subgroup.closure (S : Set (RowGroup c)) = ⊤ →
      α * Nat.card V / 100 < S.card

/-- What the page on treeable groups needs from the two results, before Grushko's theorem: a bound for each
family by itself.  The page then adds up the ranks of a free product, and that is Grushko's theorem.  The
number `η` comes first, and does not depend on the basis or on the number of families. -/
def ModelsOfLargeRank : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ (β κ : Type) [Finite β] [Finite κ] (u : κ → Fin 99 ↪ β),
    ∃ (n : ℕ → ℕ) (σ : ∀ j, β → Equiv.Perm (Fin (n j))),
      Tendsto n atTop atTop ∧
      (∀ g : FreeGroup β, g ≠ 1 →
        Tendsto (fun j => ({v | FreeGroup.lift (σ j) g v = v}.ncard : ℝ) / n j) atTop (𝓝 0)) ∧
      ∀ j k, ∀ S : Finset (RowGroup (modelRows fun i => σ j (u k i))),
        Subgroup.closure (S : Set (RowGroup (modelRows fun i => σ j (u k i)))) = ⊤ →
          η * n j < S.card

end TreeableNotStronglyTreeable.FixedPrice
