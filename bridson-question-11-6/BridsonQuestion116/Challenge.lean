/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A finitely generated group that is quasi-isometric to its product with the integers

M. Bestvina, *Questions in Geometric Group Theory*, Question 11.6 (version of August 2000, page 18; version of July 2004,
page 19), attributed there to M. Bridson, verbatim:

> Is G×Z quasi-isometric to G for G =Thompson's group? Any f.g. group?

The first theorem below answers the second part: **yes**, there is such a group.

We read the second part as "Is there any finitely generated group `G` that is quasi-isometric to `G × ℤ`?" Read as "Is this
so for every finitely generated group?" the answer is no, already for the trivial group. The first part, on Thompson's group,
stays open. Nothing here is about it.

The second theorem says more. There is a bijection between `G` and `G × ℤ^n`, for every `n`, that changes distances at most
by a constant factor, although the two groups are not isomorphic for `n ≥ 1`. (No finitely generated group is isomorphic to its
product with `ℤ^n`.) The third theorem is the reason. It is a general statement and can be used for other groups.

## The statement in words

* **Word metric** (`wordDist`): the distance of `g` and `h` is the least number of factors from `S` and `S⁻¹` in a product
  with the value `g⁻¹ h`.
* **Quasi-isometric** (`QuasiIsometric`): for word metrics of finite generating sets there is a map that keeps distances up
  to a factor and a constant and comes near every point.
* **Bilipschitz equivalent** (`BilipschitzEquivalent`): the groups are finitely generated, and there is a bijection that
  changes the word metrics of all finite generating sets at most by a constant factor.
* **Swallowable** (`IsSwallowable`): the group has three elements with two properties that are written out there.
* `Multiplicative ℤ` is the group of the integers, with the addition written as a multiplication, and
  `Fin n → Multiplicative ℤ` is `ℤ^n`. `G ≃* H` is the type of isomorphisms, `IsEmpty` says that there is none, and
  `Nonempty` says that there is one.

## Scope

* The first two theorems say that such a group exists. They do not name the group.
* The groups live in `Type`. This is no restriction, since finitely generated groups are countable.
* The theorems do not say that `G` is finitely presented. The group in the proof is not. This remark is not proved in Lean.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* AI agents, directed by Sauers, found the proof and wrote this file. No human expert has reviewed it.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BridsonQuestion116/Challenge.lean` and `BridsonQuestion116/Defs.lean`)

set_option autoImplicit false

namespace BridsonQuestion116

/-- The word length of `g` for the set `S`: the least number of factors in a product of elements of `S` and of their
inverses that is equal to `g`. (It is `0` if there is no such product. This does not happen if `S` generates the group.) -/
noncomputable def wordLength {G : Type*} [Group G] (S : Set G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length = n}

/-- The word metric of `S`. Multiplication from the left does not change it. -/
noncomputable def wordDist {G : Type*} [Group G] (S : Set G) (g h : G) : ℕ :=
  wordLength S (g⁻¹ * h)

/-- `f` is a quasi-isometry for the distances `dX` and `dY`: it keeps distances up to a factor `A` and a constant `B`, and
every point of `Y` is at distance at most `B` from a point `f x`. -/
def IsQuasiIsometry {X Y : Type*} (dX : X → X → ℕ) (dY : Y → Y → ℕ) (f : X → Y) : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
    (∀ x x' : X, (dX x x' : ℝ) / A - B ≤ dY (f x) (f x') ∧ (dY (f x) (f x') : ℝ) ≤ A * dX x x' + B) ∧
    ∀ y : Y, ∃ x : X, (dY (f x) y : ℝ) ≤ B

/-- Two groups are quasi-isometric: they have finite generating sets `S` and `T` and a quasi-isometry for the two word
metrics. It does not matter which finite generating sets one takes, because two word metrics of one group differ at most by
a constant factor. -/
def QuasiIsometric (G H : Type*) [Group G] [Group H] : Prop :=
  ∃ (S : Finset G) (T : Finset H), Subgroup.closure (S : Set G) = ⊤ ∧ Subgroup.closure (T : Set H) = ⊤ ∧
    ∃ f : G → H, IsQuasiIsometry (wordDist (S : Set G)) (wordDist (T : Set H)) f

/-- Two groups are bilipschitz equivalent: they are finitely generated, and there is a bijection `e` such that for all finite
generating sets `S` and `T` the distances of `x, y` and of `e x, e y` differ at most by a constant factor `C`. -/
def BilipschitzEquivalent (G H : Type*) [Group G] [Group H] : Prop :=
  Group.FG G ∧ Group.FG H ∧ ∃ e : G ≃ H, ∀ (S : Finset G) (T : Finset H),
    Subgroup.closure (S : Set G) = ⊤ → Subgroup.closure (T : Set H) = ⊤ →
      ∃ C : ℕ, ∀ x y : G,
        wordDist (T : Set H) (e x) (e y) ≤ C * wordDist (S : Set G) x y ∧
          wordDist (S : Set G) x y ≤ C * wordDist (T : Set H) (e x) (e y)

/-- A condition under which a finitely generated group `H` is a direct factor of a finitely generated group `P` with
`P ≃* H × P`. There are three elements `g`, `s`, `h` such that `h` commutes with `g s g⁻¹`, `g² s g⁻²`, `g³ s g⁻³` and so on,
but the commutator of `s` and `h` generates `H` as a normal subgroup. -/
def IsSwallowable (H : Type*) [Group H] : Prop :=
  ∃ g s h : H, (∀ i : ℕ, 1 ≤ i → h * (g ^ i * s * (g ^ i)⁻¹) = g ^ i * s * (g ^ i)⁻¹ * h) ∧
    Subgroup.normalClosure {s * h * s⁻¹ * h⁻¹} = ⊤

-- END SHARED BLOCK

/-- **There is a finitely generated group that is quasi-isometric to its product with the integers.** This answers the
second part of Bridson's question. -/
theorem exists_quasiIsometric_prod_int :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ QuasiIsometric G (G × Multiplicative ℤ) := by
  sorry

/-- **From far away `G` looks like `G × ℤ^n` for every `n`.** There is a finitely generated group `G` that is bilipschitz
equivalent to `G × ℤ^n` for every `n`. Algebra tells the groups apart: `G` is not isomorphic to `G × ℤ^n` for any `n ≥ 1`. (No
finitely generated group is.) -/
theorem exists_bilipschitzEquivalent_prod_int_pow :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧
      (∀ n : ℕ, BilipschitzEquivalent G (G × (Fin n → Multiplicative ℤ))) ∧
      ∀ n : ℕ, 0 < n → IsEmpty (G ≃* G × (Fin n → Multiplicative ℤ)) := by
  sorry

/-- **How to absorb a factor.** Let `A` be bilipschitz equivalent to `B × C` (so all three groups are finitely generated), and
let `A` and `B` be swallowable. Then there is a finitely generated group `G` that is isomorphic to `A × G` and to `B × G`, and so
it is bilipschitz equivalent to `G × C`. Nothing more is asked of `C`. -/
theorem exists_bilipschitzEquivalent_prod {A B C : Type} [Group A] [Group B] [Group C]
    (hA : IsSwallowable A) (hB : IsSwallowable B)
    (h : BilipschitzEquivalent A (B × C)) :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Nonempty (G ≃* A × G) ∧ Nonempty (G ≃* B × G) ∧
      BilipschitzEquivalent G (G × C) := by
  sorry

end BridsonQuestion116
