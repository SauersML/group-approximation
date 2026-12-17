/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of `BridsonQuestion116/Challenge.lean`

The shared block repeats the definitions of the Challenge byte for byte, because the Challenge may import nothing but Mathlib
and nothing may import the Challenge.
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

end BridsonQuestion116
