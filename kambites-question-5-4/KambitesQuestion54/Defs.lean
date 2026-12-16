/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# The definitions of the Challenge

The shared block repeats the definitions of `KambitesQuestion54/Challenge.lean` byte for byte: the registry
compares the two files constant by constant, and the Challenge may import nothing but Mathlib.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `KambitesQuestion54/Challenge.lean` and `KambitesQuestion54/Defs.lean`)

set_option autoImplicit false

namespace KambitesQuestion54

/-- The proportion of the elements of a finite set `X` that lie in `s`. -/
noncomputable def proportion {X : Type*} (s : Set X) : ℝ :=
  (s.ncard : ℝ) / Nat.card X

/-- A `(K, ε)`-action of a monoid `M` on a finite set `X` (Section 2 of the paper). -/
structure IsApproxAction {M : Type*} [Monoid M] (K : Finset M) (ε : ℝ) {X : Type*}
    (act : M → X → X) : Prop where
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g ∈ K, ∀ h ∈ K, 1 - ε ≤ proportion {x | act g (act h x) = act (g * h) x}
  separated : ∀ g ∈ K, ∀ h ∈ K, g ≠ h → proportion {x | act g x = act h x} ≤ ε

/-- A monoid `M` is sofic if for every finite `K ⊆ M` and every `ε > 0` it has a `(K, ε)`-action on some
finite nonempty set. -/
def IsSoficMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ (K : Finset M) (ε : ℝ), 0 < ε →
    ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (act : M → X → X), IsApproxAction K ε act

/-- The two-sided ideal `M x M`. -/
def twoSidedIdeal {M : Type*} [Monoid M] (x : M) : Set M :=
  {z | ∃ a b : M, a * x * b = z}

/-- Green's relation `J`: two elements are related if they generate the same two-sided ideal. -/
def JRel {M : Type*} [Monoid M] (x y : M) : Prop :=
  twoSidedIdeal x = twoSidedIdeal y

-- END SHARED BLOCK

end KambitesQuestion54
