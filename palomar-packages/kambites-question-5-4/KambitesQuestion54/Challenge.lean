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
# Soficity of a monoid is not determined by the right action of its units

M. Kambites, *A large class of sofic monoids*, arXiv:1401.7248v1 (28 January 2014), Section 5, page 11,
Question 5.4 (Semigroup Forum 91 (2015), 282-294), verbatim:

> Let M and N be monoids, and assume that the J-class of the identity in each is a group. Suppose there
> is a bijection ρ : M → N which restricts to an isomorphism between the groups of units, and such that
> ρ(st) = ρ(s)ρ(t) whenever t is a unit in M. If M is sofic, must N also be sofic?

The theorem below answers it: **no**. In the example both monoids are finitely generated, and their group
of units is residually finite.

## Vocabulary

Monoids, units (`IsUnit`, `Mˣ`), isomorphisms of groups (`≃*`), `Monoid.FG` (finitely generated) and
`Group.ResiduallyFinite` are Mathlib's. The rest is defined in the shared block, after Sections 2 and 3 of
the paper.

* **Sofic** (`IsSoficMonoid`): for every finite `K ⊆ M` and every `ε > 0` there is a finite nonempty set on
  which `M` almost acts. The identity acts as the identity map; for `g, h ∈ K` the product `g h` acts as `h`
  followed by `g` at a proportion of at least `1 - ε` of the points; and two different elements of `K` agree
  at a proportion of at most `ε` of the points.
* **The J-class of the identity**: `JRel x 1` says that `x` and `1` generate the same two-sided ideal.

## Scope, mismatches and limitations

* "The J-class of the identity in each is a group" is stated as: the elements that are J-related to `1` are
  exactly the units. The two say the same. Every unit is J-related to `1`. If the J-class of `1` is a group under
  the product of `M`, then its identity element `e` satisfies `e = e * 1 = 1`, so all its elements are units.
  (This is proved as `jRel_one_iff_isUnit_of_group` in `KambitesQuestion54/Monoids.lean`.)
* "Restricts to an isomorphism between the groups of units" is stated with an isomorphism `e` of the groups
  of units that agrees with `ρ`.
* The paper asks for "a finite set X"; here `X` is not empty, because proportions are taken in it.
* This is the left version of soficity, as in the paper. The question for right soficity is the same
  question for the opposite monoids, with `t` on the left.
* The theorem says that two such monoids exist. It does not name them; `README.md` does.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was made.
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

/-- **Two monoids with the same right action of the same units, one sofic and one not.** This answers
Question 5.4 of Kambites: no. There are finitely generated monoids `M` and `N`, a bijection `ρ` from `M` to
`N` and an isomorphism `e` of their groups of units, such that

* the group of units is residually finite;
* in both monoids the J-class of the identity is the group of units;
* `ρ` agrees with `e` on units, and `ρ (s * t) = ρ s * ρ t` whenever `t` is a unit;
* `M` is sofic and `N` is not sofic. -/
theorem exists_sofic_nonsofic_same_unit_action :
    ∃ (M N : Type) (_ : Monoid M) (_ : Monoid N) (ρ : M ≃ N) (e : Mˣ ≃* Nˣ),
      (Monoid.FG M ∧ Monoid.FG N ∧ Group.ResiduallyFinite Mˣ) ∧
      ((∀ m : M, JRel m 1 ↔ IsUnit m) ∧ ∀ n : N, JRel n 1 ↔ IsUnit n) ∧
      ((∀ v : Mˣ, ρ v = e v) ∧ ∀ s t : M, IsUnit t → ρ (s * t) = ρ s * ρ t) ∧
      IsSoficMonoid M ∧ ¬ IsSoficMonoid N := by
  sorry

end KambitesQuestion54
