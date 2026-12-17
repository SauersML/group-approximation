/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft

/-!
# Rows of groups

The one property of groups that the geometry of the aspherical examples uses.  A *row* is a group `Γ`
with a homomorphism `l` to `ℤ` and a subgroup `A` of its kernel `N`, such that killing `⁅A, A⁆` in `N`
leaves the rest of `A` alive, but kills the conjugates of `A` by elements of height one.
-/

@[expose] public noncomputable section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory

/-- The homology of the group with integer coefficients vanishes in positive degree. -/
def IsAcyclicGroup (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, Limits.IsZero (groupHomology (Rep.trivial ℤ G ℤ) (n + 1))

/-- The normal closure, in the subgroup `N`, of the elements of `N` that lie in `S`. -/
def closureIn {Γ : Type} [Group Γ] (N S : Subgroup Γ) : Subgroup N :=
  Subgroup.normalClosure {n : N | (n : Γ) ∈ S}

/-- **A row.**  Let `N` be the kernel of `l : Γ → ℤ`, and `A` a subgroup of `N` with an infinite
cyclic quotient by its commutator subgroup `⁅A, A⁆`.  Kill `⁅A, A⁆` in `N`.  Then nothing else of `A`
dies (`meet`), but every conjugate of `A` by an element of height one dies completely (`next`), and
what dies is an acyclic group (`dead`).

This is the only thing about groups that the geometry uses.  The loop that the self-map forgets is an
element of `A` outside of `⁅A, A⁆`: it survives by `meet`, and its image dies by `next`. -/
structure IsRow {Γ : Type} [Group Γ] (l : Γ →* Multiplicative ℤ) (A : Subgroup Γ) : Prop where
  le : A ≤ l.ker
  onto : ∃ s, l s = Multiplicative.ofAdd 1
  derived : IsAcyclicGroup (⁅A, A⁆ : Subgroup Γ)
  cyclic : ∃ c : A →* Multiplicative ℤ, Function.Surjective c ∧
    ∀ a : A, c a = 1 ↔ (a : Γ) ∈ (⁅A, A⁆ : Subgroup Γ)
  dead : IsAcyclicGroup (closureIn l.ker ⁅A, A⁆)
  meet : ∀ n : l.ker, n ∈ closureIn l.ker ⁅A, A⁆ → (n : Γ) ∈ A → (n : Γ) ∈ (⁅A, A⁆ : Subgroup Γ)
  next : ∀ s, l s = Multiplicative.ofAdd 1 → ∀ a ∈ A, ∀ n : l.ker, (n : Γ) = s * a * s⁻¹ →
    n ∈ closureIn l.ker ⁅A, A⁆

end AsphericalHopfQuestion.Aspherical
