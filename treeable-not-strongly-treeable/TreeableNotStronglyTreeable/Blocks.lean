/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Compression
public import TreeableNotStronglyTreeable.Rows

/-!
# The bound for `N` blocks

`BlockBound N` says: whenever the free group `A = FA N` acts on `I ^ Γ` through an injective homomorphism
`A → Γ`, every graph that together with the subgroup `J = subJ N` generates the letters `a_k` has cost at
least `3`. This file only states it. It is the point where the action of `A` on the Bernoulli space is
compared with finite models, as in Propositions 5.1, 5.2 and Theorem 7.1 of OpenAI, *A group without fixed
price* (2026). The bound is meant for large `N`; for `N ≤ 2` it fails, since the letters `a_k` themselves
cost `N`.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory
open scoped ENNReal

/-- Relative to `J`, the letters `a_k` have cost at least `3` in every Bernoulli space. -/
def BlockBound (N : ℕ) : Prop :=
  ∀ (Γ : Type) [Group Γ] (i : FA N →* Γ), Function.Injective i →
    ∀ (I : Type) [MeasurableSpace I] (p : Measure I) [IsProbabilityMeasure p]
      [MulAction (FA N) (Γ → I)],
      (∀ (a : FA N) (x : Γ → I) (γ : Γ), (a • x) γ = x ((i a)⁻¹ * γ)) →
      Invariant (FA N) (Measure.infinitePi fun _ : Γ => p) →
      ∀ F : (Γ → I) → FA N → Prop, (∀ g, Meas fun x => F x g) →
        (∀ᵐ x ∂(Measure.infinitePi fun _ : Γ => p), ∀ k : Fin N,
          Gen (join (fun _ g => g ∈ subJ N) F) x (elA k)) →
        3 ≤ wordCost (Measure.infinitePi fun _ : Γ => p) F

end TreeableNotStronglyTreeable
