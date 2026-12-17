/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Measure free factors: the definitions

The two definitions of `CyclicMeasureFreeFactors/Challenge.lean`, repeated byte for byte, for the
files of the proof.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `CyclicMeasureFreeFactors/Challenge.lean` and `CyclicMeasureFreeFactors/Defs.lean`)

set_option autoImplicit false

open MeasureTheory

namespace CyclicMeasureFreeFactors

universe u

/-- `R = R₁ * R₂`: the equivalence relation `R` on a measure space is the *free product* of `R₁` and
`R₂`. For almost every point `x`:

* `generates`: the class of `x` for `R` is its class for the smallest equivalence relation that
  contains `R₁` and `R₂`;
* `no_cycle`: every cycle `x = c 0, c 1, …, c (2 p) = x` with `p ≥ 1` whose steps are alternately in
  `R₁` and in `R₂` has two consecutive points that are equal.

This is the definition of D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent.
Math. 139 (2000), Déf. IV.9. -/
structure IsFreeProduct {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (R R₁ R₂ : Setoid X) : Prop where
  generates : ∀ᵐ x ∂μ, ∀ y, R x y ↔ (R₁ ⊔ R₂) x y
  no_cycle : ∀ᵐ x ∂μ, ∀ p : ℕ, 1 ≤ p → ∀ c : ℕ → X, c 0 = x → c (2 * p) = x →
    (∀ i < p, R₁ (c (2 * i)) (c (2 * i + 1)) ∧ R₂ (c (2 * i + 1)) (c (2 * i + 2))) →
      ∃ j < 2 * p, c j = c (j + 1)

/-- A subgroup `Λ` of `Γ` is a *measure free factor* of `Γ` if there are

* an action of `Γ` on a standard Borel space `X` with a probability measure `μ` that is invariant
  and for which almost every point has trivial stabilizer, and
* a Borel equivalence relation `S` on `X`, contained in the orbit relation of `Γ`,

such that the orbit relation of `Γ` is the free product of the orbit relation of `Λ` and `S`.

This is the definition of D. Gaboriau, *Examples of groups that are measure equivalent to the free
group*, arXiv:math/0503181v2, Definition 3.1. -/
def IsMeasureFreeFactor {Γ : Type u} [Group Γ] (Λ : Subgroup Γ) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (_ : MulAction Γ X),
    (∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
    (∀ᵐ x ∂μ, ∀ γ : Γ, γ • x = x → γ = 1) ∧
    ∃ S : Setoid X, MeasurableSet {z : X × X | S z.1 z.2} ∧ S ≤ MulAction.orbitRel Γ X ∧
      IsFreeProduct μ (MulAction.orbitRel Γ X) (MulAction.orbitRel Λ X) S

-- END SHARED BLOCK

end CyclicMeasureFreeFactors
