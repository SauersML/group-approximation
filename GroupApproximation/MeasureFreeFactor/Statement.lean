import Mathlib

/-!
# Measure free factors of free groups: definitions and statements

M. Bridson, M. Tweedale and H. Wilton, *Limit groups, positive-genus towers and measure-equivalence*
(arXiv:math/0511275), at the end, for a free group `F`: "It is natural to ask if each maximal cyclic
subgroup of `F` is a measure free factor."

D. Gaboriau, *Examples of groups that are measure equivalent to the free group*
(arXiv:math/0503181): "What are all the measure free-factors of the free group `F_2`?"

This file has the definitions, taken from these two papers, and the statements. The question of Bridson,
Tweedale and Wilton is `BridsonTweedaleWiltonQuestion`. The answer to the question of Gaboriau for cyclic
subgroups is `CyclicAnswer`. Nothing is proved here.

Not covered: the measure free factors of `F_2` that are not cyclic, which are part of Gaboriau's question, and
the second question of Bridson, Tweedale and Wilton, on towers.
-/

open MeasureTheory

namespace GroupApproximation.MeasureFreeFactor

universe u

/-- `R = R₁ * R₂`, the free product of two equivalence relations on a measure space. For almost every
point `x`:
* the class of `x` for `R` is its class for the smallest equivalence relation that contains `R₁` and `R₂`;
* every cycle `x = c 0, c 1, …, c (2 p) = x`, `p ≥ 1`, whose steps are alternately in `R₁` and in `R₂`
  has two consecutive points that are equal. -/
structure IsFreeProduct {X : Type u} [MeasurableSpace X] (μ : Measure X) (R R₁ R₂ : Setoid X) : Prop where
  generates : ∀ᵐ x ∂μ, ∀ y, R x y ↔ (R₁ ⊔ R₂) x y
  no_cycle : ∀ᵐ x ∂μ, ∀ p : ℕ, 1 ≤ p → ∀ c : ℕ → X, c 0 = x → c (2 * p) = x →
    (∀ i < p, R₁ (c (2 * i)) (c (2 * i + 1)) ∧ R₂ (c (2 * i + 1)) (c (2 * i + 2))) →
      ∃ j < 2 * p, c j = c (j + 1)

/-- A subgroup `Λ` of `Γ` is a *measure free factor* of `Γ` if there are an essentially free action of
`Γ` on a standard Borel probability space that preserves the measure, and a Borel equivalence relation `S`
contained in the orbit relation of `Γ`, such that the orbit relation of `Γ` is the free product of the
orbit relation of `Λ` and `S`. -/
def IsMeasureFreeFactor {Γ : Type u} [Group Γ] (Λ : Subgroup Γ) : Prop :=
  ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (_ : MulAction Γ X),
    (∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
    (∀ᵐ x ∂μ, ∀ γ : Γ, γ • x = x → γ = 1) ∧
    ∃ S : Setoid X, MeasurableSet {z : X × X | S z.1 z.2} ∧ S ≤ MulAction.orbitRel Γ X ∧
      IsFreeProduct μ (MulAction.orbitRel Γ X) (MulAction.orbitRel Λ X) S

/-- The question of Bridson, Tweedale and Wilton: is each maximal cyclic subgroup of a free group of
finite rank a measure free factor? -/
def BridsonTweedaleWiltonQuestion : Prop :=
  ∀ (F : Type) [Group F] [IsFreeGroup F] [Group.FG F] (C : Subgroup F),
    Maximal (fun D : Subgroup F => IsCyclic D) C → IsMeasureFreeFactor C

/-- The answer to the question of Gaboriau for cyclic subgroups, for all countable free groups: a
non-trivial element generates a measure free factor exactly if it is not a proper power. -/
def CyclicAnswer : Prop :=
  ∀ (F : Type u) [Group F] [IsFreeGroup F] [Countable F] (g : F), g ≠ 1 →
    (IsMeasureFreeFactor (Subgroup.zpowers g) ↔ ∀ (h : F) (k : ℕ), h ^ k = g → k = 1)

end GroupApproximation.MeasureFreeFactor
