import GroupApproximation.Algebra.WordMetric
import GroupApproximation.Dye.Statement

/-!
# No quantitative Dye theorem for groups with odometer orbits: the statement

`Statement` treats one transformation on each side, that is, two actions of `ℤ`.  Here two groups
`Γ` and `Δ` act, with finite sets of generators `A` and `B`.  An action on `X` is a homomorphism
from the group to the permutations of `X`, as the powers of a transformation are in `Statement`.

`ActionsIntegrablyOrbitEquivalent` is the definition of `Statement`, word for word, with generators
in the place of the number `1` and the word length in the place of the absolute value.  For the
powers of two transformations it says the same as `IntegrablyOrbitEquivalent`; this is
`actionsIntegrablyOrbitEquivalent_powers` in `OdometerOrbits`.

The theorem is about the groups `G` with `HasOdometerOrbits G`: they have a free ergodic action on
the `2`-adic integers with the same orbits as the odometer.  D. Ornstein and B. Weiss (1980) proved
that every free ergodic action of a countably infinite amenable group is orbit equivalent to an
ergodic action of `ℤ`, and so, by H. Dye (1959), to the odometer.  So all these groups have odometer
orbits.  That result is not in Mathlib, and the amenable case is not proved here.  So far
`HasOdometerOrbits G` has not been shown in Lean for any group `G`.

This file contains definitions and statements only.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace NoQuantitativeDye

/-- The word length for the generators `A` and their inverses. -/
noncomputable def len {Γ : Type} [Group Γ] (A : Finset Γ) (g : Γ) : ℕ :=
  GroupApproximation.WordMetric.wordNorm ((A : Set Γ) ∪ (A : Set Γ)⁻¹) g

/-- The actions `ρ` of `Γ` on `(X, μ)` and `τ` of `Δ` on `(Y, ν)` are *`φ`-integrably orbit
equivalent*, for the generators `A` of `Γ` and `B` of `Δ`.

There is an isomorphism `F : X → Y` of measure spaces up to null sets, with inverse `G`, and there
are two cocycles `α : Δ → X → Γ` and `β : Γ → X → Δ` such that for almost every `x`

* `τ b (F x) = F (ρ (α b x) x)` for `b ∈ B`,
* `F (ρ a x) = τ (β a x) (F x)` for `a ∈ A`.

For some constant `C > 0` the functions `φ(|α b| / C)` and `φ(|β a| / C)` have a finite integral,
for all `b ∈ B` and `a ∈ A`. -/
def ActionsIntegrablyOrbitEquivalent (φ : ℝ≥0 → ℝ≥0) {Γ Δ X Y : Type} [Group Γ] [Group Δ]
    [MeasurableSpace X] [MeasurableSpace Y]
    (A : Finset Γ) (μ : Measure X) (ρ : Γ →* Equiv.Perm X)
    (B : Finset Δ) (ν : Measure Y) (τ : Δ →* Equiv.Perm Y) : Prop :=
  ∃ (F : X → Y) (G : Y → X) (α : Δ → X → Γ) (β : Γ → X → Δ) (C : ℝ≥0),
    MeasurePreserving F μ ν ∧ MeasurePreserving G ν μ ∧
    (∀ᵐ x ∂μ, G (F x) = x) ∧ (∀ᵐ y ∂ν, F (G y) = y) ∧
    (∀ b ∈ B, ∀ᵐ x ∂μ, τ b (F x) = F (ρ (α b x) x)) ∧
    (∀ a ∈ A, ∀ᵐ x ∂μ, F (ρ a x) = τ (β a x) (F x)) ∧
    0 < C ∧
    (∀ b ∈ B, ∫⁻ x, φ (len A (α b x) / C) ∂μ < ∞) ∧
    ∀ a ∈ A, ∫⁻ x, φ (len B (β a x) / C) ∂μ < ∞

/-- The action `ρ` of a countable group preserves the measure, is free up to null sets, and is
ergodic: an invariant measurable set or its complement has measure zero. -/
structure IsFreeErgodic {Γ X : Type} [Group Γ] [MeasurableSpace X] (μ : Measure X)
    (ρ : Γ →* Equiv.Perm X) : Prop where
  measurePreserving : ∀ g, MeasurePreserving (ρ g) μ μ
  free : ∀ g, g ≠ 1 → ∀ᵐ x ∂μ, ρ g x ≠ x
  ergodic : ∀ s, MeasurableSet s → (∀ g, ρ g ⁻¹' s = s) → μ s = 0 ∨ μ sᶜ = 0

/-- The group `G` *has odometer orbits*: it has a free ergodic action on the `2`-adic integers whose
orbits are those of the odometer `x ↦ x + 1`, up to a null set.  For a countably infinite amenable
group `G` this is what the theorems of Ornstein and Weiss and of Dye give. -/
def HasOdometerOrbits (G : Type) [Group G] : Prop :=
  ∃ σ : G →* Equiv.Perm ℤ_[2], IsFreeErgodic haar σ ∧
    ∀ᵐ x ∂haar, (Set.range fun g ↦ σ g x) = Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x

/-- **No quantitative Dye theorem for the group `G`.**  Let `S` be a free ergodic action of a
finitely generated group `Λ` on a standard probability space, and let `φ` tend to infinity.  Then
`G` has a free ergodic action on a standard probability space without atoms that is not
`φ`-integrably orbit equivalent to `S`. -/
def NoRateForGroup (G : Type) [Group G] : Prop :=
  ∀ (A : Finset G), Subgroup.closure (A : Set G) = ⊤ →
    ∀ (Λ : Type) [Group Λ] (B : Finset Λ), Subgroup.closure (B : Set Λ) = ⊤ →
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (S : Λ →* Equiv.Perm X), IsFreeErgodic μ S →
    ∀ φ : ℝ≥0 → ℝ≥0, Tendsto φ atTop atTop →
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : Measure Y)
        (_ : IsProbabilityMeasure ν) (_ : NullSingletonClass ν) (τ : G →* Equiv.Perm Y),
        IsFreeErgodic ν τ ∧ ¬ ActionsIntegrablyOrbitEquivalent φ A ν τ B μ S

/-- **No quantitative Dye theorem for groups with odometer orbits.** -/
def NoRateForGroupsWithOdometerOrbits : Prop :=
  ∀ (G : Type) [Group G], HasOdometerOrbits G → NoRateForGroup G

end NoQuantitativeDye
