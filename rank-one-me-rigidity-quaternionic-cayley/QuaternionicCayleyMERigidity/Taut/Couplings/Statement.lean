/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# From self-couplings of one lattice to all measure equivalent groups: the statements

U. Bader, A. Furman and R. Sauer, *Integrable measure equivalence and rigidity of hyperbolic
lattices*, Invent. Math. 194 (2013), arXiv:1006.5193, call a group `G` *taut* if every coupling of
`G` with itself has exactly one equivariant map to `G`, up to null sets. They show what follows
from this for lattices in `G` and for the groups that are measure equivalent to `G`. This file has
their definitions and the statements for a countable group `Γ` with a homomorphism `ι` to a locally
compact group `G`; nothing is proved here.

* `UniquenessStatement`: there is at most one equivariant map (their Lemma A.8 (1)).
* `NonergodicStatement`: it is enough to look at ergodic couplings (their Lemma A.5).
* `WholeGroupStatement`: if a lattice is taut relative to `G`, then `G` is taut (one half of their
  Proposition 2.9).
* `RigidityStatement`: every countable group that is measure equivalent to a lattice in `G` is, up
  to a finite normal subgroup, itself a lattice in `G` (their Theorem 2.1 for countable groups).

## How the words are read

* **Coupling** of two countable groups, **ergodic**, **measure equivalent**: the definitions of
  `QuaternionicCayleyMERigidity.Lib.Taut.Frame.Defs`.
* **Lattice**: a discrete subgroup `Γ` of `G` such that some set of finite Haar measure meets every
  coset `gΓ`.
* **Strongly ICC** relative to `ι`: the only probability measure on `G` that is invariant under
  conjugation by all `ι γ` is the point mass at `1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

universe u

section Taut

variable {Γ G : Type*} [Group Γ] [Group G] [MeasurableSpace G]

/-- `Φ` is an equivariant map from a self-coupling of `Γ` to `G`, where the pair `(g, h)` acts on
`G` by `x ↦ ι g * x * (ι h)⁻¹`. Bader, Furman and Sauer call it a *tautening map*. -/
structure IsTautening (ι : Γ →* G) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    (m : Measure Ω) (Φ : Ω → G) : Prop where
  measurable : Measurable Φ
  equivariant : ∀ g h : Γ, ∀ᵐ ω ∂m, Φ ((g, h) • ω) = ι g * Φ ω * (ι h)⁻¹

/-- The only probability measure on `G` that is invariant under conjugation by the elements `ι γ`
is the point mass at `1`. -/
def StronglyICC (ι : Γ →* G) : Prop :=
  ∀ μ : Measure G, IsProbabilityMeasure μ →
    (∀ γ : Γ, μ.map (fun x => ι γ * x * (ι γ)⁻¹) = μ) → ∀ᵐ x ∂μ, x = 1

end Taut

/-- Every ergodic self-coupling of `Γ` has an equivariant map to `G`. -/
def ErgodicCouplingsTaut {Γ G : Type u} [Group Γ] [Group G] [MeasurableSpace G] (ι : Γ →* G) :
    Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m → ∃ Φ : Ω → G, IsTautening ι m Φ

/-- Every self-coupling of `Γ` has an equivariant map to `G`. -/
def CouplingsTaut {Γ G : Type u} [Group Γ] [Group G] [MeasurableSpace G] (ι : Γ →* G) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → ∃ Φ : Ω → G, IsTautening ι m Φ

section Lattices

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- `Γ` is a *lattice* in `G`, for the Haar measure `μ`: it is discrete, and a set of finite measure
meets every coset `g Γ`. -/
structure IsLattice (μ : Measure G) (Γ : Subgroup G) : Prop where
  discrete : DiscreteTopology Γ
  covolume : ∃ F : Set G, MeasurableSet F ∧ μ F ≠ ∞ ∧ ∀ g : G, ∃ γ ∈ Γ, g * γ ∈ F

end Lattices

/-! ## The statements -/

/-- **Uniqueness.** If `G` is strongly ICC relative to `ι`, then two equivariant maps from the same
self-coupling of `Γ` are equal almost everywhere. -/
def UniquenessStatement : Prop :=
  ∀ (Γ G Ω : Type u) [Group Γ] [Countable Γ] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (ι : Γ →* G) [MeasurableSpace Ω]
    [MulAction (Γ × Γ) Ω] (m : Measure Ω) (Φ Ψ : Ω → G),
    StronglyICC ι → IsCoupling Γ Γ m → IsTautening ι m Φ → IsTautening ι m Ψ → Φ =ᵐ[m] Ψ

/-- **Couplings that are not ergodic.** If `G` is strongly ICC relative to `ι` and every ergodic
self-coupling of `Γ` has an equivariant map, then every self-coupling has one. -/
def NonergodicStatement : Prop :=
  ∀ (Γ G : Type u) [Group Γ] [Countable Γ] [Group G] [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (ι : Γ →* G),
    StronglyICC ι → ErgodicCouplingsTaut ι → CouplingsTaut ι

/-- **Rigidity.** Let `G` be a unimodular locally compact Polish group with Haar measure `μ`. Let
`ι` embed `Γ` as a lattice in `G`, let `G` be strongly ICC relative to `ι`, and let
every ergodic self-coupling of `Γ` have an equivariant map to `G`. Then every countable group `Λ`
that is measure equivalent to any lattice `Γ'` in `G` has a homomorphism to `G` with finite kernel
whose image is a lattice. -/
def RigidityStatement : Prop :=
  ∀ (Γ G Λ : Type u) [Group Γ] [Countable Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ι : Γ →* G),
    Function.Injective ι → IsLattice μ ι.range → StronglyICC ι → ErgodicCouplingsTaut ι →
    ∀ [Group Λ] [Countable Λ] (Γ' : Subgroup G), IsLattice μ Γ' → MeasureEquivalent Λ Γ' →
      ∃ ρ : Λ →* G, Finite ρ.ker ∧ IsLattice μ ρ.range

/-! ## Couplings of the locally compact group itself -/

section Haar

variable {G : Type u} [Group G] [MeasurableSpace G]

/-- `(Ω, m)` is a coupling of the group `G` with itself, for the Haar measure `μ`: an action of
`G × G` that preserves `m`, such that `Ω` is isomorphic to `G × Y` for the first factor and to
`G × X` for the second, where `X` and `Y` are finite measure spaces on which nothing happens. The
isomorphism is a map `i` that has an inverse up to null sets. -/
structure IsHaarCoupling (μ : Measure G) {Ω : Type u} [MeasurableSpace Ω] [MulAction (G × G) Ω]
    (m : Measure Ω) : Prop where
  measurable_smul : Measurable fun p : (G × G) × Ω => p.1 • p.2
  invariant : ∀ g : G × G, m.map (fun ω => g • ω) = m
  ne_zero : m ≠ 0
  left : ∃ (Y : Type u) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsFiniteMeasure ν)
    (i : G × Y → Ω) (i' : Ω → G × Y), MeasurePreserving i (μ.prod ν) m ∧ Measurable i' ∧
      (∀ᵐ p ∂μ.prod ν, i' (i p) = p) ∧ (∀ᵐ ω ∂m, i (i' ω) = ω) ∧
      ∀ g : G, ∀ᵐ p ∂μ.prod ν, i (g * p.1, p.2) = (g, (1 : G)) • i p
  right : ∃ (X : Type u) (_ : MeasurableSpace X) (ν : Measure X) (_ : IsFiniteMeasure ν)
    (j : G × X → Ω) (j' : Ω → G × X), MeasurePreserving j (μ.prod ν) m ∧ Measurable j' ∧
      (∀ᵐ p ∂μ.prod ν, j' (j p) = p) ∧ (∀ᵐ ω ∂m, j (j' ω) = ω) ∧
      ∀ g : G, ∀ᵐ p ∂μ.prod ν, j (g * p.1, p.2) = ((1 : G), g) • j p

/-- `G` is *taut*: every coupling of `G` with itself has exactly one equivariant map to `G`, up to
null sets. -/
def IsTaut (μ : Measure G) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (G × G) Ω] (m : Measure Ω),
    IsHaarCoupling μ m → (∃ Φ : Ω → G, IsTautening (MonoidHom.id G) m Φ) ∧
      ∀ Φ Ψ : Ω → G, IsTautening (MonoidHom.id G) m Φ → IsTautening (MonoidHom.id G) m Ψ →
        Φ =ᵐ[m] Ψ

end Haar

/-- **From the lattice to the whole group.** Let `G` and `ι` be as in `RigidityStatement`. Then `G`
is taut. -/
def WholeGroupStatement : Prop :=
  ∀ (Γ G : Type u) [Group Γ] [Countable Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ι : Γ →* G),
    Function.Injective ι → IsLattice μ ι.range → StronglyICC ι → ErgodicCouplingsTaut ι →
      IsTaut μ

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
