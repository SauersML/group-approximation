/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Frame.Main
public import RankOneMERigidity.Reduction.Isometries

/-!
# The open step: the degree of the natural map is not zero

`NaturalDegreeNeZero K n` is what Steps 1 to 4 of the paper proof give. `OpenDegreeStep` says that
it holds in even real dimension at least 6. It is a definition of a proposition: it is not proved,
and the theorems that use it have it as a hypothesis.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RankOneMERigidity.Lib.Taut

open Deform
open scoped ChartAction

universe u v

/-- Every degree of a natural map of an ergodic self-coupling of an orientation preserving
cocompact lattice is nonzero. -/
def NaturalDegreeNeZero (K : Type u) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ) : Prop :=
  ∀ (𝓗 : Space (V K n) (Bdry K n)), IsHypSpace 𝓗 →
  ∀ (𝓑 : Barycentre 𝓗), BarEquivariant 𝓑 →
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
    OrientedInChart Γ (Hyp.val : Hyp K n → V K n) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m →
  ∀ (X : Bool → Set Ω) (D : Set (V K n)), (∀ i, IsSideDomain (Γ := Γ) m i (X i)) →
    IsChartDomain Γ D →
  ∀ Φ : Bool → Ω × Bdry K n → Bdry K n, (∀ i, Measurable (Φ i)) →
    (∀ i ω, Admissible 𝓗 fun b => Φ i (ω, b)) →
    (∀ i, ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0,
      Φ i (γ • ω, side i γ • b) = side (!i) γ • Φ i (ω, b)) →
  ∀ (i : Bool) (d : ℤ), HasDegree ((m.prod 𝓗.vol).restrict (X i ×ˢ D))
      ((m.prod 𝓗.vol).restrict (X (!i) ×ˢ D)) (Invariant (Γ := Γ) m (!i))
      (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ i (p.1, b)) p.2).det)
      (fun ω => natural 𝓑 fun b => Φ i (ω, b)) d → d ≠ 0

/-- **The open step**, not proved here: in even real dimension at least 6 every degree of a
natural map of an ergodic self-coupling is nonzero. -/
def OpenDegreeStep : Prop :=
  ∀ (K : Type) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
    [MeasurableSpace K] [BorelSpace K] (n : ℕ), 2 ≤ n → 6 ≤ n * Module.finrank ℝ K →
    Even (n * Module.finrank ℝ K) → NaturalDegreeNeZero.{0, 0} K n

end RankOneMERigidity.Lib.Taut
