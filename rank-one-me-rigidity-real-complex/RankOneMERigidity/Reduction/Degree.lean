/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Frame.Main
public import RankOneMERigidity.Reduction.Isometries

/-!
# The one statement that is not proved: the degree of the natural map is not zero

`NaturalDegreeNeZero K n` is Steps 1 to 4 of the paper proof for real dimension `2 k >= 6`: for an
ergodic coupling of a cocompact lattice with itself, every degree of a natural map is nonzero. No
integrability is assumed. It is the only `sorry` of the proof. See `PROGRESS.md`.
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

/-- **Open step.** In even real dimension at least 6 the degree is not zero. -/
theorem naturalDegreeNeZero (K : Type u) [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ)
    (hn : 2 ≤ n) (hN : 6 ≤ n * Module.finrank ℝ K) (hev : Even (n * Module.finrank ℝ K)) :
    NaturalDegreeNeZero.{u, v} K n := by
  sorry

end RankOneMERigidity.Lib.Taut
