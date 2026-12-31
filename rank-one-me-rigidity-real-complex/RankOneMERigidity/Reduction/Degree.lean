/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Density.Test
public import RankOneMERigidity.Reduction.Isometries

/-!
# The degree of the natural map is not zero, if pullbacks are dense

`PullbackDensity K n` is the open step. It is the conclusion of Step 4 of the paper proof: every
closed square integrable form of middle degree is a limit of sums of pullbacks by the natural maps
and of exact forms. It is a definition of a proposition: it is not proved, and the theorems that use
it have it as a hypothesis. `naturalDegreeNeZero_of_density` proves from it that the degrees of the
natural maps are not zero, for `ℝ` and `ℂ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace RankOneMERigidity.Lib.Taut

open Deform Forms
open scoped ChartAction

universe u v

variable (K : Type u) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ)

/-- Every degree of a natural map of an ergodic self-coupling of an orientation preserving
cocompact lattice is nonzero. -/
def NaturalDegreeNeZero : Prop :=
  ∀ (𝓗 : Space (V K n) (Bdry K n)), IsHypSpace 𝓗 →
  ∀ (𝓑 : Barycentre 𝓗), BarEquivariant 𝓑 →
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
    OrientedInChart Γ (Hyp.val : Hyp K n → V K n) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m →
  ∀ (X : Bool → Set Ω) (D : Set (V K n)), (∀ i, IsSideDomain (Γ := Γ) m i (X i)) →
    IsChartDomain Γ D →
  ∀ Φ : Bool → Ω × Bdry K n → Bdry K n, (∀ i, Measurable (Φ i)) →
    (∀ i w₀, Admissible 𝓗 fun b => Φ i (w₀, b)) →
    (∀ i, ∀ γ : Γ × Γ, ∀ᵐ w₀ ∂m, ∀ᵐ b ∂𝓗.ν 0,
      Φ i (γ • w₀, side i γ • b) = side (!i) γ • Φ i (w₀, b)) →
  ∀ (i : Bool) (d : ℤ), HasDegree ((m.prod 𝓗.vol).restrict (X i ×ˢ D))
      ((m.prod 𝓗.vol).restrict (X (!i) ×ˢ D)) (Invariant (Γ := Γ) m (!i))
      (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ i (p.1, b)) p.2).det)
      (fun w₀ => natural 𝓑 fun b => Φ i (w₀, b)) d → d ≠ 0

/-- **The open step**, not proved here. For the natural maps `F_w₀` of an ergodic self-coupling,
every smooth closed square integrable form `a` of middle degree is, in `L²` of
`X × hyperbolic space`, a limit of sums `∑ f(w₀) F_w₀^* c + dη_w₀` (`Forms.Approx`), where each `c` is
smooth, closed, with bounded Poincaré series, each `f` is invariant under the factor acting on the
source only, and each `η_w₀` is smooth with compact support.

In the paper this is Step 4: the closed span of these sums is a module over the von Neumann algebra
of the lattice, the pullback is injective on reduced `L²` cohomology, and the dimensions agree. -/
def PullbackDensity : Prop :=
  ∀ (𝓗 : Space (V K n) (Bdry K n)), IsHypSpace 𝓗 →
  ∀ (𝓑 : Barycentre 𝓗), BarEquivariant 𝓑 →
  ∀ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ →
    OrientedInChart Γ (Hyp.val : Hyp K n → V K n) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (Γ × Γ) Ω] (m : Measure Ω),
    IsCoupling Γ Γ m → IsErgodic Γ Γ m →
  ∀ (X : Bool → Set Ω), (∀ i, IsSideDomain (Γ := Γ) m i (X i)) →
  ∀ Φ : Bool → Ω × Bdry K n → Bdry K n, (∀ i, Measurable (Φ i)) →
    (∀ i w₀, Admissible 𝓗 fun b => Φ i (w₀, b)) →
    (∀ i, ∀ γ : Γ × Γ, ∀ᵐ w₀ ∂m, ∀ᵐ b ∂𝓗.ν 0,
      Φ i (γ • w₀, side i γ • b) = side (!i) γ • Φ i (w₀, b)) →
  ∀ (i : Bool) (k : ℕ), 2 ≤ k → (k + 1) + (k + 1) = Module.finrank ℝ (V K n) →
  ∀ a : V K n → Form (V K n) (k + 1), ContDiff ℝ ∞ a → (∀ y, extDeriv a y = 0) →
    MemLp (normz 𝓗 a) 2 𝓗.vol → Decaying 𝓗 a →
    Approx (Γ := Γ) 𝓗 i (fun w₀ => natural 𝓑 fun b => Φ i (w₀, b))
      ((m.restrict (X (!i))).prod 𝓗.vol) a

variable {K n}

/-- The degrees of the natural maps are not zero, if pullbacks are dense and there are two forms
that do not pair to zero. -/
theorem naturalDegreeNeZero_of_density (hP : PullbackDensity.{u, v} K n)
    (htest : ∀ 𝓗 : Space (V K n) (Bdry K n), IsHypSpace 𝓗 → ∀ (k : ℕ)
      (e : Module.Basis (Fin ((k + 1) + (k + 1))) ℝ (V K n)), HasTestPair 𝓗 e)
    (hN : 6 ≤ n * Module.finrank ℝ K) (hev : Even (n * Module.finrank ℝ K)) :
    NaturalDegreeNeZero.{u, v} K n := by
  intro 𝓗 h𝓗 𝓑 h𝓑 Γ hΓ hO Ω _ _ _ m hc he X D hX hD Φ hm ha hq i d hd
  obtain ⟨k, hk⟩ : ∃ k, (k + 1) + (k + 1) = Module.finrank ℝ (V K n) := by
    obtain ⟨r, hr⟩ := hev
    refine ⟨r - 1, ?_⟩
    rw [finrank_V]
    omega
  have hk2 : 3 ≤ k + 1 := by
    rw [finrank_V] at hk
    omega
  haveI : Countable Γ := Quotient.countable_of_isUniformLattice hΓ
  haveI : SigmaFinite m := hc.sigmaFinite
  set e := Module.finBasisOfFinrankEq ℝ (V K n) hk.symm with he'
  obtain ⟨a, b, hac, hbc, hacl, hbcl, haL, hbL, haD, hbD, hab⟩ := htest 𝓗 h𝓗 k e
  have act := hypActionStatement K n 𝓗 𝓑 h𝓗 h𝓑 Γ hO
  exact degree_ne_zero 𝓗 (Γ := Γ) e
    (fun g => Quotient.contDiff_smul (g : hypGroup K n)) act.det_eq_one act.measurePreserving
    hc.measurePreserving hc.ne_zero (X := X) (fun i => (hX i).measurableSet)
    (fun i => (hX i).measure_ne_top) (fun i => (hX i).existsUnique)
    hD.measurableSet (vol_ne_top 𝓗 hD.isCompact_closure) hD.existsUnique i
    (F := fun w₀ => natural 𝓑 fun b => Φ i (w₀, b))
    (measurable_natural 𝓑 (hm i) (ha i)) (fun w₀ => contDiff_natural 𝓑 (ha i w₀))
    (equivariant_natural act (ha i) (hq i))
    (fun w₀ y => (𝓑.jac _ (ha i w₀).measurable (ha i w₀).noAtoms y).1)
    (fun w₀ y => minorNorm_natural_le 𝓑 (ha i w₀) hk2 y)
    hac.continuous hbc.continuous haL hbL hab
    (hP 𝓗 h𝓗 𝓑 h𝓑 Γ hΓ hO Ω m hc he X hX Φ hm ha hq i k (by omega) hk a hac hacl haL haD)
    (hP 𝓗 h𝓗 𝓑 h𝓑 Γ hΓ hO Ω m hc he X hX Φ hm ha hq i k (by omega) hk b hbc hbcl hbL hbD) hd

end RankOneMERigidity.Lib.Taut
