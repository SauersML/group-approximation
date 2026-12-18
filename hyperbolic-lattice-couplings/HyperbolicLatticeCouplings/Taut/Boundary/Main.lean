/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Boundary.Domain
public import HyperbolicLatticeCouplings.Taut.Boundary.OneGroup

/-!
# Boundary maps of couplings

The main theorem `exists_boundaryMap`: see `Statement.lean` for the definitions and the history.
It follows from the version for one group, applied to `Γ₁ × Γ₂`, and from the fact that a coupling
has no equivariant family of probability measures on `C` indexed by `Ω`.

`boundaryMap_fibrewise` rewrites the conclusion for single `ω`: for almost every `ω` the equation
holds for all group elements and almost all `b`, and the image under `Φ (ω, ·)` of any measure
absolutely continuous with respect to `ν` has no atoms.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Boundary

/-- **Boundary maps of couplings.** -/
theorem exists_boundaryMap {Γ₁ Γ₂ Ω B C H : Type*} [Group Γ₁] [Group Γ₂] [Countable Γ₁]
    [Countable Γ₂] [MeasurableSpace Ω] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω] [SMulCommClass Γ₁ Γ₂ Ω]
    [MeasurableConstSMul Γ₁ Ω] [MeasurableConstSMul Γ₂ Ω]
    [MeasurableSpace B] [MulAction Γ₁ B] [MeasurableConstSMul Γ₁ B]
    [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C]
    [MulAction Γ₂ C] [MeasurableConstSMul Γ₂ C]
    [MetricSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction Γ₂ H] [IsIsometricSMul Γ₂ H]
    {m : Measure Ω} [SFinite m] [SMulInvariantMeasure Γ₁ Ω m] [SMulInvariantMeasure Γ₂ Ω m]
    {ν : Measure B} [IsProbabilityMeasure ν] (hν : ∀ g : Γ₁, ν.map (g • ·) ≪ ν)
    (hm : m ≠ 0) {D : Set Ω} (hD : IsFundamentalDomain Γ₁ D m) (hDfin : m D ≠ ∞)
    (herg : ErgodicOnPairs Γ₁ Γ₂ m ν)
    (hfam : HasEquivariantFamily (C := C) Γ₁ Γ₂ m ν)
    (hinv : NoInvariantProbability Γ₂ C)
    (hcen : HasCentre Γ₂ C H)
    (hκ : HasGauge Γ₂ C) :
    HasBoundaryMap (C := C) Γ₁ Γ₂ m ν := by
  letI : MulAction (Γ₁ × Γ₂) Ω := MulAction.prodOfSMulCommClass Γ₁ Γ₂ Ω
  letI : MulAction (Γ₁ × Γ₂) B := MulAction.compHom B (MonoidHom.fst Γ₁ Γ₂)
  letI : MulAction (Γ₁ × Γ₂) C := MulAction.compHom C (MonoidHom.snd Γ₁ Γ₂)
  letI : MulAction (Γ₁ × Γ₂) H := MulAction.compHom H (MonoidHom.snd Γ₁ Γ₂)
  haveI : MeasurableConstSMul (Γ₁ × Γ₂) Ω :=
    ⟨fun l => (measurable_const_smul l.1 : Measurable fun ω : Ω => l.1 • ω).comp
      (measurable_const_smul l.2 : Measurable fun ω : Ω => l.2 • ω)⟩
  haveI : MeasurableConstSMul (Γ₁ × Γ₂) B :=
    ⟨fun l => (measurable_const_smul l.1 : Measurable fun b : B => l.1 • b)⟩
  haveI : MeasurableConstSMul (Γ₁ × Γ₂) C :=
    ⟨fun l => (measurable_const_smul l.2 : Measurable fun c : C => l.2 • c)⟩
  haveI : IsIsometricSMul (Γ₁ × Γ₂) H :=
    ⟨fun l => (isometry_smul H l.2 : Isometry fun z : H => l.2 • z)⟩
  have hmq : ∀ l : Γ₁ × Γ₂, QuasiMeasurePreserving (fun ω : Ω => l • ω) m m := fun l =>
    ((measurePreserving_smul l.1 m).comp
      (measurePreserving_smul l.2 m)).quasiMeasurePreserving
  have hνq : ∀ l : Γ₁ × Γ₂, QuasiMeasurePreserving (fun b : B => l • b) ν ν := fun l =>
    ⟨(measurable_const_smul l.1 : Measurable fun b : B => l.1 • b).aemeasurable, hν l.1⟩
  have herg' : PairErgodic (Γ₁ × Γ₂) m ν := fun s hs hsinv =>
    herg s hs fun g h ω b b' => hsinv (g, h) ω b b'
  have hno : NoFamily (Γ₁ × Γ₂) C m := by
    intro τ hτ hτeq
    refine false_of_family hm hD hDfin hinv τ (fun g => ?_) fun h => ?_
    · filter_upwards [hτeq (g, 1)] with ω hω
      have h1 : τ (g • (1 : Γ₂) • ω) = (τ ω).map fun c : C => (1 : Γ₂) • c := hω
      simp only [one_smul] at h1
      rw [h1]
      exact Measure.map_id
    · filter_upwards [hτeq (1, h)] with ω hω
      have h1 : τ ((1 : Γ₁) • h • ω) = (τ ω).map fun c : C => h • c := hω
      rwa [one_smul] at h1
  obtain ⟨p, hpm, hp⟩ := hfam
  haveI := hpm
  obtain ⟨cen, vis, hvm, hcm, hceq, hvis⟩ := hcen
  obtain ⟨κ, hκc, hκ0, hκd, hκl⟩ := hκ
  obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ := exists_boundaryMap_oneGroup (Λ := Γ₁ × Γ₂) (H := H)
    hmq hνq herg' hm hno p (fun l => hp l.1 l.2)
    ⟨cen, vis, hvm, hcm, fun l => hceq l.2, fun l => hvis l.2⟩
    ⟨κ, hκc, hκ0, hκd, fun l => hκl l.2⟩
  exact ⟨Φ, hΦ, fun g h => hΦeq (g, h), hΦ0⟩

/-- The conclusion for single points `ω`. -/
theorem boundaryMap_fibrewise {Γ₁ Γ₂ Ω B C : Type*} [Group Γ₁] [Group Γ₂] [Countable Γ₁]
    [Countable Γ₂] [MeasurableSpace Ω] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω]
    [MeasurableSpace B] [MulAction Γ₁ B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [MulAction Γ₂ C]
    {m : Measure Ω} {ν : Measure B} [SFinite ν] {Φ : Ω × B → C} (hΦ : Measurable Φ)
    (heq : ∀ (g : Γ₁) (h : Γ₂), ∀ᵐ x ∂m.prod ν, Φ (g • h • x.1, g • x.2) = h • Φ x)
    (h0 : ∀ᵐ ω ∂m, ∀ c, ν {b | Φ (ω, b) = c} = 0) :
    ∀ᵐ ω ∂m, (∀ (g : Γ₁) (h : Γ₂), ∀ᵐ b ∂ν, Φ (g • h • ω, g • b) = h • Φ (ω, b)) ∧
      ∀ μ : Measure B, μ ≪ ν → ∀ c, μ.map (fun b => Φ (ω, b)) {c} = 0 := by
  have h1 : ∀ᵐ ω ∂m, ∀ (g : Γ₁) (h : Γ₂), ∀ᵐ b ∂ν, Φ (g • h • ω, g • b) = h • Φ (ω, b) :=
    ae_all_iff.2 fun g => ae_all_iff.2 fun h => Measure.ae_ae_of_ae_prod (heq g h)
  filter_upwards [h1, h0] with ω h2 h3
  refine ⟨h2, fun μ hμ c => ?_⟩
  have hΦω : Measurable fun b => Φ (ω, b) := hΦ.comp measurable_prodMk_left
  rw [Measure.map_apply hΦω (measurableSet_singleton c)]
  exact hμ (h3 c)

end HyperbolicLatticeCouplings.Lib.Taut.Boundary
