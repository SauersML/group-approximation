/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.Coupling
public import QuaternionicCayleyMERigidity.Taut.Boundary.Main
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Amenable
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Ergodic
public import QuaternionicCayleyMERigidity.Taut.Ergodic.NoInvariant
public import QuaternionicCayleyMERigidity.Taut.Frame.Defs
public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement

/-!
# Both boundary maps of a coupling

`A` and `B` are countable groups that act on a locally compact group `G` by left multiplications,
and through `G` on a proper metric space `H` and on its compact boundary `S`; both have a Borel
fundamental domain in `H` with compact closure.  For an ergodic coupling `(Ω, m)` of `A` and `B`
there are measurable maps `Φ, Φ' : Ω × S → S` with

  `Φ ((a, b) ω, a s) = b Φ (ω, s)`,    `Φ' ((a, b) ω, b s) = a Φ' (ω, s)`

almost everywhere, and the images of the measure `ν` of `S` have no atoms
(`exists_boundaryMap_left`, `exists_boundaryMap_right`).

This puts together `exists_boundaryMap` and the three theorems about ergodicity, amenability and
invariant measures.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

section Maps

variable {A B G S H Ω : Type*} [Group A] [Group B] [Countable A] [Countable B]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace S] [CompactSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [MulAction G S] [ContinuousSMul G S] [MulAction.IsPretransitive G S]
  [MetricSpace H] [ProperSpace H] [MeasurableSpace H] [BorelSpace H] [MulAction G H]
  [ContinuousSMul G H] [IsIsometricSMul G H]
  [MulAction A G] [IsScalarTower A G G] [MulAction A S] [IsScalarTower A G S] [MulAction A H]
  [IsScalarTower A G H]
  [MulAction B G] [IsScalarTower B G G] [MulAction B S] [IsScalarTower B G S] [MulAction B H]
  [IsScalarTower B G H]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [MulAction (A × B) Ω] {m : Measure Ω}
  {ν : Measure S} [IsProbabilityMeasure ν] [NullSingletonClass ν]

/-- **The boundary map from the first side to the second.** -/
theorem exists_boundaryMap_left [ProperlyDiscontinuousSMul A H] (hc : IsCoupling A B m)
    (he : IsErgodic A B m)
    (hν : ∀ g : G, MeasureTheory.QuasiMeasurePreserving (fun s : S => g • s) ν ν)
    (N : Ergodic.NorthSouth G S) (R : Ergodic.Rays A H S) (o : H)
    (hproper : ∀ L : Set H, IsCompact L → ∃ C : Set G, IsCompact C ∧ ∀ g : G, g • o ∈ L → g ∈ C)
    (hA : HasCompactFundamentalDomain A H) (hB : HasCompactFundamentalDomain B H)
    (hcen : HasCentre G S H) (hκ : HasGauge G S) :
    ∃ Φ : Ω × S → S, Measurable Φ ∧
      (∀ (a : A) (b : B), ∀ᵐ ω ∂m, ∀ᵐ s ∂ν, Φ ((a, b) • ω, a • s) = b • Φ (ω, s)) ∧
      ∀ᵐ ω ∂m, ∀ c, ν {s | Φ (ω, s) = c} = 0 := by
  letI : MulAction A Ω := MulAction.compHom Ω (MonoidHom.inl A B)
  letI : MulAction B Ω := MulAction.compHom Ω (MonoidHom.inr A B)
  have hab : ∀ (a : A) (b : B) (ω : Ω), a • b • ω = (a, b) • ω := fun a b ω => by
    change ((a, 1) : A × B) • ((1, b) : A × B) • ω = _
    rw [smul_smul, Prod.mk_mul_mk, mul_one, one_mul]
  have hba : ∀ (a : A) (b : B) (ω : Ω), b • a • ω = (a, b) • ω := fun a b ω => by
    change ((1, b) : A × B) • ((a, 1) : A × B) • ω = _
    rw [smul_smul, Prod.mk_mul_mk, mul_one, one_mul]
  haveI : SMulCommClass A B Ω := ⟨fun a b ω => (hab a b ω).trans (hba a b ω).symm⟩
  have hmA : ∀ a : A, MeasurePreserving (fun ω : Ω => a • ω) m m := fun a =>
    ⟨hc.measurable_smul (a, 1), hc.invariant (a, 1)⟩
  have hmB : ∀ b : B, MeasurePreserving (fun ω : Ω => b • ω) m m := fun b =>
    ⟨hc.measurable_smul (1, b), hc.invariant (1, b)⟩
  haveI : MeasurableConstSMul A Ω := ⟨fun a => (hmA a).measurable⟩
  haveI : MeasurableConstSMul B Ω := ⟨fun b => (hmB b).measurable⟩
  haveI : SMulInvariantMeasure A Ω m :=
    ⟨fun a s hs => (hmA a).measure_preimage hs.nullMeasurableSet⟩
  haveI : SMulInvariantMeasure B Ω m :=
    ⟨fun b s hs => (hmB b).measure_preimage hs.nullMeasurableSet⟩
  haveI : ContinuousConstSMul A S := continuousConstSMul_through (G := G)
  haveI : ContinuousConstSMul B S := continuousConstSMul_through (G := G)
  haveI : IsIsometricSMul A H := isIsometricSMul_through (G := G)
  haveI : IsIsometricSMul B H := isIsometricSMul_through (G := G)
  haveI : MeasurableConstSMul A S := ⟨fun a => (continuous_const_smul a).measurable⟩
  haveI : MeasurableConstSMul B S := ⟨fun b => (continuous_const_smul b).measurable⟩
  haveI : Nonempty S := nonempty_of_isProbabilityMeasure ν
  haveI : Infinite S := by
    refine not_finite_iff_infinite.1 fun hf => ?_
    have h1 : ν univ = 0 := (toFinite (univ : Set S)).measure_zero ν
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have hνA : ∀ a : A, MeasureTheory.QuasiMeasurePreserving (fun s : S => a • s) ν ν := fun a => by
    have h1 : (fun s : S => a • s) = fun s => (a • (1 : G)) • s :=
      funext fun s => (smul_one_smul G a s).symm
    rw [h1]
    exact hν _
  obtain ⟨Y, hY⟩ := hc.left
  obtain ⟨X, hX⟩ := hc.right
  have hYd : IsFundamentalDomain A Y m :=
    isFundamentalDomain_of_ae_existsUnique hY.measurableSet hY.existsUnique
  have hXd : IsFundamentalDomain B X m :=
    isFundamentalDomain_of_ae_existsUnique hX.measurableSet hX.existsUnique
  haveI : SigmaFinite m := sigmaFinite_of_domain hmA hY.measurableSet hY.measure_ne_top
    (hY.existsUnique.mono fun ω hω => hω.exists)
  obtain ⟨F, hFm, hFc, hFu⟩ := hA
  obtain ⟨F', hFm', hFc', hFu'⟩ := hB
  obtain ⟨D, hD, hDfin⟩ := exists_domain_haar (A := A) (Measure.haar : Measure G) o hproper
    hFm hFc hFu
  obtain ⟨D', hD', hDfin'⟩ := exists_domain_haar (A := B) (Measure.haar : Measure G) o hproper
    hFm' hFc' hFu'
  have herg : ErgodicOnPairs A B m ν :=
    Ergodic.ergodicityStatement G S Ω A B Measure.haar D m X ν N hD hDfin hXd hX.measure_ne_top hν
      fun s hs h => he s hs fun g => by
        ext ω
        have h1 := h g.1 g.2 ω
        rwa [hab] at h1
  have hfam : HasEquivariantFamily (C := S) A B m ν :=
    Ergodic.amenabilityStatement H S S Ω A B (closure F) m X ν R hFc
      (fun y => (hFu y).exists.imp fun a ha => subset_closure ha) hXd hνA
  have hinv : NoInvariantProbability B S :=
    Ergodic.noInvariantProbabilityStatement G S B Measure.haar D' N hD' hDfin'
  obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ := exists_boundaryMap (fun a => (hνA a).absolutelyContinuous)
    hc.ne_zero hYd hY.measure_ne_top herg hfam hinv
    (HasCentre.through (A := B) hcen) (HasGauge.through (A := B) hκ)
  refine ⟨Φ, hΦ, fun a b => ?_, hΦ0⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (hΦeq a b)] with ω hω
  filter_upwards [hω] with s hs
  rwa [hab] at hs

/-- **The boundary map from the second side to the first.** -/
theorem exists_boundaryMap_right [ProperlyDiscontinuousSMul B H] (hc : IsCoupling A B m)
    (he : IsErgodic A B m)
    (hν : ∀ g : G, MeasureTheory.QuasiMeasurePreserving (fun s : S => g • s) ν ν)
    (N : Ergodic.NorthSouth G S) (R : Ergodic.Rays B H S) (o : H)
    (hproper : ∀ L : Set H, IsCompact L → ∃ C : Set G, IsCompact C ∧ ∀ g : G, g • o ∈ L → g ∈ C)
    (hA : HasCompactFundamentalDomain A H) (hB : HasCompactFundamentalDomain B H)
    (hcen : HasCentre G S H) (hκ : HasGauge G S) :
    ∃ Φ : Ω × S → S, Measurable Φ ∧
      (∀ (a : A) (b : B), ∀ᵐ ω ∂m, ∀ᵐ s ∂ν, Φ ((a, b) • ω, b • s) = a • Φ (ω, s)) ∧
      ∀ᵐ ω ∂m, ∀ c, ν {s | Φ (ω, s) = c} = 0 := by
  letI : MulAction (B × A) Ω :=
    MulAction.compHom Ω (MulEquiv.prodComm : B × A ≃* A × B).toMonoidHom
  have hc' : IsCoupling B A m := by
    refine ⟨fun g => hc.measurable_smul (g.2, g.1), fun g => hc.invariant (g.2, g.1), hc.ne_zero,
      ?_, ?_⟩
    · obtain ⟨X, hX⟩ := hc.right
      exact ⟨X, hX.measurableSet, hX.measure_ne_top, hX.existsUnique⟩
    · obtain ⟨Y, hY⟩ := hc.left
      exact ⟨Y, hY.measurableSet, hY.measure_ne_top, hY.existsUnique⟩
  have he' : IsErgodic B A m := fun E hE h => he E hE fun g => h (g.2, g.1)
  obtain ⟨Φ, hΦ, hΦeq, hΦ0⟩ :=
    exists_boundaryMap_left hc' he' hν N R o hproper hB hA hcen hκ
  exact ⟨Φ, hΦ, fun a b => hΦeq b a, hΦ0⟩

end Maps

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
