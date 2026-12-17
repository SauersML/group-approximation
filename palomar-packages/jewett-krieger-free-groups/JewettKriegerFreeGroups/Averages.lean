/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Models

/-!
# Averages over almost invariant sets in a uniquely ergodic system

Let `G` act continuously on a compact Hausdorff space `Y` with only one invariant regular Borel
probability measure `ν`. If probability measures `ρ 0, ρ 1, ...` on `Y` are asymptotically
invariant, then `∫ F dρ_n` tends to `∫ F dν` for every continuous `F`
(`tendsto_integral_of_almost_invariant`): each limit along an ultrafilter is a positive invariant
functional, so by the theorem of Riesz, Markov and Kakutani it is an invariant measure, so it is
`ν`.

The measures `ρ_n` come from an action on a probability space `(X, μ)`, a map `φ : X → Y` that
commutes with the group almost everywhere, and asymptotically invariant sets `A_n` in `X`
(`tendsto_integral_cond`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise symmDiff CompactlySupported

namespace JewettKriegerFreeGroups

universe u v w

section Limit

variable {G : Type u} [Group G] {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- The function `y ↦ F (g y)`. -/
def shift (g : G) (F : C(Y, ℝ)) : C(Y, ℝ) := F.comp ⟨fun y => g • y, continuous_const_smul g⟩

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
@[simp] theorem shift_apply (g : G) (F : C(Y, ℝ)) (y : Y) : shift g F y = F (g • y) := rfl

omit [T2Space Y] in
/-- A continuous function on a compact space is integrable for every finite measure. -/
theorem integrable_continuousMap (ρ : Measure Y) [IsFiniteMeasure ρ] (F : C(Y, ℝ)) :
    Integrable F ρ :=
  Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖ (ae_of_all _ F.norm_coe_le_norm)

/-- A positive linear functional on `C(Y, ℝ)` that is invariant and has the value `1` at the
constant `1` is given by an invariant regular probability measure. -/
theorem exists_invariant_measure (L : C(Y, ℝ) → ℝ) (hadd : ∀ F H, L (F + H) = L F + L H)
    (hsmul : ∀ (c : ℝ) F, L (c • F) = c * L F) (hpos : ∀ F : C(Y, ℝ), (∀ y, 0 ≤ F y) → 0 ≤ L F)
    (hone : L 1 = 1) (hinv : ∀ (g : G) F, L (shift g F) = L F) :
    ∃ m : Measure Y, m.Regular ∧ IsProbabilityMeasure m ∧ SMulInvariantMeasure G Y m ∧
      ∀ F : C(Y, ℝ), ∫ y, F y ∂m = L F := by
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun f h => hadd f.toContinuousMap h.toContinuousMap
      map_smul' := fun c f => hsmul c f.toContinuousMap }
    (fun f hf => hpos f.toContinuousMap fun y => CompactlySupportedContinuousMap.le_def.mp hf y)
  have key : ∀ F : C(Y, ℝ), ∫ y, F y ∂(RealRMK.rieszMeasure Λ) = L F := fun F =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv F)
  have hreg : (RealRMK.rieszMeasure Λ).Regular := inferInstance
  have hfin : IsFiniteMeasure (RealRMK.rieszMeasure Λ) := inferInstance
  generalize RealRMK.rieszMeasure Λ = m at key hreg hfin
  refine ⟨m, hreg, ?_, ⟨fun g _ hs => ?_⟩, key⟩
  · rw [isProbabilityMeasure_iff_real]
    have h := key 1
    rw [hone] at h
    simpa using h
  · have hmeas : Measurable fun y : Y => g • y := (continuous_const_smul g).measurable
    have hmap : m.map (fun y => g • y) = m := by
      have h1 : (m.map (fun y => g • y)).Regular := Measure.Regular.map (Homeomorph.smul g)
      refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
      rw [integral_map hmeas.aemeasurable (map_continuous f).aestronglyMeasurable]
      have h2 := key (shift g f.toContinuousMap)
      rw [hinv, ← key f.toContinuousMap] at h2
      exact h2
    rw [← Measure.map_apply hmeas hs, hmap]

/-- **Averages converge in a uniquely ergodic system.** Let `ν` be the only invariant regular
probability measure on `Y`, and let the probability measures `ρ n` be asymptotically invariant.
Then `∫ F dρ_n` tends to `∫ F dν` for every continuous `F`. -/
theorem tendsto_integral_of_almost_invariant {ν : Measure Y}
    (hν : ∀ ν' : Measure Y, ν'.Regular → IsProbabilityMeasure ν' → SMulInvariantMeasure G Y ν' →
      ν' = ν)
    (ρ : ℕ → Measure Y) (hρ : ∀ n, IsProbabilityMeasure (ρ n))
    (hinv : ∀ (g : G) (F : C(Y, ℝ)),
      Tendsto (fun n => ∫ y, F (g • y) ∂ρ n - ∫ y, F y ∂ρ n) atTop (𝓝 0))
    (F : C(Y, ℝ)) : Tendsto (fun n => ∫ y, F y ∂ρ n) atTop (𝓝 (∫ y, F y ∂ν)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hint : ∀ n (F : C(Y, ℝ)), Integrable F (ρ n) := fun n F => integrable_continuousMap (ρ n) F
  have hex : ∀ F : C(Y, ℝ), ∃ l, Tendsto (fun n => ∫ y, F y ∂ρ n) U (𝓝 l) := by
    intro F
    have hb : ∀ n, ∫ y, F y ∂ρ n ∈ Set.Icc (-‖F‖) ‖F‖ := by
      intro n
      have h := norm_integral_le_of_norm_le_const (μ := ρ n) (ae_of_all _ F.norm_coe_le_norm)
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
      exact abs_le.mp h
    have hmem : ∀ᶠ n in (U : Filter ℕ), ∫ y, F y ∂ρ n ∈ Set.Icc (-‖F‖) ‖F‖ :=
      Eventually.of_forall hb
    obtain ⟨l, -, hl⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
      (isCompact_Icc (a := -‖F‖) (b := ‖F‖)) (U.map fun n => ∫ y, F y ∂ρ n)
      (Ultrafilter.mem_map.mpr hmem)
    exact ⟨l, hl⟩
  choose L hL using hex
  obtain ⟨m, hreg, hprob, hm, hmL⟩ := exists_invariant_measure (G := G) L
    (fun F H => tendsto_nhds_unique (hL (F + H)) (((hL F).add (hL H)).congr fun n =>
      (integral_add (hint n F) (hint n H)).symm))
    (fun c F => tendsto_nhds_unique (hL (c • F)) (((hL F).const_mul c).congr fun _ =>
      (integral_const_mul c fun y => F y).symm))
    (fun F hF => ge_of_tendsto' (hL F) fun _ => integral_nonneg fun y => hF y)
    (tendsto_nhds_unique (hL 1) (tendsto_const_nhds.congr fun _ => by simp))
    (fun g F => sub_eq_zero.mp (tendsto_nhds_unique ((hL (shift g F)).sub (hL F))
      ((hinv g F).mono_left hU)))
  have h := hL F
  rw [← hmL F, hν m hreg hprob hm] at h
  exact h

end Limit

section Sets

variable {G : Type u} [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
  {μ : Measure X}

/-- The integral for the normalised restriction of `μ` to `A`. -/
theorem integral_cond_eq (A : Set X) (h : X → ℝ) :
    ∫ x, h x ∂μ[|A] = (μ.real A)⁻¹ * ∫ x in A, h x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def]

/-- The integrals of a bounded function over two sets differ by at most the bound times the
measure of the symmetric difference. -/
theorem abs_setIntegral_sub_le [IsFiniteMeasure μ] {h : X → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |∫ x in B, h x ∂μ - ∫ x in A, h x ∂μ| ≤ C * μ.real (B ∆ A) := by
  have hi : Integrable h μ := Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ hC)
  rw [← integral_indicator hA, ← integral_indicator hB,
    ← integral_sub (hi.indicator hB) (hi.indicator hA)]
  have hS : MeasurableSet (B ∆ A) := hB.symmDiff hA
  have h1 : Integrable ((B ∆ A).indicator fun _ => C) μ := (integrable_const C).indicator hS
  have hpt : ∀ x, ‖B.indicator h x - A.indicator h x‖ ≤ (B ∆ A).indicator (fun _ => C) x := by
    intro x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [Set.indicator, Set.mem_symmDiff, hxA, hxB, hC x]
  have h2 := norm_integral_le_of_norm_le h1 (ae_of_all μ hpt)
  rw [integral_indicator_const C hS, smul_eq_mul, mul_comm, Real.norm_eq_abs] at h2
  exact h2

variable [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]

/-- Moving a bounded function by `g` changes its average over `A` by at most its bound times
`μ (g A ∆ A) / μ A`. -/
theorem abs_integral_cond_smul_sub_le [IsFiniteMeasure μ] {h : X → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) {A : Set X} (hA : MeasurableSet A) (g : G) :
    |∫ x, h (g • x) ∂μ[|A] - ∫ x, h x ∂μ[|A]| ≤ C * (μ.real ((g • A) ∆ A) / μ.real A) := by
  have hpre : (fun x : X => g • x) ⁻¹' (g • A) = A := by
    ext x
    simp [Set.smul_mem_smul_set_iff]
  have h1 := (measurePreserving_smul g μ).setIntegral_preimage_emb
    (measurableEmbedding_const_smul g) h (g • A)
  rw [hpre] at h1
  rw [integral_cond_eq, integral_cond_eq, h1, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  calc (μ.real A)⁻¹ * |∫ x in g • A, h x ∂μ - ∫ x in A, h x ∂μ|
      ≤ (μ.real A)⁻¹ * (C * μ.real ((g • A) ∆ A)) :=
        mul_le_mul_of_nonneg_left (abs_setIntegral_sub_le hh hC hA (hA.const_smul g))
          (inv_nonneg.mpr measureReal_nonneg)
    _ = C * (μ.real ((g • A) ∆ A) / μ.real A) := by ring

variable {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Averages over almost invariant sets.** Let `φ : X → Y` be measurable and equivariant almost
everywhere, where `Y` has only one invariant regular probability measure `ν`. Then for
asymptotically invariant sets `A_n ⊆ X` and continuous `F` the averages of `F ∘ φ` over `A_n` tend
to `∫ F dν`. -/
theorem tendsto_integral_cond [IsFiniteMeasure μ] {ν : Measure Y}
    (hν : ∀ ν' : Measure Y, ν'.Regular → IsProbabilityMeasure ν' → SMulInvariantMeasure G Y ν' →
      ν' = ν)
    {φ : X → Y} (hφ : Measurable φ) (heq : ∀ g : G, ∀ᵐ x ∂μ, φ (g • x) = g • φ x)
    {A : ℕ → Set X} (hA : AsymptoticallyInvariant G μ A) (F : C(Y, ℝ)) :
    Tendsto (fun n => ∫ x, F (φ x) ∂μ[|A n]) atTop (𝓝 (∫ y, F y ∂ν)) := by
  have hprob : ∀ n, IsProbabilityMeasure (μ[|A n]) := fun n =>
    cond_isProbabilityMeasure (hA.2.1 n)
  have hmap : ∀ n (H : C(Y, ℝ)), ∫ y, H y ∂(μ[|A n]).map φ = ∫ x, H (φ x) ∂μ[|A n] := fun _ H =>
    integral_map hφ.aemeasurable H.continuous.aestronglyMeasurable
  have hinv : ∀ (g : G) (H : C(Y, ℝ)), Tendsto (fun n =>
      ∫ y, H (g • y) ∂(μ[|A n]).map φ - ∫ y, H y ∂(μ[|A n]).map φ) atTop (𝓝 0) := by
    intro g H
    have hb : ∀ n, ‖∫ y, H (g • y) ∂(μ[|A n]).map φ - ∫ y, H y ∂(μ[|A n]).map φ‖
        ≤ ‖H‖ * (μ.real ((g • A n) ∆ A n) / μ.real (A n)) := by
      intro n
      have hac : μ[|A n] ≪ μ := cond_absolutelyContinuous
      have h1 : ∫ y, H (g • y) ∂(μ[|A n]).map φ = ∫ x, H (φ (g • x)) ∂μ[|A n] := by
        rw [show ∫ y, H (g • y) ∂(μ[|A n]).map φ = ∫ x, H (g • φ x) ∂μ[|A n] from
          hmap n (shift g H)]
        refine integral_congr_ae ?_
        filter_upwards [hac.ae_le (heq g)] with x hx
        rw [hx]
      rw [h1, hmap n H, Real.norm_eq_abs]
      exact abs_integral_cond_smul_sub_le (h := fun x => H (φ x))
        (H.continuous.measurable.comp hφ)
        (fun x => (Real.norm_eq_abs _).symm.trans_le (H.norm_coe_le_norm (φ x))) (hA.1 n) g
    refine squeeze_zero_norm hb ?_
    simpa using (hA.2.2 g).const_mul ‖H‖
  exact (tendsto_integral_of_almost_invariant hν (fun n => (μ[|A n]).map φ)
    (fun _ => inferInstance) hinv F).congr fun n => hmap n F

end Sets

end JewettKriegerFreeGroups
