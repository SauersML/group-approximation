/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Probability.Kernel.Basic

/-!
# An equivariant family over a coupling gives an invariant probability measure

`Γ₁` and `Γ₂` act on `(Ω, m)`, the actions commute and preserve `m`, and `Γ₁` has a fundamental
domain `D` of finite measure.  If a measurable family `τ` of probability measures on `C`, indexed
by `Ω`, is invariant under `Γ₁` and equivariant under `Γ₂`, almost everywhere, then its mean over
`D` is a probability measure on `C` that is invariant under `Γ₂`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {Γ₁ Γ₂ Ω C : Type*} [Group Γ₁] [Group Γ₂] [Countable Γ₁]
  [MeasurableSpace Ω] [MulAction Γ₁ Ω] [MulAction Γ₂ Ω] [SMulCommClass Γ₁ Γ₂ Ω]
  [MeasurableConstSMul Γ₁ Ω] [MeasurableConstSMul Γ₂ Ω]
  [MeasurableSpace C] [MulAction Γ₂ C] [MeasurableConstSMul Γ₂ C]
  {m : Measure Ω} [SMulInvariantMeasure Γ₁ Ω m] [SMulInvariantMeasure Γ₂ Ω m]

/-- The integral over `D` of a function that is almost everywhere invariant under `Γ₁` does not
change when the function is moved by an element of `Γ₂`. -/
theorem setLIntegral_smul_eq {D : Set Ω} (hD : IsFundamentalDomain Γ₁ D m) {f : Ω → ℝ≥0∞}
    (hf : ∀ g : Γ₁, ∀ᵐ ω ∂m, f (g • ω) = f ω) (h : Γ₂) :
    ∫⁻ ω in D, f (h • ω) ∂m = ∫⁻ ω in D, f ω ∂m := by
  haveI : SMulCommClass Γ₂ Γ₁ Ω := SMulCommClass.symm Γ₁ Γ₂ Ω
  have hFinv : ∀ (g : Γ₁) (ω : Ω), (⨆ k : Γ₁, f (k • g • ω)) = ⨆ k : Γ₁, f (k • ω) := by
    intro g ω
    simp only [smul_smul]
    exact (Equiv.mulRight g).iSup_comp (g := fun k : Γ₁ => f (k • ω))
  have hFae : ∀ᵐ ω ∂m, f ω = ⨆ k : Γ₁, f (k • ω) := by
    filter_upwards [ae_all_iff.2 hf] with ω hω
    simp only [hω, iSup_const]
  have hFae' : ∀ᵐ ω ∂m, f (h • ω) = ⨆ k : Γ₁, f (k • h • ω) :=
    (measurePreserving_smul h m).quasiMeasurePreserving.ae hFae
  calc ∫⁻ ω in D, f (h • ω) ∂m
      = ∫⁻ ω in D, (⨆ k : Γ₁, f (k • h • ω)) ∂m :=
        lintegral_congr_ae (ae_restrict_of_ae hFae')
    _ = ∫⁻ ω in (fun ω : Ω => h • ω) '' D, (⨆ k : Γ₁, f (k • ω)) ∂m :=
        (measurePreserving_smul h m).setLIntegral_comp_emb (measurableEmbedding_const_smul h)
          (fun ω => ⨆ k : Γ₁, f (k • ω)) D
    _ = ∫⁻ ω in D, (⨆ k : Γ₁, f (k • ω)) ∂m := by
        rw [Set.image_smul]
        exact (hD.smul_of_comm h).setLIntegral_eq hD _ hFinv
    _ = ∫⁻ ω in D, f ω ∂m :=
        (lintegral_congr_ae (ae_restrict_of_ae hFae)).symm

/-- **No equivariant family over `Ω`.** -/
theorem false_of_family (hm : m ≠ 0) {D : Set Ω} (hD : IsFundamentalDomain Γ₁ D m)
    (hDfin : m D ≠ ∞)
    (hinv : ∀ μ : Measure C, IsProbabilityMeasure μ → ¬ ∀ h : Γ₂, μ.map (h • ·) = μ)
    (τ : Kernel Ω C) [IsMarkovKernel τ] (h1 : ∀ g : Γ₁, ∀ᵐ ω ∂m, τ (g • ω) = τ ω)
    (h2 : ∀ h : Γ₂, ∀ᵐ ω ∂m, τ (h • ω) = (τ ω).map (h • ·)) : False := by
  have hD0 : m D ≠ 0 := hD.measure_ne_zero hm
  have hbind : ∀ {s : Set C}, MeasurableSet s →
      (m.restrict D).bind τ s = ∫⁻ ω in D, τ ω s ∂m :=
    fun hs => Measure.bind_apply hs τ.measurable.aemeasurable
  refine hinv ((m D)⁻¹ • (m.restrict D).bind τ) ⟨?_⟩ fun h => Measure.ext fun s hs => ?_
  · rw [Measure.smul_apply, hbind MeasurableSet.univ]
    simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hD0 hDfin
  · have hh : Measurable fun c : C => h • c := measurable_const_smul h
    rw [Measure.map_apply hh hs, Measure.smul_apply, Measure.smul_apply, hbind (hh hs), hbind hs]
    congr 1
    rw [← setLIntegral_smul_eq (Γ₂ := Γ₂) hD (f := fun ω => τ ω s)
      (fun g => (h1 g).mono fun ω hω => by simp only [hω]) h]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2 h] with ω hω
    simp only [hω, Measure.map_apply hh hs]

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
