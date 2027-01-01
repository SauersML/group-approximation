/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Disintegration over the space of orbits

`IsDisintegration μ p κ` says that the measure `μ` on `X` is put together from the measures `κ b`,
where `κ b` belongs to the point `b` of the image of `p : X → B`. No assumption is made on the
measurable space `B`, because it will be the space of orbits of a group action
(`OrbitSpace Γ X`), whose measurable sets are the invariant measurable sets of `X`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

section Disintegration

variable {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]

/-- `μ` is the average of the probability measures `κ b`, and `κ b` lives over the point `b`. -/
structure IsDisintegration (μ : Measure X) (p : X → B) (κ : Kernel B X) : Prop where
  eq : μ.map p ⊗ₘ κ = μ.map fun x => (p x, x)

theorem exists_disintegration [StandardBorelSpace X] [Nonempty X] (μ : Measure X)
    [IsFiniteMeasure μ] {p : X → B} (hp : Measurable p) :
    ∃ κ : Kernel B X, IsMarkovKernel κ ∧ IsDisintegration μ p κ := by
  let ρ : Measure (B × X) := μ.map fun x => (p x, x)
  haveI : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (μ.map fun x => (p x, x)))
  have h1 : ρ.fst = μ.map p := Measure.fst_map_prodMk hp measurable_id
  refine ⟨ρ.condKernel, inferInstance, ⟨?_⟩⟩
  rw [← h1]
  exact ρ.disintegrate ρ.condKernel

namespace IsDisintegration

variable {μ : Measure X} [IsFiniteMeasure μ] {p : X → B} {κ : Kernel B X} [IsMarkovKernel κ]
  (h : IsDisintegration μ p κ) (hp : Measurable p)

include h hp

omit [IsFiniteMeasure μ] [IsMarkovKernel κ] in
theorem measurePreserving_snd : MeasurePreserving Prod.snd (μ.map p ⊗ₘ κ) μ :=
  ⟨measurable_snd, by
    have hg : Measurable fun x : X => (p x, x) := hp.prodMk measurable_id
    rw [h.eq, Measure.map_map measurable_snd hg]
    exact Measure.map_id⟩

theorem ae {Q : X → Prop} (hQ : ∀ᵐ x ∂μ, Q x) : ∀ᵐ b ∂μ.map p, ∀ᵐ x ∂κ b, Q x :=
  Measure.ae_ae_of_ae_compProd (p := fun z : B × X => Q z.2)
    ((h.measurePreserving_snd hp).quasiMeasurePreserving.ae hQ)

/-- Conversely, a measurable set that is null for almost all `κ b` is null. -/
theorem measure_eq {E : Set X} (hE : MeasurableSet E) : ∫⁻ b, κ b E ∂μ.map p = μ E := by
  have h1 := Measure.compProd_apply (μ := μ.map p) (κ := κ) (measurable_snd hE)
  rw [(h.measurePreserving_snd hp).measure_preimage hE.nullMeasurableSet] at h1
  exact h1.symm

theorem measure_eq_zero {E : Set X} (hE : MeasurableSet E) (h0 : ∀ᵐ b ∂μ.map p, κ b E = 0) :
    μ E = 0 := by
  rw [← h.measure_eq hp hE]
  exact (lintegral_congr_ae h0).trans lintegral_zero

/-- `κ b` lives on the fibre over `b`, as far as measurable functions of `b` can tell. -/
theorem ae_fibre {V : Type*} [MeasurableSpace V] [MeasurableEq V] {g : B → V} (hg : Measurable g) :
    ∀ᵐ b ∂μ.map p, ∀ᵐ x ∂κ b, g (p x) = g b := by
  refine Measure.ae_ae_of_ae_compProd (p := fun z : B × X => g (p z.2) = g z.1) ?_
  rw [h.eq]
  exact (ae_map_iff (hp.prodMk measurable_id).aemeasurable (measurableSet_eq_fun
    (hg.comp (hp.comp measurable_snd)) (hg.comp measurable_fst))).2
      (Filter.Eventually.of_forall fun x => rfl)

theorem integrable {f : X → ℝ} (hf : Integrable f μ) : ∀ᵐ b ∂μ.map p, Integrable f (κ b) := by
  have h1 : Integrable (fun z : B × X => f z.2) (μ.map p ⊗ₘ κ) :=
    (h.measurePreserving_snd hp).integrable_comp_of_integrable hf
  exact ((Measure.integrable_compProd_iff h1.1).1 h1).1

theorem lintegral_eq {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, ∫⁻ x, f x ∂κ b ∂μ.map p = ∫⁻ x, f x ∂μ :=
  (Measure.lintegral_compProd (μ := μ.map p) (κ := κ) (hf.comp measurable_snd)).symm.trans
    ((h.measurePreserving_snd hp).lintegral_comp hf)

/-- A transformation that preserves `μ` and the fibres preserves almost every `κ b`. -/
theorem ae_map_eq [MeasurableSpace.CountablyGenerated X] {t : X → X} (ht : MeasurePreserving t μ μ)
    (hpt : ∀ x, p (t x) = p x) : ∀ᵐ b ∂μ.map p, (κ b).map t = κ b := by
  have h1 : μ.map p ⊗ₘ κ.map t = μ.map p ⊗ₘ κ := by
    have e : (Prod.map id t ∘ fun x => (p x, x)) = (fun x => (p x, x)) ∘ t := by
      funext x
      exact Prod.ext (hpt x).symm rfl
    have hg : Measurable fun x : X => (p x, x) := hp.prodMk measurable_id
    rw [Measure.compProd_map ht.measurable, h.eq,
      Measure.map_map (measurable_id.prodMap ht.measurable) hg, e,
      ← Measure.map_map hg ht.measurable, ht.map_eq]
  filter_upwards [Kernel.ae_eq_of_compProd_eq h1] with b hb
  rwa [Kernel.map_apply _ ht.measurable] at hb

end IsDisintegration

end Disintegration

/-! ## The space of orbits -/

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- The space of orbits. A set of orbits is measurable if its union is measurable in `X`. -/
abbrev OrbitSpace (Γ X : Type*) [Group Γ] [MulAction Γ X] : Type _ :=
  Quotient (MulAction.orbitRel Γ X)

/-- The orbit of a point. -/
def orbitMap (Γ : Type*) {X : Type*} [Group Γ] [MulAction Γ X] (x : X) : OrbitSpace Γ X :=
  Quotient.mk (MulAction.orbitRel Γ X) x

theorem orbitMap_smul (γ : Γ) (x : X) : orbitMap Γ (γ • x) = orbitMap Γ x :=
  Quotient.sound (MulAction.mem_orbit x γ)

variable [MeasurableSpace X]

theorem measurable_orbitMap : Measurable (orbitMap Γ : X → OrbitSpace Γ X) :=
  measurable_quotient_mk''

/-- A map that is invariant almost everywhere is almost everywhere a function of the orbit. -/
theorem exists_factor [Countable Γ] {V : Type*} [MeasurableSpace V] [MeasurableEq V]
    {μ : Measure X} (hm : ∀ γ : Γ, Measurable fun x : X => γ • x) {w : X → V} (hw : Measurable w)
    (hinv : ∀ γ : Γ, ∀ᵐ x ∂μ, w (γ • x) = w x) (v₀ : V) :
    ∃ g : OrbitSpace Γ X → V, Measurable g ∧ ∀ᵐ x ∂μ, g (orbitMap Γ x) = w x := by
  classical
  let S : Set X := {x | ∀ γ : Γ, w (γ • x) = w x}
  have hS : MeasurableSet S := by
    have h1 : S = ⋂ γ : Γ, {x | w (γ • x) = w x} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_iInter]
    rw [h1]
    exact MeasurableSet.iInter fun γ => measurableSet_eq_fun (hw.comp (hm γ)) hw
  let w' : X → V := fun x => if x ∈ S then w x else v₀
  have hw' : Measurable w' := Measurable.ite hS hw measurable_const
  have hSγ : ∀ (γ : Γ) (y : X), γ • y ∈ S ↔ y ∈ S := by
    intro γ y
    constructor
    · intro h1 δ
      have h2 : w ((δ * γ⁻¹) • γ • y) = w (γ • y) := h1 _
      have h3 : w (γ⁻¹ • γ • y) = w (γ • y) := h1 _
      rw [smul_smul, inv_mul_cancel_right] at h2
      rw [inv_smul_smul] at h3
      rw [h2, h3]
    · intro h1 δ
      have h2 : w ((δ * γ) • y) = w y := h1 _
      have h3 : w (γ • y) = w y := h1 _
      rw [smul_smul, h2, h3]
  have hinv' : ∀ x y : X, (MulAction.orbitRel Γ X).r x y → w' x = w' y := by
    intro x y hxy
    obtain ⟨γ, rfl⟩ : ∃ γ : Γ, γ • y = x := hxy
    change (if γ • y ∈ S then w (γ • y) else v₀) = if y ∈ S then w y else v₀
    by_cases hy : y ∈ S
    · rw [ite_eq_left hy, ite_eq_left ((hSγ γ y).2 hy)]
      exact hy γ
    · rw [ite_eq_right hy, ite_eq_right fun h => hy ((hSγ γ y).1 h)]
  refine ⟨Quotient.lift w' hinv', measurable_from_quotient.2 hw', ?_⟩
  filter_upwards [ae_all_iff.2 hinv] with x hx
  have hxS : x ∈ S := hx
  change (if x ∈ S then w x else v₀) = w x
  rw [ite_eq_left hxS]

end Orbits

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
