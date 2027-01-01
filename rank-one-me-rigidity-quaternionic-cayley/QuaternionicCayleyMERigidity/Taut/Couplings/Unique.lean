/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Statement
public import QuaternionicCayleyMERigidity.Taut.Couplings.Domain

/-!
# Uniqueness of equivariant maps

Let `E` be a map from a measure space to `G` that is invariant under a group `K` with a fundamental
domain of finite measure, and that a second group `Γ`, commuting with `K`, transforms by
conjugation. The distribution of `E` on the fundamental domain is then a finite measure on `G` that
is invariant under conjugation. If `G` is strongly ICC relative to `Γ`, it is a point mass at `1`,
so `E = 1` almost everywhere (`ae_eq_one_of_conj`). For `E = Φ⁻¹ Ψ` this says that an equivariant
map is unique (U. Bader, A. Furman and R. Sauer, arXiv:1006.5193, Lemma A.8).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

theorem ae_eq_one_of_conj {Γ G K Z : Type*} [Group Γ] [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {ι : Γ →* G} (hICC : StronglyICC ι) [Group K] [Countable K] [MulAction K Z]
    [MeasurableSpace Z] {M : Measure Z} (hK : ∀ k : K, MeasurePreserving (fun z : Z => k • z) M M)
    {W : Set Z} (hW : MeasurableSet W) (hWfin : M W ≠ ∞) (hWd : ∀ᵐ z ∂M, ∃! k : K, k • z ∈ W)
    {t : Γ → Z → Z} (ht : ∀ γ, MeasurePreserving (t γ) M M)
    (hcomm : ∀ (γ : Γ) (k : K) (z : Z), t γ (k • z) = k • t γ z) {E : Z → G} (hE : Measurable E)
    (hEK : ∀ k : K, ∀ᵐ z ∂M, E (k • z) = E z)
    (hEt : ∀ γ, ∀ᵐ z ∂M, E (t γ z) = ι γ * E z * (ι γ)⁻¹) : ∀ᵐ z ∂M, E z = 1 := by
  have hred : (∀ᵐ z ∂M.restrict W, E z = 1) → ∀ᵐ z ∂M, E z = 1 := by
    intro h
    have h1 : ∀ᵐ z ∂M, z ∈ W → E z = 1 := (ae_restrict_iff' hW).1 h
    have h2 : ∀ᵐ z ∂M, ∀ k : K, k • z ∈ W → E (k • z) = 1 :=
      ae_all_iff.2 fun k => (hK k).quasiMeasurePreserving.ae h1
    filter_upwards [h2, ae_all_iff.2 hEK, hWd] with z a b c
    obtain ⟨k, hk, -⟩ := c
    rw [← b k]
    exact a k hk
  apply hred
  by_cases h0 : M W = 0
  · rw [Measure.restrict_eq_zero.2 h0]
    simp
  let ν : Measure G := (M W)⁻¹ • (M.restrict W).map E
  have hνdef : ν = (M W)⁻¹ • (M.restrict W).map E := rfl
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [hνdef, Measure.smul_apply, Measure.map_apply hE MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hWfin]⟩
  have hinv : ∀ γ : Γ, ν.map (fun x => ι γ * x * (ι γ)⁻¹) = ν := by
    intro γ
    have hc : Measurable fun x : G => ι γ * x * (ι γ)⁻¹ :=
      (measurable_const.mul measurable_id).mul measurable_const
    rw [hνdef, Measure.map_smul _ hc.aemeasurable, Measure.map_map hc hE]
    congr 1
    refine Measure.ext fun S hS => ?_
    have hA : MeasurableSet (E ⁻¹' S) := hE hS
    rw [Measure.map_apply (hc.comp hE) hS, Measure.map_apply hE hS,
      Measure.restrict_apply (hc.comp hE hS), Measure.restrict_apply hA]
    have e : ((fun x => ι γ * x * (ι γ)⁻¹) ∘ E) ⁻¹' S =ᵐ[M] t γ ⁻¹' (E ⁻¹' S) := by
      filter_upwards [hEt γ] with z hz
      change (ι γ * E z * (ι γ)⁻¹ ∈ S) ↔ (E (t γ z) ∈ S)
      rw [hz]
    calc M (((fun x => ι γ * x * (ι γ)⁻¹) ∘ E) ⁻¹' S ∩ W) = M (t γ ⁻¹' (E ⁻¹' S) ∩ W) :=
          measure_congr (e.inter Filter.EventuallyEqSet.rfl)
      _ = M (t γ ⁻¹' (E ⁻¹' S) ∩ t γ ⁻¹' W) := by
          refine measure_inter_domain_eq hK hW ((ht γ).measurable hW) hWd ?_
            ((ht γ).measurable hA) fun k => ?_
          · refine ((ht γ).quasiMeasurePreserving.ae hWd).mono fun z hz => ?_
            simpa only [mem_preimage, hcomm] using hz
          · refine ((ht γ).quasiMeasurePreserving.ae (hEK k)).mono fun z hz => ?_
            have hz' : E (k • t γ z) = E (t γ z) := hz
            change E (t γ (k • z)) ∈ S ↔ E (t γ z) ∈ S
            rw [hcomm, hz']
      _ = M (E ⁻¹' S ∩ W) := (ht γ).measure_preimage (hA.inter hW).nullMeasurableSet
  have h1 : ν {x | ¬ x = 1} = 0 := ae_iff.1 (hICC ν hprob hinv)
  have h2 : (M.restrict W).map E {x | ¬ x = 1} = 0 := by
    rw [hνdef, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left (ENNReal.inv_ne_zero.2 hWfin)
  exact ae_of_ae_map hE.aemeasurable (ae_iff.2 h2)

/-- **Uniqueness.** If `G` is strongly ICC relative to `ι`, two equivariant maps from the same
self-coupling of `Γ` to `G` are equal almost everywhere. -/
theorem IsTautening.ae_eq {Γ G Ω : Type*} [Group Γ] [Countable Γ] [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ι : Γ →* G} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    {m : Measure Ω} {Φ Ψ : Ω → G} (hICC : StronglyICC ι) (hm : IsCoupling Γ Γ m)
    (hΦ : IsTautening ι m Φ) (hΨ : IsTautening ι m Ψ) : Φ =ᵐ[m] Ψ := by
  obtain ⟨Y, ⟨hY, hYfin, hYd⟩⟩ := hm.left
  letI : MulAction Γ Ω := MulAction.compHom Ω (MonoidHom.inl Γ Γ)
  have hmp : ∀ g : Γ × Γ, MeasurePreserving (fun ω : Ω => g • ω) m m := fun g =>
    ⟨hm.measurable_smul g, hm.invariant g⟩
  have h : ∀ᵐ ω ∂m, (Φ ω)⁻¹ * Ψ ω = 1 := by
    refine ae_eq_one_of_conj hICC (K := Γ) (fun g => hmp (g, 1)) hY hYfin hYd
      (t := fun h ω => ((1 : Γ), h) • ω) (fun h => hmp (1, h)) (fun h g ω => ?_)
      (hΦ.measurable.inv.mul hΨ.measurable) (fun g => ?_) fun h => ?_
    · change ((1 : Γ), h) • (g, (1 : Γ)) • ω = (g, (1 : Γ)) • ((1 : Γ), h) • ω
      rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]
    · filter_upwards [hΦ.equivariant g 1, hΨ.equivariant g 1] with ω a b
      change (Φ ((g, (1 : Γ)) • ω))⁻¹ * Ψ ((g, (1 : Γ)) • ω) = (Φ ω)⁻¹ * Ψ ω
      rw [a, b, map_one]
      group
    · filter_upwards [hΦ.equivariant 1 h, hΨ.equivariant 1 h] with ω a b
      rw [a, b, map_one]
      group
  filter_upwards [h] with ω hω
  exact inv_mul_eq_one.1 hω

theorem uniquenessStatement : UniquenessStatement := by
  intro Γ G Ω _ _ _ _ _ _ ι _ _ m Φ Ψ hICC hm hΦ hΨ
  exact hΦ.ae_eq hICC hm hΨ

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
