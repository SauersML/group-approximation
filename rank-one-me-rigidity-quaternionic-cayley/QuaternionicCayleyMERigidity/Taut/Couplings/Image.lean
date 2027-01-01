/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Strict
public import QuaternionicCayleyMERigidity.Taut.Couplings.Discrete

/-!
# The image of the homomorphism is a lattice

`Ω` is a coupling of `Γ` and `Λ`, `ι` embeds `Γ` as a lattice in the unimodular group `G`, and
`Ψ : Ω → G` satisfies `Ψ ((a, l) ω) = ι a * Ψ ω * (ρ l)⁻¹`. Then `ρ` has finite kernel, and its image
is a lattice in `G` (`isLattice_range`). This is the second half of Theorem 2.5 of U. Bader,
A. Furman and R. Sauer, arXiv:1006.5193, for countable groups.

All steps are counts. The preimage of a compact set under `Ψ` has finite measure, since an orbit of
`Γ` meets a compact set in a bounded number of points. The translates of a small piece of `Ω` by the
elements `l` with `ρ l` in a compact set are disjoint and lie in such a preimage, so there are
finitely many. For the covolume, the action of `Γ × Λ` on `G × Ω` is counted on two sets: on
`{(g, ω) | ω ∈ Y, g Ψ ω ∈ D}`, where `D` is a fundamental domain of the image, and on `F × X`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

variable {Γ Λ G Ω : Type*} [Group Γ] [Countable Γ] [Group Λ] [Countable Λ] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ι : Γ →* G} {ρ : Λ →* G}
  [MeasurableSpace Ω] [MulAction (Γ × Λ) Ω] {m : Measure Ω} {Y X : Set Ω} {Ψ : Ω → G}

omit [Countable Λ] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- The preimage of a compact set has finite measure. -/
theorem measure_preimage_ne_top (hι : Function.Injective ι) (hd : DiscreteTopology ι.range)
    (h : StrictCoupling Γ Λ m Y X) (hΨ : Measurable Ψ)
    (he : ∀ (a : Γ) (l : Λ), ∀ᵐ ω ∂m, Ψ ((a, l) • ω) = ι a * Ψ ω * (ρ l)⁻¹) {C : Set G}
    (hC : IsCompact C) : m (Ψ ⁻¹' C) ≠ ∞ := by
  classical
  have hfin : {a : Γ | ι a ∈ C * C⁻¹}.Finite := finite_of_isCompact hι hd (hC.mul hC.inv)
  letI : MulAction Γ Ω := MulAction.compHom Ω (MonoidHom.inl Γ Λ)
  have hle := measure_le_of_count (K := Γ) (M := m) (W₁ := Ψ ⁻¹' C) (W₂ := Y)
    (fun a => h.mp (a, 1)) (hΨ hC.measurableSet) h.measY (Filter.Eventually.of_forall h.domY)
    hfin.toFinset.card (by
      filter_upwards [ae_all_iff.2 fun a => he a 1] with ω hω
      have hω' : ∀ a : Γ, Ψ ((a, (1 : Λ)) • ω) = ι a * Ψ ω := fun a => by
        rw [hω a, map_one, inv_one, mul_one]
      by_cases hex : ∃ a₀ : Γ, (a₀, (1 : Λ)) • ω ∈ Ψ ⁻¹' C
      · obtain ⟨a₀, h₀⟩ := hex
        rw [mem_preimage, hω'] at h₀
        refine ⟨hfin.toFinset.image (· * a₀), Finset.card_image_le, fun a ha => ?_⟩
        have ha' : ι a * Ψ ω ∈ C := by
          rw [← hω' a]
          exact ha
        refine Finset.mem_image.2 ⟨a * a₀⁻¹, hfin.mem_toFinset.2 ?_, inv_mul_cancel_right a a₀⟩
        change ι (a * a₀⁻¹) ∈ C * C⁻¹
        have e : ι (a * a₀⁻¹) = ι a * Ψ ω * (ι a₀ * Ψ ω)⁻¹ := by
          rw [map_mul, map_inv]
          group
        rw [e]
        exact mul_mem_mul ha' (inv_mem_inv.2 h₀)
      · exact ⟨∅, by simp, fun a ha => (hex ⟨a, ha⟩).elim⟩)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h.finY) hle

/-- Only finitely many elements of `Λ` are mapped into a compact set. -/
theorem finite_preimage_of_isCompact (hι : Function.Injective ι) (hd : DiscreteTopology ι.range)
    (h : StrictCoupling Γ Λ m Y X) (hΨ : Measurable Ψ)
    (he : ∀ (a : Γ) (l : Λ), ∀ᵐ ω ∂m, Ψ ((a, l) • ω) = ι a * Ψ ω * (ρ l)⁻¹) {C : Set G}
    (hC : IsCompact C) : {l : Λ | ρ l ∈ C}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m (X ∩ Ψ ⁻¹' compactCovering G n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h.measX_ne_zero (measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hcon))
    have h1 : Ψ ω ∈ ⋃ n, compactCovering G n := by
      rw [iUnion_compactCovering]
      exact mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨n, hω, hn⟩
  let C₀ : Set G := compactCovering G n
  have hC₀ : IsCompact C₀ := isCompact_compactCovering G n
  let A : Set Ω := X ∩ Ψ ⁻¹' C₀
  have hA : MeasurableSet A := h.measX.inter (hΨ hC₀.measurableSet)
  let As : {l : Λ | ρ l ∈ C} → Set Ω := fun l => (fun ω => ((1 : Γ), (l : Λ)) • ω) ⁻¹' A
  have hAs : ∀ l, MeasurableSet (As l) := fun l => h.measurable_smul _ hA
  have hdis : Pairwise (Function.onFun Disjoint As) := by
    intro l l' hne
    refine disjoint_left.2 fun ω h1 h2 => hne (Subtype.ext ?_)
    exact (h.domX ω).unique h1.1 h2.1
  have hsub : (⋃ l, As l : Set Ω) ≤ᵐ[m] Ψ ⁻¹' (C₀ * C) := by
    filter_upwards [ae_all_iff.2 fun l => he 1 l] with ω hω hmem
    obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
    have h1 : Ψ (((1 : Γ), (l : Λ)) • ω) ∈ C₀ := hl.2
    have h2 : Ψ (((1 : Γ), (l : Λ)) • ω) = ι 1 * Ψ ω * (ρ l)⁻¹ := hω l
    rw [h2, map_one, one_mul] at h1
    change Ψ ω ∈ C₀ * C
    have e : Ψ ω = Ψ ω * (ρ l)⁻¹ * ρ l := (inv_mul_cancel_right _ _).symm
    rw [e]
    exact mul_mem_mul h1 l.2
  have hfin : m (⋃ l, As l) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_preimage_ne_top hι hd h hΨ he (hC₀.mul hC))
      (measure_mono_ae hsub)
  have h3 := Measure.finite_const_le_meas_of_disjoint_iUnion m (pos_iff_ne_zero.2 hn) hAs hdis hfin
  have h4 : {l | m A ≤ m (As l)} = univ := eq_univ_of_forall fun l =>
    ((h.mp (1, (l : Λ))).measure_preimage hA.nullMeasurableSet).ge
  have h5 : (univ : Set {l : Λ | ρ l ∈ C}).Finite := by
    rw [← h4]
    exact h3
  haveI : Finite {l : Λ | ρ l ∈ C} := Set.finite_univ_iff.1 h5
  exact Set.toFinite _

omit [Countable Λ] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A homomorphism that maps only finitely many elements into each compact set has a discrete
image. -/
theorem discrete_range (hfin : ∀ C : Set G, IsCompact C → {l : Λ | ρ l ∈ C}.Finite) :
    DiscreteTopology ρ.range := by
  obtain ⟨C, hC, hC1⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  have h1 : {x : ρ.range | (x : G) ∈ C}.Finite := by
    refine ((hfin C hC).image ρ.rangeRestrict).subset ?_
    rintro ⟨_, l, rfl⟩ hl
    exact ⟨l, hl, rfl⟩
  have h2 : {x : ρ.range | (x : G) ∈ C} ∈ 𝓝 (1 : ρ.range) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hC1
  have h3 : ({x : ρ.range | (x : G) ∈ C} \ {1})ᶜ ∈ 𝓝 (1 : ρ.range) :=
    (h1.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have h4 : ({1} : Set ρ.range) ∈ 𝓝 (1 : ρ.range) := by
    refine Filter.mem_of_superset (Filter.inter_mem h2 h3) ?_
    rintro x ⟨hx, hx'⟩
    by_contra hne
    exact hx' ⟨hx, hne⟩
  refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  exact h4

/-- **The image is a lattice.** -/
theorem isLattice_range {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hι : Function.Injective ι) (hΓ : IsLattice μ ι.range) (h : StrictCoupling Γ Λ m Y X)
    (hΨ : Measurable Ψ)
    (he : ∀ (a : Γ) (l : Λ), ∀ᵐ ω ∂m, Ψ ((a, l) • ω) = ι a * Ψ ω * (ρ l)⁻¹) :
    Finite ρ.ker ∧ IsLattice μ ρ.range := by
  classical
  have hfin : ∀ C : Set G, IsCompact C → {l : Λ | ρ l ∈ C}.Finite := fun C hC =>
    finite_preimage_of_isCompact hι hΓ.discrete h hΨ he hC
  have hker : {l : Λ | ρ l = 1}.Finite := (hfin {1} isCompact_singleton).subset fun l hl => hl
  have hdisc : DiscreteTopology ρ.range := discrete_range hfin
  refine ⟨(hker.subset fun l hl => MonoidHom.mem_ker.1 hl : (ρ.ker : Set Λ).Finite).to_subtype, hdisc, ?_⟩
  haveI : Countable ρ.range := ρ.rangeRestrict_surjective.countable
  haveI := h.sigmaFinite
  obtain ⟨D, hDm, hD⟩ := exists_domain_of_discrete (j := ρ.range.subtype)
    ρ.range.subtype_injective (by rwa [Subgroup.range_subtype])
  obtain ⟨F, hF, hFfin, hFd⟩ := exists_domain_of_isLattice hι hΓ
  letI act : MulAction (Γ × Λ) (G × Ω) :=
    { smul := fun k z => (z.1 * (ι k.1)⁻¹, k • z.2)
      one_smul := fun z => Prod.ext (by
        change z.1 * (ι 1)⁻¹ = z.1
        rw [map_one, inv_one, mul_one]) (one_smul (Γ × Λ) z.2)
      mul_smul := fun k k' z => Prod.ext (by
        change z.1 * (ι (k.1 * k'.1))⁻¹ = z.1 * (ι k'.1)⁻¹ * (ι k.1)⁻¹
        rw [map_mul, mul_inv_rev, mul_assoc]) (mul_smul k k' z.2) }
  let W : Set (G × Ω) := {z | z.2 ∈ Y ∧ z.1 * Ψ z.2 ∈ D}
  have hW : MeasurableSet W := (measurable_snd h.measY).inter
    ((measurable_fst.mul (hΨ.comp measurable_snd)) hDm)
  have hsplit : ∀ (a : Γ) (l : Λ) (ω : Ω), (a, l) • ω = (a, (1 : Λ)) • ((1 : Γ), l) • ω :=
    fun a l ω => by rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
  have hsplit' : ∀ (a : Γ) (l : Λ) (ω : Ω), (a, l) • ω = ((1 : Γ), l) • (a, (1 : Λ)) • ω :=
    fun a l ω => by rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
  -- the two counts
  have hle := measure_le_of_count (K := Γ × Λ) (M := μ.prod m) (W₁ := W) (W₂ := F ×ˢ X)
    (fun k => (measurePreserving_mul_right μ (ι k.1)⁻¹).prod (h.mp k)) hW (hF.prod h.measX)
    (Filter.Eventually.of_forall fun z => by
      obtain ⟨a, ha, hau⟩ := hFd z.1
      obtain ⟨l, hl, hlu⟩ := h.domX ((a, (1 : Λ)) • z.2)
      refine ⟨(a, l), ⟨ha, ?_⟩, ?_⟩
      · change (a, l) • z.2 ∈ X
        rw [hsplit']
        exact hl
      · rintro ⟨a', l'⟩ ⟨h1, h2⟩
        have ha' : a' = a := hau a' h1
        have h2' : (a', l') • z.2 ∈ X := h2
        rw [ha', hsplit'] at h2'
        rw [ha', hlu l' h2'])
    hker.toFinset.card (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_all_iff.2 fun k : Γ × Λ => he k.1 k.2)] with z hz
      have key : ∀ (a : Γ) (l : Λ), (a, l) • z ∈ W →
          (a, l) • z.2 ∈ Y ∧ z.1 * Ψ z.2 * (ρ l)⁻¹ ∈ D := by
        intro a l hk
        refine ⟨hk.1, ?_⟩
        have h1 : z.1 * (ι a)⁻¹ * Ψ ((a, l) • z.2) ∈ D := hk.2
        have h2 : Ψ ((a, l) • z.2) = ι a * Ψ z.2 * (ρ l)⁻¹ := hz (a, l)
        have e : z.1 * (ι a)⁻¹ * (ι a * Ψ z.2 * (ρ l)⁻¹) = z.1 * Ψ z.2 * (ρ l)⁻¹ := by group
        rwa [h2, e] at h1
      by_cases hex : ∃ k₀ : Γ × Λ, k₀ • z ∈ W
      · obtain ⟨⟨a₀, l₀⟩, h₀⟩ := hex
        have h₀' := key a₀ l₀ h₀
        let aOf : Λ → Γ := fun l => (h.domY (((1 : Γ), l) • z.2)).choose
        refine ⟨hker.toFinset.image fun t => (aOf (t * l₀), t * l₀), Finset.card_image_le,
          fun k hk => ?_⟩
        obtain ⟨a, l⟩ := k
        have hk' := key a l hk
        have hρ : ρ l = ρ l₀ := by
          have h1 := (hD (z.1 * Ψ z.2)).unique (y₁ := (⟨ρ l, l, rfl⟩ : ρ.range))
            (y₂ := (⟨ρ l₀, l₀, rfl⟩ : ρ.range)) hk'.2 h₀'.2
          exact congrArg Subtype.val h1
        refine Finset.mem_image.2 ⟨l * l₀⁻¹, hker.mem_toFinset.2 ?_, ?_⟩
        · change ρ (l * l₀⁻¹) = 1
          rw [map_mul, map_inv, hρ, mul_inv_cancel]
        · have h1 : aOf l = a := by
            refine ((h.domY (((1 : Γ), l) • z.2)).choose_spec.2 a ?_).symm
            change (a, (1 : Λ)) • ((1 : Γ), l) • z.2 ∈ Y
            rw [← hsplit]
            exact hk'.1
          change (aOf (l * l₀⁻¹ * l₀), l * l₀⁻¹ * l₀) = (a, l)
          rw [inv_mul_cancel_right, h1]
      · exact ⟨∅, by simp, fun k hk => (hex ⟨k, hk⟩).elim⟩)
  have hWfin : μ.prod m W ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_) hle
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hFfin h.finX
  have hWeq : μ.prod m W = μ D * m Y := by
    rw [Measure.prod_apply_symm hW, ← setLIntegral_const, ← lintegral_indicator h.measY]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ Y
    · rw [indicator_of_mem hω, ← measure_preimage_mul_right μ (Ψ ω) D]
      congr 1
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨hω, hx⟩⟩
    · rw [indicator_of_notMem hω]
      refine measure_mono_null (fun x hx => ?_) measure_empty
      exact (hω hx.1).elim
  refine ⟨D, hDm, fun hinf => hWfin ?_, fun g => ?_⟩
  · rw [hWeq, hinf, ENNReal.top_mul h.measY_ne_zero]
  · obtain ⟨k, hk, -⟩ := hD g
    exact ⟨(k : G)⁻¹, inv_mem k.2, hk⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
