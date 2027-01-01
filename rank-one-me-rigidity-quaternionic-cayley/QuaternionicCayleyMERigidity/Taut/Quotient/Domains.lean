/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Quotient.Unfold

/-!
# Fundamental domains for a coupling

A group `G` acts on `Ω`, and on `H` through a surjective homomorphism `φ : G →* Γ`. For a coupling of
two groups, `G = Γ₁ × Γ₂` and `φ` is one of the two projections, so that the kernel of `φ` is the other
factor.

* If `X` is a fundamental domain in `Ω` for the kernel of `φ`, and `Δ` one in `H` for `Γ`, then
  `X × Δ` is a fundamental domain for `G` in `Ω × H`.
* If `Γ` acts properly on `H`, then the hypothesis `BoundedMultiplicity` of the degree theorem holds.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Quotient

section Through

variable {G Γ : Type*} [Group G] [Group Γ] (φ : G →* Γ) (H : Type*)

instance through_mulAction [MulAction Γ H] : MulAction G (Through φ H) :=
  MulAction.compHom (α := H) φ

instance through_measurableSpace [h : MeasurableSpace H] : MeasurableSpace (Through φ H) := h

instance through_measurableConstSMul [MulAction Γ H] [MeasurableSpace H]
    [h : MeasurableConstSMul Γ H] : MeasurableConstSMul G (Through φ H) :=
  ⟨fun g => h.measurable_const_smul (φ g)⟩

variable {H}

/-- A measure on `H`, seen on `Through φ H`. -/
def throughMeasure [MeasurableSpace H] (μ : Measure H) : Measure (Through φ H) := μ

instance throughMeasure_sfinite [MeasurableSpace H] (μ : Measure H) [h : SFinite μ] :
    SFinite (throughMeasure φ μ) := h

instance throughMeasure_smulInvariant [MulAction Γ H] [MeasurableSpace H] (μ : Measure H)
    [h : SMulInvariantMeasure Γ H μ] :
    SMulInvariantMeasure G (Through φ H) (throughMeasure φ μ) :=
  ⟨fun g _ hs => h.measure_preimage_smul (φ g) hs⟩

theorem through_smul [MulAction Γ H] (g : G) (y : H) :
    (g • (show Through φ H from y) : Through φ H) = (φ g • y : H) := rfl

end Through

section Domains

variable {G Γ Ω H : Type*} [Group G] [Countable G] [Group Γ]
  [MeasurableSpace Ω] [MeasurableSpace H] [MulAction G Ω] [MulAction G H] [MulAction Γ H]
  [MeasurableConstSMul G Ω] {m : Measure Ω} [SMulInvariantMeasure G Ω m]

/-- The product of a fundamental domain in `Ω` for the kernel of `φ` and one in `H` for the image. -/
theorem isFundamentalDomain_prod [MeasurableConstSMul G H] {μ : Measure H} [SFinite m] [SFinite μ]
    [SMulInvariantMeasure G H μ] {φ : G →* Γ} (hφ : Surjective φ)
    (hs : ∀ (g : G) (y : H), g • y = φ g • y) {X : Set Ω} (hX : IsFundamentalDomain φ.ker X m)
    {Δ : Set H} (hΔ : IsFundamentalDomain Γ Δ μ) :
    IsFundamentalDomain G (X ×ˢ Δ) (m.prod μ) := by
  have h1 : ∀ᵐ x ∂m.prod μ, ∀ g : G, ∃ n : φ.ker, n • (g • x.1) ∈ X :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun ω => ∀ g : G, ∃ n : φ.ker, n • (g • ω) ∈ X)
      (ae_all_iff.2 fun g => (measurePreserving_smul g m).quasiMeasurePreserving.ae hX.ae_covers)
  have h2 : ∀ᵐ x ∂m.prod μ, ∃ γ : Γ, γ • x.2 ∈ Δ :=
    Measure.quasiMeasurePreserving_snd.ae hΔ.ae_covers
  refine IsFundamentalDomain.mk'' (hX.nullMeasurableSet.prod hΔ.nullMeasurableSet) ?_
    (fun g hg => ?_) fun g => (measurePreserving_smul g _).quasiMeasurePreserving
  · filter_upwards [h1, h2] with x a ⟨γ, hγ⟩
    obtain ⟨g, rfl⟩ := hφ γ
    obtain ⟨n, hn⟩ := a g
    refine ⟨n * g, ?_, ?_⟩
    · change ((n : G) * g) • x.1 ∈ X
      rw [mul_smul]
      exact hn
    · change ((n : G) * g) • x.2 ∈ Δ
      rw [hs, map_mul, MonoidHom.mem_ker.1 n.2, one_mul]
      exact hγ
  · by_cases h : φ g = 1
    · have h3 : m (g • X ∩ X) = 0 := by
        have h4 : (⟨g, MonoidHom.mem_ker.2 h⟩ : φ.ker) ≠ 1 := fun e => hg (congrArg Subtype.val e)
        have h5 : AEDisjoint m ((⟨g, MonoidHom.mem_ker.2 h⟩ : φ.ker) • X) ((1 : φ.ker) • X) :=
          hX.aedisjoint h4
        rw [one_smul] at h5
        exact h5
      refine measure_mono_null (t := (g • X ∩ X) ×ˢ (univ : Set H)) ?_ ?_
      · rintro x ⟨a, b⟩
        rw [mem_smul_set_iff_inv_smul_mem] at a
        exact ⟨⟨mem_smul_set_iff_inv_smul_mem.2 a.1, b.1⟩, mem_univ _⟩
      · rw [Measure.prod_prod, h3, zero_mul]
    · have h3 : μ (φ g • Δ ∩ Δ) = 0 := by
        have h5 : AEDisjoint μ (φ g • Δ) ((1 : Γ) • Δ) := hΔ.aedisjoint h
        rw [one_smul] at h5
        exact h5
      refine measure_mono_null (t := (univ : Set Ω) ×ˢ (φ g • Δ ∩ Δ)) ?_ ?_
      · rintro x ⟨a, b⟩
        rw [mem_smul_set_iff_inv_smul_mem] at a
        have a2 : g⁻¹ • x.2 ∈ Δ := a.2
        rw [hs, map_inv] at a2
        exact ⟨mem_univ _, mem_smul_set_iff_inv_smul_mem.2 a2, b.2⟩
      · rw [Measure.prod_prod, h3, mul_zero]

omit [MeasurableSpace H] in
/-- The number of elements that move a point into `K` is bounded, if only finitely many elements
move `K` to a set that meets `K`. -/
theorem encard_le_of_finite {K : Set H} (h : {γ : Γ | ∃ y ∈ K, γ • y ∈ K}.Finite) (z : H) :
    {γ : Γ | γ • z ∈ K}.encard ≤ ({γ : Γ | ∃ y ∈ K, γ • y ∈ K}.ncard : ℕ∞) := by
  rcases {γ : Γ | γ • z ∈ K}.eq_empty_or_nonempty with h0 | ⟨γ₀, h0⟩
  · rw [h0, encard_empty]
    exact zero_le
  · rw [h.cast_ncard_eq]
    refine encard_le_encard_of_injOn (f := fun γ => γ * γ₀⁻¹) ?_
      fun a _ b _ hab => mul_right_cancel hab
    intro γ hγ
    refine ⟨γ₀ • z, h0, ?_⟩
    rw [smul_smul, inv_mul_cancel_right]
    exact hγ

omit [MeasurableSpace H] in
/-- `BoundedMultiplicity` for an action through `φ` on the target, from a fundamental domain in `Ω`
for the kernel of `φ` and a bound for the number of elements of `Γ` that move a point into `K j`. -/
theorem boundedMultiplicity {φ : G →* Γ} (hs : ∀ (g : G) (y : H), g • y = φ g • y) {X : Set Ω}
    (hX : IsFundamentalDomain φ.ker X m) {K : ℕ → Set H}
    (hK : ∀ j, ∃ C : ℕ, ∀ z : H, {γ : Γ | γ • z ∈ K j}.encard ≤ C) :
    BoundedMultiplicity G m K := by
  obtain ⟨Y, hYm, -, hY⟩ := exists_measurable_fundamentalDomain hX
  obtain ⟨e, he⟩ := exists_surjective_nat φ.ker
  refine ⟨fun i => (fun ω => e i • ω) ⁻¹' Y, fun i => measurable_const_smul (e i) hYm, ?_,
    fun i j => ?_⟩
  · filter_upwards [hY.ae_covers] with ω ⟨n, hn⟩
    obtain ⟨i, rfl⟩ := he n
    exact ⟨i, hn⟩
  · obtain ⟨C, hC⟩ := hK j
    refine ⟨C, ?_⟩
    have h1 : ∀ᵐ ω ∂m, ∀ n : φ.ker, n ≠ 1 → ¬(ω ∈ Y ∧ n • ω ∈ Y) := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hn : n = 1
      · exact ae_of_all _ fun ω h => absurd hn h
      have h2 : AEDisjoint m ((1 : φ.ker) • Y) (n⁻¹ • Y) :=
        hY.aedisjoint fun h => hn (inv_eq_one.1 h.symm)
      rw [one_smul] at h2
      have h3 : ∀ᵐ ω ∂m, ω ∉ Y ∩ n⁻¹ • Y := measure_eq_zero_iff_ae_notMem.1 h2
      filter_upwards [h3] with ω h4 _ h5
      exact h4 ⟨h5.1, mem_smul_set_iff_inv_smul_mem.2 (by rw [inv_inv]; exact h5.2)⟩
    have h6 : ∀ᵐ ω ∂m, ∀ (g : G) (n : φ.ker), n ≠ 1 → ¬(g • ω ∈ Y ∧ n • (g • ω) ∈ Y) :=
      ae_all_iff.2 fun g => (measurePreserving_smul g m).quasiMeasurePreserving.ae h1
    filter_upwards [h6] with ω h7 z
    refine (encard_le_encard_of_injOn (f := φ) (t := {γ : Γ | γ • z ∈ K j}) ?_ ?_).trans (hC z)
    · rintro g ⟨_, hg⟩
      change φ g • z ∈ K j
      rw [← hs]
      exact hg
    · rintro g ⟨hg, _⟩ g' ⟨hg', _⟩ hgg
      by_contra hne
      have hn : φ ((e i : G) * g' * g⁻¹ * (e i : G)⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hgg, mul_inv_cancel_right,
          mul_inv_cancel]
      refine h7 ((e i : G) * g) ⟨_, MonoidHom.mem_ker.2 hn⟩ (fun h => ?_) ⟨?_, ?_⟩
      · have h8 : (e i : G) * g' * g⁻¹ * (e i : G)⁻¹ = 1 := congrArg Subtype.val h
        have h9 : (e i : G) * g' = (e i : G) * g := mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h8)
        exact hne (mul_left_cancel h9).symm
      · rw [mul_smul]
        exact hg
      · change ((e i : G) * g' * g⁻¹ * (e i : G)⁻¹) • (((e i : G) * g) • ω) ∈ Y
        rw [smul_smul, show (e i : G) * g' * g⁻¹ * (e i : G)⁻¹ * ((e i : G) * g) = (e i : G) * g' by
          group, mul_smul]
        exact hg'

end Domains

end QuaternionicCayleyMERigidity.Lib.Taut.Quotient
