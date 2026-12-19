import GroupApproximation.Taut.Cusp.Decay
import GroupApproximation.Taut.Cusp.Layers
import GroupApproximation.Taut.Lr.DomainAction
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Lattices in groups of rank one are integrable

Let `Γ` be a discrete subgroup without torsion and of finite covolume in a group of rank one with a
`CuspFrame`, and let the volume of the cusps decrease like `exp (-Q t)`. Let `a` be a cocycle of an
isometric representation `π` of `Γ`. Then there is a measurable function `F₀` on the group with
`F₀ (γ g) = π γ (F₀ g) + a γ`, such that `F₀ (g k) - F₀ g`, for each `k`, is in `L ^ r` of a
fundamental domain of `Γ`, for all `r < Q` (`IsTight.exists_map`).

The function is `F₀ g = a (τ g)`, where `τ g` in `Γ` moves a point of the compact set and the cusps
to `g`. This is the integrability of the lattice of order `r`. For the lattices in the isometry
groups of the hyperbolic spaces it is due to R. Schwartz, in the appendix of Y. Shalom, Ann. of
Math. 152 (2000).
-/

open MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace GroupApproximation.Taut.Cusp.CuspFrame

open Kazhdan (Domain)
open Lr (ret ret_smul measurable_ret)

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {Γ : Subgroup G} [Countable Γ]

/-- An equivariant measurable map to `Γ` that brings each point back to a given measurable set. -/
theorem exists_return (D : Domain μ Γ) {S : Set G} (hS : MeasurableSet S)
    (hcov : ∀ g : G, ∃ γ : Γ, γ • g ∈ S) :
    ∃ τ : G → Γ, Measurable τ ∧ (∀ (γ : Γ) g, τ (γ • g) = γ * τ g) ∧ ∀ g, (τ g)⁻¹ • g ∈ S := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  have hex : ∀ g : G, ∃ n, e n • g ∈ S := fun g => by
    obtain ⟨γ, hγ⟩ := hcov g
    obtain ⟨n, rfl⟩ := he γ
    exact ⟨n, hγ⟩
  have hσ : Measurable fun g : G => e (Nat.find (hex g)) :=
    (measurable_from_nat (f := e)).comp (measurable_find hex fun n =>
      (continuous_const_mul (e n : G)).measurable hS)
  have hred : Measurable fun g : G => ret D g • g :=
    (measurable_subtype_coe.comp (measurable_ret D)).mul measurable_id
  have hred' : ∀ (γ : Γ) (g : G), ret D (γ • g) • γ • g = ret D g • g := fun γ g => by
    rw [ret_smul, mul_smul, inv_smul_smul]
  refine ⟨fun g => (e (Nat.find (hex (ret D g • g))) * ret D g)⁻¹,
    ((hσ.comp hred).mul (measurable_ret D)).inv, fun γ g => ?_, fun g => ?_⟩
  · have h1 : ∀ x y : G, x = y → e (Nat.find (hex x)) = e (Nat.find (hex y)) := fun x y h => by
      rw [h]
    change (e (Nat.find (hex (ret D (γ • g) • γ • g))) * ret D (γ • g))⁻¹ =
      γ * (e (Nat.find (hex (ret D g • g))) * ret D g)⁻¹
    rw [h1 _ _ (hred' γ g), ret_smul]
    group
  · change ((e (Nat.find (hex (ret D g • g))) * ret D g)⁻¹)⁻¹ • g ∈ S
    rw [inv_inv, mul_smul]
    exact Nat.find_spec (hex (ret D g • g))

/-- The points of a fundamental domain that are brought back to `B` have measure at most `μ B`. -/
theorem measure_return_le (D : Domain μ Γ) {τ : G → Γ} (hτ : Measurable τ)
    (hτe : ∀ (γ : Γ) g, τ (γ • g) = γ * τ g) {B : Set G} (hB : MeasurableSet B) :
    μ ({g | (τ g)⁻¹ • g ∈ B} ∩ D.carrier) ≤ μ B := by
  haveI : MeasurableConstSMul Γ G := ⟨fun γ => (continuous_const_mul (γ : G)).measurable⟩
  haveI : SMulInvariantMeasure Γ G μ := ⟨fun γ s hs => measure_preimage_mul μ (γ : G) s⟩
  have hD' : IsFundamentalDomain Γ {g | τ g = 1} μ := by
    refine IsFundamentalDomain.mk' (hτ (measurableSet_singleton 1)).nullMeasurableSet fun g =>
      ⟨(τ g)⁻¹, ?_, fun γ hγ => ?_⟩
    · change τ ((τ g)⁻¹ • g) = 1
      rw [hτe, inv_mul_cancel]
    · have h1 : τ (γ • g) = 1 := hγ
      rw [hτe] at h1
      exact eq_inv_of_mul_eq_one_left h1
  have hm : MeasurableSet {g | (τ g)⁻¹ • g ∈ B} :=
    ((measurable_subtype_coe.comp hτ.inv).mul measurable_id) hB
  rw [D.isFundamentalDomain.measure_set_eq hD' hm fun γ => Set.ext fun g => by
    change (τ (γ • g))⁻¹ • γ • g ∈ B ↔ (τ g)⁻¹ • g ∈ B
    rw [hτe, mul_inv_rev, mul_smul, inv_smul_smul]]
  refine measure_mono fun g hg => ?_
  have h1 : (τ g)⁻¹ • g ∈ B := hg.1
  have h2 : τ g = 1 := hg.2
  rwa [h2, inv_one, one_smul] at h1

variable {F : CuspFrame G}

/-- **Lattices in groups of rank one are integrable.** -/
theorem IsTight.exists_map (h : F.IsTight Γ) (D : Domain μ Γ) {Q r : ℝ} (hQ : F.HasDecay μ Q)
    (hr : 0 < r) (hrQ : r < Q) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Γ →* (E ≃ₗᵢ[ℝ] E)) {a : Γ → E} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    ∃ F₀ : G → E, StronglyMeasurable F₀ ∧ (∀ (γ : Γ) g, F₀ (γ • g) = π γ (F₀ g) + a γ) ∧
      ∀ k : G, MemLp (fun g => F₀ (g * k) - F₀ g) (ENNReal.ofReal r) (μ.restrict D.carrier) := by
  classical
  obtain ⟨c, hc0, hcε, hrot⟩ := F.exists_rotates F.isSize.pos
  obtain ⟨C, hC, hcov⟩ := h.exists_cover hc0 hcε
  have hLm : ∀ t, MeasurableSet (F.layer Γ c C t) := fun t =>
    (isCompact_layer h.sparse hC t).measurableSet
  obtain ⟨S, hS⟩ : ∃ S : Set G, S = ⋃ n : ℕ, F.layer Γ c C n := ⟨_, rfl⟩
  obtain ⟨τ, hτ, hτe, hτS⟩ := exists_return D (S := S)
    (hS ▸ MeasurableSet.iUnion fun n => hLm n) fun g => by
      rcases hcov g with ⟨γ, hγ, hg⟩ | ⟨γ, hγ, b, hb, hbg, s, hs, k, hk, e⟩
      · refine ⟨⟨γ, hγ⟩, ?_⟩
        rw [hS]
        exact mem_iUnion.2 ⟨0, Or.inl hg⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge s
        refine ⟨⟨γ, hγ⟩, ?_⟩
        rw [hS]
        exact mem_iUnion.2 ⟨n, Or.inr ⟨b, hb, hbg, s, hs, hn, k, hk, e⟩⟩
  have hτS' : ∀ g, ∃ n : ℕ, (τ g)⁻¹ • g ∈ F.layer Γ c C n := fun g => by
    have h1 := hτS g
    rw [hS] at h1
    exact mem_iUnion.1 h1
  have hF₀ : StronglyMeasurable fun g => a (τ g) :=
    (StronglyMeasurable.of_discrete (f := a)).comp_measurable hτ
  refine ⟨fun g => a (τ g), hF₀, fun γ g => (congrArg a (hτe γ g)).trans (ha γ (τ g)), fun k₀ => ?_⟩
  -- the length on `Γ`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : G → ℝ, ∀ γ : Γ, ℓ γ = ‖a γ‖ :=
    ⟨fun g => if hg : g ∈ Γ then ‖a ⟨g, hg⟩‖ else 0, fun γ => dif_pos γ.2⟩
  obtain ⟨M, hM, hlen⟩ := h.exists_length_le (ℓ := ℓ) (fun γ hγ δ hδ => by
    have h1 := hℓ ⟨γ, hγ⟩
    have h2 := hℓ ⟨δ, hδ⟩
    have h3 := hℓ (⟨γ, hγ⟩ * ⟨δ, hδ⟩)
    rw [ha] at h3
    change ℓ (γ * δ) = _ at h3
    change ℓ γ = _ at h1
    change ℓ δ = _ at h2
    rw [h1, h2, h3]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, add_comm]) hC hcε hrot k₀
  obtain ⟨V, hV, hVt⟩ := exists_measure_deep_le hQ h.sparse h.wild hC c
  refine memLp_of_layers (((hF₀.comp_measurable (continuous_mul_const k₀).measurable).sub
    hF₀).aestronglyMeasurable) hr hrQ hM (A := fun n : ℕ => {g | (τ g)⁻¹ • g ∈ F.layer Γ c C n})
      hτS' (fun n => ((measurable_subtype_coe.comp hτ.inv).mul measurable_id) (hLm n)) ?_ hV ?_
  · intro n g hg
    obtain ⟨m, hm⟩ := hτS' (g * k₀)
    have h1 := hlen n n.cast_nonneg _ hg m _ hm ((τ g)⁻¹ * τ (g * k₀) : Γ) (Subtype.prop _) (by
      change ((τ g)⁻¹ * τ (g * k₀) : Γ) • (τ (g * k₀))⁻¹ • (g * k₀) = ((τ g)⁻¹ • g) * k₀
      rw [smul_smul, mul_inv_cancel_right]
      exact (mul_assoc ((τ g)⁻¹ : Γ).1 g k₀).symm)
    rw [hℓ] at h1
    have h2 := ha (τ g) ((τ g)⁻¹ * τ (g * k₀))
    rw [mul_inv_cancel_left] at h2
    change ‖a (τ (g * k₀)) - a (τ g)‖ ≤ _
    rwa [h2, add_sub_cancel_right, LinearIsometryEquiv.norm_map]
  · intro n
    have hm : MeasurableSet {g | (τ g)⁻¹ • g ∈ F.layer Γ c C n} :=
      ((measurable_subtype_coe.comp hτ.inv).mul measurable_id) (hLm n)
    rw [Measure.restrict_apply hm.compl]
    have hS0 : MeasurableSet S := by
      rw [hS]
      exact MeasurableSet.iUnion fun m => hLm m
    have hSm : MeasurableSet (S \ F.layer Γ c C n) := hS0.diff (hLm n)
    refine ((measure_mono fun g hg => ?_).trans (measure_return_le D hτ hτe hSm)).trans
      ((measure_mono ?_).trans (hVt n n.cast_nonneg))
    · exact ⟨⟨hτS g, hg.1⟩, hg.2⟩
    · rintro x ⟨hx, hxn⟩
      rw [hS] at hx
      obtain ⟨m, hx⟩ := mem_iUnion.1 hx
      rcases hx with hx | ⟨b, hb, hbg, s, hs, -, k, hk, e⟩
      · exact absurd (Or.inl hx) hxn
      · refine ⟨b, hb, hbg, s, ?_, k, hk, e⟩
        by_contra h1
        exact hxn (Or.inr ⟨b, hb, hbg, s, hs, (not_le.1 h1).le, k, hk, e⟩)

end GroupApproximation.Taut.Cusp.CuspFrame
