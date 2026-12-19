import Mathlib.MeasureTheory.Measure.Haar.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Points of a quotient of finite volume without short elements

Let `Γ` be a discrete subgroup of finite covolume in a locally compact group `G`, and let `U` be a
neighbourhood of `1`. The elements `g` for which `g⁻¹ Γ g` meets `U` only in `1` lie in `Γ C` for a
compact set `C` (`exists_compact_of_isThick`).

The proof is the usual one. Take a small neighbourhood `V` of `1`. If the sets `Γ gᵢ V` are
disjoint and each `gᵢ V` is mapped injectively to the quotient, their number is at most the volume
of the quotient divided by the volume of `V` (`card_mul_le`). So there is a largest family of this
kind, and every other `g` of this kind is close to it, modulo `Γ`.
-/

open MeasureTheory Set Topology
open scoped Pointwise ENNReal

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G]

/-- No element of `Γ` other than `1` has its conjugate by `g` in `U`. -/
def IsThick (Γ : Subgroup G) (U : Set G) (g : G) : Prop :=
  ∀ γ ∈ Γ, g⁻¹ * γ * g ∈ U → γ = 1

/-- The sets `Γ g V`, for `g` in the family, are disjoint, and each `g V` is mapped injectively to
the quotient by `Γ`. -/
def IsSpread (Γ : Subgroup G) (V : Set G) (s : Finset G) : Prop :=
  ∀ g ∈ s, ∀ h ∈ s, ∀ γ ∈ Γ, ∀ v ∈ V, ∀ w ∈ V, γ * (g * v) = h * w → γ = 1 ∧ g = h

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {Γ : Subgroup G} {μ : Measure G} {D : Set G}

/-- The number of the sets is at most the volume of the quotient divided by the volume of `V`. -/
theorem card_mul_le [Countable Γ] [μ.IsMulLeftInvariant] (hDm : MeasurableSet D)
    (hD : ∀ g : G, ∃ γ ∈ Γ, γ * g ∈ D) {V : Set G} (hV : IsOpen V) {s : Finset G}
    (hs : IsSpread Γ V s) : (s.card : ℝ≥0∞) * μ V ≤ μ D := by
  have hopen : ∀ g h : G, IsOpen (g • h • V) := fun g h => (hV.smul h).smul g
  have h1 : ∑' i : s × Γ, μ (((i.2 : G) • (i.1 : G) • V) ∩ D) ≤ μ D := by
    refine (tsum_meas_le_meas_iUnion_of_disjoint μ
      (fun i : s × Γ => (hopen (i.2 : G) (i.1 : G)).measurableSet.inter hDm) ?_).trans
        (measure_mono (iUnion_subset fun i => inter_subset_right))
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hy => hij ?_
    obtain ⟨⟨_, ⟨v, hv, rfl⟩, h2⟩, -⟩ := hx
    obtain ⟨⟨_, ⟨w, hw, rfl⟩, h3⟩, -⟩ := hy
    have h2' : (i.2 : G) * ((i.1 : G) * v) = x := h2
    have h3' : (j.2 : G) * ((j.1 : G) * w) = x := h3
    obtain ⟨h4, h5⟩ := hs i.1 i.1.2 j.1 j.1.2 ((j.2 : G)⁻¹ * i.2)
      (Γ.mul_mem (Γ.inv_mem j.2.2) i.2.2) v hv w hw (by
        rw [mul_assoc, h2', ← h3', inv_mul_cancel_left])
    exact Prod.ext (Subtype.ext h5) (Subtype.ext (inv_mul_eq_one.1 h4).symm)
  have h2 : ∀ g : s, μ V ≤ ∑' γ : Γ, μ (((γ : G) • (g : G) • V) ∩ D) := fun g => by
    have h3 : (g : G) • V ⊆ ⋃ γ : Γ, ((g : G) • V) ∩ (γ : G)⁻¹ • D := fun x hx => by
      obtain ⟨γ, hγ, h⟩ := hD x
      exact mem_iUnion.2 ⟨⟨γ, hγ⟩, hx, mem_inv_smul_set_iff.2 h⟩
    calc μ V = μ ((g : G) • V) := (measure_smul μ (g : G) V).symm
      _ ≤ ∑' γ : Γ, μ (((g : G) • V) ∩ (γ : G)⁻¹ • D) :=
        (measure_mono h3).trans (measure_iUnion_le _)
      _ = ∑' γ : Γ, μ (((γ : G) • (g : G) • V) ∩ D) := tsum_congr fun γ => by
        rw [← measure_smul μ (γ : G) (((g : G) • V) ∩ (γ : G)⁻¹ • D), smul_set_inter,
          smul_inv_smul]
  calc (s.card : ℝ≥0∞) * μ V = ∑' _g : s, μ V := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ∑' g : s, ∑' γ : Γ, μ (((γ : G) • (g : G) • V) ∩ D) := ENNReal.tsum_le_tsum h2
    _ = ∑' i : s × Γ, μ (((i.2 : G) • (i.1 : G) • V) ∩ D) :=
        (ENNReal.tsum_prod (f := fun (g : s) (γ : Γ) => μ (((γ : G) • (g : G) • V) ∩ D))).symm
    _ ≤ μ D := h1

/-- **The part of the quotient without short elements is compact.** -/
theorem exists_compact_of_isThick [LocallyCompactSpace G] [Countable Γ] [μ.IsHaarMeasure]
    (hDm : MeasurableSet D) (hDfin : μ D ≠ ∞) (hD : ∀ g : G, ∃ γ ∈ Γ, γ * g ∈ D) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ C : Set G, IsCompact C ∧ ∀ g, IsThick Γ U g → ∃ γ ∈ Γ, γ * g ∈ C := by
  classical
  obtain ⟨V₀, hV₀, hV₀U⟩ := exists_nhds_split_inv hU
  obtain ⟨L, hL, hL1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV⟩ : ∃ V, V = interior (V₀ ∩ L) := ⟨_, rfl⟩
  have hVo : IsOpen V := hV ▸ isOpen_interior
  have hV1 : (1 : G) ∈ V := hV ▸ mem_interior_iff_mem_nhds.2 (Filter.inter_mem hV₀ hL1)
  have hVs : V ⊆ V₀ ∩ L := hV ▸ interior_subset
  have hpos : μ V ≠ 0 := (hVo.measure_pos μ ⟨1, hV1⟩).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hDfin hpos)
  have hbound : ∀ s, IsSpread Γ V s → s.card ≤ N := fun s hs => by
    have h1 : (s.card : ℝ≥0∞) ≤ μ D / μ V :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inr hDfin)).2 (card_mul_le hDm hD hVo hs)
    exact_mod_cast (h1.trans_lt hN).le
  obtain ⟨s, hs, hmax⟩ : ∃ s, IsSpread Γ V s ∧ ∀ t, IsSpread Γ V t → t.card ≤ s.card := by
    have hne : {n | ∃ s, IsSpread Γ V s ∧ s.card = n}.Nonempty :=
      ⟨_, ∅, fun g hg => absurd hg (Finset.notMem_empty g), rfl⟩
    have hbdd : BddAbove {n | ∃ s, IsSpread Γ V s ∧ s.card = n} :=
      ⟨N, fun _ ⟨s, hs, h⟩ => h ▸ hbound s hs⟩
    obtain ⟨s, hs, h⟩ := Nat.sSup_mem hne hbdd
    exact ⟨s, hs, fun t ht => h ▸ le_csSup hbdd ⟨t, ht, rfl⟩⟩
  refine ⟨⋃ h ∈ s, h • (L * L⁻¹), s.isCompact_biUnion fun h _ => (hL.mul hL.inv).smul h,
    fun g hg => ?_⟩
  by_cases hex : ∃ h ∈ s, ∃ γ ∈ Γ, ∃ v ∈ V, ∃ w ∈ V, γ * (g * v) = h * w
  · obtain ⟨h, hh, γ, hγ, v, hv, w, hw, e⟩ := hex
    refine ⟨γ, hγ, mem_iUnion₂.2 ⟨h, hh, w * v⁻¹,
      Set.mul_mem_mul (hVs hw).2 (Set.inv_mem_inv.2 (hVs hv).2), ?_⟩⟩
    change h * (w * v⁻¹) = γ * g
    rw [← mul_assoc, ← e, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  · exfalso
    have hgs : g ∉ s := fun h => hex ⟨g, h, 1, Γ.one_mem, 1, hV1, 1, hV1, by rw [one_mul]⟩
    have h1 : IsSpread Γ V (insert g s) := by
      intro x hx y hy γ hγ v hv w hw e
      rcases Finset.mem_insert.1 hx with rfl | hxs
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · refine ⟨hg γ hγ ?_, rfl⟩
          have h2 : y⁻¹ * γ * y = w / v := by
            rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, e,
              inv_mul_cancel_left]
          rw [h2]
          exact hV₀U w (hVs hw).1 v (hVs hv).1
        · exact absurd ⟨y, hy, γ, hγ, v, hv, w, hw, e⟩ hex
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · refine absurd ⟨x, hxs, γ⁻¹, Γ.inv_mem hγ, w, hw, v, hv, ?_⟩ hex
          rw [← e, inv_mul_cancel_left]
        · exact hs x hxs y hy γ hγ v hv w hw e
    have h2 := hmax _ h1
    rw [Finset.card_insert_of_notMem hgs] at h2
    omega

end GroupApproximation.Taut.Cusp
