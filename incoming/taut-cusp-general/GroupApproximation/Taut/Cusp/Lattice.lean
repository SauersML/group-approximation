import GroupApproximation.Taut.Couplings.Haar
import GroupApproximation.Taut.Cusp.Cover
import GroupApproximation.Taut.Cusp.Thick
import GroupApproximation.Taut.Kazhdan.Induce

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Lattices without torsion are tight, and subgroups of finite index of lattices are lattices

A lattice without torsion in a group of rank one has the three properties of `CuspFrame.IsTight`
(`isTight_of_isLattice`): it has finitely many elements in each compact set, the powers of an
element other than `1` leave every compact set, and the points at which no element is short lie over
a compact set.

A subgroup of finite index in a lattice is a lattice (`isLattice_of_finite`).
-/

open MeasureTheory Set Topology
open scoped ENNReal

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Γ : Subgroup G}

theorem sparse_of_discrete (hd : DiscreteTopology Γ) : Sparse Γ := fun C hC => by
  have h := Couplings.finite_of_isCompact (j := Γ.subtype) Γ.subtype_injective
    (by rw [Subgroup.range_subtype]; exact hd) hC
  refine (h.image Subtype.val).subset ?_
  rintro γ ⟨hγ, hγC⟩
  exact ⟨⟨γ, hγ⟩, hγC, rfl⟩

/-- The powers of an element of infinite order in a discrete group leave every compact set. -/
theorem wild_of_sparse (h : Sparse Γ) {γ : G} (hγ : γ ∈ Γ) (ho : ¬IsOfFinOrder γ) : Wild γ := by
  intro C hC
  by_contra hno
  have h1 : ∀ k : ℤ, γ ^ k ∈ C := fun k => by
    by_contra h2
    exact hno ⟨k, h2⟩
  have h2 : (range fun k : ℤ => γ ^ k).Infinite :=
    infinite_range_of_injective (injective_zpow_iff_not_isOfFinOrder.2 ho)
  refine h2 ((h C hC).subset ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨Γ.zpow_mem hγ k, h1 k⟩

variable [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- A lattice has a fundamental domain. -/
theorem exists_domain (hΓ : Couplings.IsLattice μ Γ) : Nonempty (Kazhdan.Domain μ Γ) := by
  haveI : Countable Γ := Couplings.countable_of_discrete hΓ.discrete
  obtain ⟨D₀, hD, hDf, hDu⟩ := Couplings.exists_left_domain (μ := μ) (ι := Γ.subtype)
    Γ.subtype_injective (by rw [Subgroup.range_subtype]; exact hΓ)
  exact ⟨⟨D₀, hD, hDf, hDu⟩⟩

/-- **Lattices without torsion are tight.** -/
theorem isTight_of_isLattice (F : CuspFrame G) (hΓ : Couplings.IsLattice μ Γ)
    (htf : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1) : F.IsTight Γ := by
  haveI : Countable Γ := Couplings.countable_of_discrete hΓ.discrete
  have hs := sparse_of_discrete hΓ.discrete
  refine ⟨hs, fun γ hγ h1 => wild_of_sparse hs hγ fun h => h1 (htf γ hγ h), fun c hc => ?_⟩
  obtain ⟨D₀, hD, hDf, hDu⟩ := Couplings.exists_left_domain (μ := μ) (ι := Γ.subtype)
    Γ.subtype_injective (by rw [Subgroup.range_subtype]; exact hΓ)
  refine exists_compact_of_isThick (μ := μ) hD hDf (fun g => ?_) ?_
  · obtain ⟨γ, hγ, -⟩ := hDu g
    exact ⟨γ, γ.2, hγ⟩
  · refine (isOpen_lt F.continuous_size continuous_const).mem_nhds ?_
    change F.size 1 < c
    rwa [F.size_one]

/-- **Subgroups of finite index of lattices are lattices.** -/
theorem isLattice_of_finite (hΓ : Couplings.IsLattice μ Γ) {Δ : Subgroup G} (hle : Δ ≤ Γ)
    {T : Set G} (hT : T.Finite) (hcov : ∀ γ ∈ Γ, ∃ t ∈ T, t ∈ Γ ∧ γ * t ∈ Δ) :
    Couplings.IsLattice μ Δ := by
  obtain ⟨F, hF, hFfin, hFc⟩ := hΓ.covolume
  refine ⟨DiscreteTopology.of_subset (s := (Γ : Set G)) hΓ.discrete hle,
    ⋃ t ∈ T, (fun g => g * t⁻¹) ⁻¹' F, ?_, ?_, fun g => ?_⟩
  · exact MeasurableSet.biUnion hT.countable fun t _ => (continuous_mul_const t⁻¹).measurable hF
  · refine (measure_biUnion_lt_top hT fun t _ => ?_).ne
    rw [measure_preimage_mul_right]
    exact hFfin.lt_top
  · obtain ⟨γ, hγ, hg⟩ := hFc g
    obtain ⟨t, ht, -, hγt⟩ := hcov γ hγ
    refine ⟨γ * t, hγt, mem_iUnion₂.2 ⟨t, ht, ?_⟩⟩
    change g * (γ * t) * t⁻¹ ∈ F
    rwa [← mul_assoc, mul_inv_cancel_right]

/-- Representatives for the cosets of a subgroup of finite index. -/
theorem exists_representatives {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.FiniteIndex] :
    ∃ T : Set Γ, T.Finite ∧ ∀ γ, ∃ t ∈ T, γ * t ∈ N := by
  refine ⟨range fun q : Γ ⧸ N => q.out, finite_range _, fun γ => ⟨_, ⟨(γ⁻¹ : Γ), rfl⟩, ?_⟩⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N γ⁻¹
  change γ * (QuotientGroup.mk γ⁻¹ : Γ ⧸ N).out ∈ N
  rw [hh, mul_inv_cancel_left]
  exact h.2

end GroupApproximation.Taut.Cusp
