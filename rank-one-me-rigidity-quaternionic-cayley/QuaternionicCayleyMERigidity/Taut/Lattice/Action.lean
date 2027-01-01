/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Separation.Basic

set_option autoImplicit false

/-!
# Free, properly discontinuous and cocompact actions

The Borel fundamental domain with compact closure, and finitely many generators.

For the fundamental domain a compact set that meets every orbit is covered by finitely many open sets
`V i`, each of which meets every orbit at most once; the domain consists of the points of `V i` whose
orbit does not meet `V j` for `j < i`. The generators are the elements that move some point of a
compact set back into this set.
-/

@[expose] public section

open MeasureTheory Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {Γ H : Type*} [Group Γ] [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H]
  [MulAction Γ H]

/-- Every point has an open neighbourhood that meets every orbit at most once. -/
theorem IsUniformAction.exists_open (h : IsUniformAction Γ H) (x : H) :
    ∃ U : Set H, IsOpen U ∧ x ∈ U ∧ ∀ (g : Γ), ∀ y ∈ U, g • y ∈ U → g = 1 := by
  haveI : ContinuousConstSMul Γ H := ⟨h.continuous_smul⟩
  haveI : ProperlyDiscontinuousSMul Γ H := by
    constructor
    intro K L hK hL
    refine (h.finite_inter K L hK hL).subset ?_
    rintro g ⟨z, ⟨y, hy, rfl⟩, hz⟩
    exact ⟨y, hy, hz⟩
  obtain ⟨U, hU, hd⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image Γ x
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
  refine ⟨V, hV, hx, fun g y hy hgy => ?_⟩
  by_contra hg
  have hne : g • x ≠ x := fun he => hg (h.free g x he)
  exact Set.disjoint_left.1 (hd g hne) ⟨y, hVU hy, rfl⟩ (hVU hgy)

theorem fundamentalDomainOfUniform (Γ H : Type*) [Group Γ] [TopologicalSpace H] [T2Space H]
    [LocallyCompactSpace H] [MulAction Γ H] [MeasurableSpace H] [BorelSpace H] :
    FundamentalDomainOfUniform Γ H := by
  intro h
  obtain ⟨K, hK, hcov⟩ := h.cocompact
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  choose U hUo hxU hU using h.exists_open
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U fun x _ => (hUo x).mem_nhds (hxU x)
  obtain ⟨V, hVdef⟩ : ∃ V : Fin t.card → Set H, ∀ i, V i = U (t.equivFin.symm i) ∩ W :=
    ⟨_, fun _ => rfl⟩
  have hVo : ∀ i, IsOpen (V i) := fun i => by
    rw [hVdef]
    exact (hUo _).inter hWo
  have hV : ∀ (i : Fin t.card) (g : Γ), ∀ y ∈ V i, g • y ∈ V i → g = 1 := by
    intro i g y hy hgy
    rw [hVdef] at hy hgy
    exact hU _ g y hy.1 hgy.1
  have hVW : ∀ i, V i ⊆ W := fun i => by
    rw [hVdef]
    exact Set.inter_subset_right
  have hKV : ∀ y ∈ K, ∃ i, y ∈ V i := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
    refine ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    rw [hVdef, Equiv.symm_apply_apply]
    exact ⟨hyx, hKW hy⟩
  refine ⟨{y | ∃ i, y ∈ V i ∧ ∀ j < i, ∀ g : Γ, g • y ∉ V j}, ?_, ?_, ?_⟩
  · have hF : {y | ∃ i, y ∈ V i ∧ ∀ j < i, ∀ g : Γ, g • y ∉ V j} =
        ⋃ i, (V i ∩ ⋂ j, ⋂ (_ : j < i), (⋃ g : Γ, (fun y : H => g • y) ⁻¹' V j)ᶜ) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_preimage, not_exists]
    rw [hF]
    exact MeasurableSet.iUnion fun i => (hVo i).measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isOpen_iUnion fun g => (hVo j).preimage (h.continuous_smul g)).measurableSet.compl)
  · refine hWc.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro y ⟨i, hi, -⟩
    exact hVW i hi
  · intro y
    have hex : {i | ∃ g : Γ, g • y ∈ V i}.Nonempty := by
      obtain ⟨g, hg⟩ := hcov y
      obtain ⟨i, hi⟩ := hKV _ hg
      exact ⟨i, g, hi⟩
    obtain ⟨i, ⟨g, hg⟩, hmin⟩ := WellFounded.has_min wellFounded_lt _ hex
    have hmem : g • y ∈ {y | ∃ i, y ∈ V i ∧ ∀ j < i, ∀ g : Γ, g • y ∉ V j} := by
      refine ⟨i, hg, fun j hj g' hg' => hmin j ⟨g' * g, ?_⟩ hj⟩
      rwa [mul_smul]
    refine ⟨g, hmem, ?_⟩
    rintro g' ⟨i', hg', hmin'⟩
    have hii : i' = i := by
      rcases lt_trichotomy i' i with hlt | heq | hlt
      · exact absurd hlt (hmin i' ⟨g', hg'⟩)
      · exact heq
      · refine absurd ?_ (hmin' i hlt (g * g'⁻¹))
        rwa [smul_smul, inv_mul_cancel_right]
    rw [hii] at hg'
    have h1 : (g' * g⁻¹) • g • y ∈ V i := by
      rwa [smul_smul, inv_mul_cancel_right]
    exact mul_inv_eq_one.1 (hV i (g' * g⁻¹) (g • y) hg h1)

theorem finitelyGeneratedOfUniform (Γ H : Type*) [Group Γ] [TopologicalSpace H] [T2Space H]
    [LocallyCompactSpace H] [MulAction Γ H] [ConnectedSpace H] :
    FinitelyGeneratedOfUniform Γ H := by
  intro h
  obtain ⟨K, hK, hcov⟩ := h.cocompact
  obtain ⟨W, hWo, hKW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  have hS : {g : Γ | ∃ y ∈ closure W, g • y ∈ closure W}.Finite := h.finite_inter _ _ hWc hWc
  have hmem : ∀ (g : Γ), ∀ y ∈ W, g • y ∈ W →
      g ∈ Subgroup.closure {g : Γ | ∃ y ∈ closure W, g • y ∈ closure W} := fun g y hy hgy =>
    Subgroup.subset_closure ⟨y, subset_closure hy, subset_closure hgy⟩
  refine Group.fg_iff.2 ⟨_, ?_, hS⟩
  generalize Subgroup.closure {g : Γ | ∃ y ∈ closure W, g • y ∈ closure W} = D at hmem
  have hopen : ∀ s : Set Γ, IsOpen {y : H | ∃ g ∈ s, g • y ∈ W} := by
    intro s
    have hs : {y : H | ∃ g ∈ s, g • y ∈ W} = ⋃ g ∈ s, (fun y : H => g • y) ⁻¹' W := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    rw [hs]
    exact isOpen_biUnion fun g _ => hWo.preimage (h.continuous_smul g)
  have hdisj : Disjoint {y : H | ∃ g ∈ (D : Set Γ), g • y ∈ W}
      {y : H | ∃ g ∈ (D : Set Γ)ᶜ, g • y ∈ W} := by
    rw [Set.disjoint_left]
    rintro y ⟨g, hg, hgy⟩ ⟨g', hg', hgy'⟩
    have h1 : g' * g⁻¹ ∈ D := by
      refine hmem _ (g • y) hgy ?_
      rwa [smul_smul, inv_mul_cancel_right]
    have h2 := D.mul_mem h1 hg
    rw [inv_mul_cancel_right] at h2
    exact hg' h2
  have hcover : (Set.univ : Set H) ⊆ {y : H | ∃ g ∈ (D : Set Γ), g • y ∈ W} ∪
      {y : H | ∃ g ∈ (D : Set Γ)ᶜ, g • y ∈ W} := by
    intro y _
    obtain ⟨g, hg⟩ := hcov y
    by_cases hgD : g ∈ (D : Set Γ)
    · exact Or.inl ⟨g, hgD, hKW hg⟩
    · exact Or.inr ⟨g, hgD, hKW hg⟩
  obtain ⟨x⟩ : Nonempty H := inferInstance
  obtain ⟨g₀, hg₀⟩ := hcov x
  have hy₀ : g₀ • x ∈ W := hKW hg₀
  have hall : (Set.univ : Set H) ⊆ {y : H | ∃ g ∈ (D : Set Γ), g • y ∈ W} := by
    rcases isPreconnected_univ.subset_or_subset (hopen _) (hopen _) hdisj hcover with h1 | h1
    · exact h1
    · refine absurd (h1 (Set.mem_univ (g₀ • x))) (Set.disjoint_left.1 hdisj ⟨1, D.one_mem, ?_⟩)
      rwa [one_smul]
  refine (Subgroup.eq_top_iff' D).2 fun g => ?_
  obtain ⟨g', hg', hgy'⟩ := hall (Set.mem_univ (g⁻¹ • g₀ • x))
  have h1 : g' * g⁻¹ ∈ D := by
    refine hmem _ (g₀ • x) hy₀ ?_
    rwa [mul_smul]
  have h2 : g'⁻¹ * (g' * g⁻¹) ∈ D := D.mul_mem (D.inv_mem hg') h1
  rw [inv_mul_cancel_left] at h2
  exact D.inv_mem_iff.1 h2

end QuaternionicCayleyMERigidity.Lib.Taut
