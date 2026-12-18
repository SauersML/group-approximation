import GroupApproximation.Taut.Kazhdan.Induce
import GroupApproximation.Taut.Lattice.Action
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UrysohnsLemma

set_option autoImplicit false

/-!
# Property (T) of a cocompact lattice, from its action on the group

Let the subgroup `Γ` of a unimodular group `G` act on `G` by multiplication from the left, and
suppose that this action is free, properly discontinuous and cocompact (`IsUniformAction Γ G`). If
`G` has property (T), then `Γ` has it (`hasKazhdanPropertyT_of_isUniformAction`).

This is the theorem of the file `Induce`, with its premises on `Γ` supplied by the action. The
continuous function with compact support whose translates sum to 1 comes from a function that is 1
on a compact set which meets every orbit, divided by the sum of its translates (`exists_cutoff`).
-/

open MeasureTheory Topology

namespace GroupApproximation.Taut.Kazhdan

/-- A uniform action has a continuous cut-off function: it is at least 0 and has compact support,
and its translates sum to 1. -/
theorem exists_cutoff {Γ X : Type*} [Group Γ] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MulAction Γ X] (h : IsUniformAction Γ X) :
    ∃ χ : X → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x) ∧ HasCompactSupport χ ∧
      ∀ x, ∑ᶠ γ : Γ, χ (γ • x) = 1 := by
  obtain ⟨K, hK, hcov⟩ := h.cocompact
  obtain ⟨ψ, hψ1, -, hψc, hψI⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hψI x).1
  have hloc : LocallyFinite fun γ : Γ => Function.support fun x : X => ψ (γ • x) := fun x => by
    obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds x
    refine ⟨N, hN, (h.finite_inter N _ hNc hψc).subset ?_⟩
    rintro γ ⟨y, hy, hyN⟩
    exact ⟨y, hyN, subset_tsupport ψ hy⟩
  have hfin : ∀ x : X, (Function.support fun γ : Γ => ψ (γ • x)).Finite := fun x => by
    refine (h.finite_inter {x} _ isCompact_singleton hψc).subset fun γ hγ => ?_
    exact ⟨x, rfl, subset_tsupport ψ hγ⟩
  obtain ⟨s, hs⟩ : ∃ s : X → ℝ, ∀ x, s x = ∑ᶠ γ : Γ, ψ (γ • x) := ⟨_, fun _ => rfl⟩
  have hsc : Continuous s := by
    rw [funext hs]
    exact continuous_finsum (fun γ => ψ.continuous.comp (h.continuous_smul γ)) hloc
  have hpos : ∀ x, 0 < s x := fun x => by
    obtain ⟨γ, hγ⟩ := hcov x
    have h1 : ψ (γ • x) = 1 := hψ1 hγ
    rw [hs, finsum_eq_sum_of_support_subset _ (s := (hfin x).toFinset) (by simp)]
    refine Finset.sum_pos' (fun γ _ => hψ0 _) ⟨γ, ?_, by rw [h1]; exact one_pos⟩
    rw [Set.Finite.mem_toFinset]
    change ψ (γ • x) ≠ 0
    rw [h1]
    exact one_ne_zero
  have hinv : ∀ (γ : Γ) (x : X), s (γ • x) = s x := fun γ x => by
    rw [hs, hs, ← finsum_comp_equiv (Equiv.mulRight γ) (f := fun γ' : Γ => ψ (γ' • x))]
    exact finsum_congr fun γ' => by rw [Equiv.coe_mulRight, mul_smul]
  refine ⟨fun x => ψ x * (s x)⁻¹, ψ.continuous.mul (hsc.inv₀ fun x => (hpos x).ne'),
    fun x => mul_nonneg (hψ0 x) (inv_nonneg.2 (hpos x).le), hψc.mul_right, fun x => ?_⟩
  have h2 : ∀ γ : Γ, ψ (γ • x) * (s (γ • x))⁻¹ = ψ (γ • x) * (s x)⁻¹ := fun γ => by rw [hinv]
  rw [finsum_congr h2, ← finsum_mul, ← hs, mul_inv_cancel₀ (hpos x).ne']

/-- **Property (T) goes down to a group that acts uniformly.** The premise `h` is property (T) of
`G`: a vector that is moved little by a certain compact set is close to a fixed vector. -/
theorem hasKazhdanPropertyT_of_isUniformAction
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ]
    (hΓ : IsUniformAction Γ G) {K : Set G} {C : ℝ} (hK : IsCompact K) (hC : 0 ≤ C)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
      0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u) :
    HasKazhdanPropertyT.{0, 0} Γ := by
  obtain ⟨D, hD, hDc, hDu⟩ := fundamentalDomainOfUniform Γ G hΓ
  obtain ⟨χ, hχ, hχ0, hχc, hχ1⟩ := exists_cutoff hΓ
  exact hasKazhdanPropertyT_of_exists_fixed μ Γ hΓ.finite_inter hD hDc hDu hχ hχ0 hχc hχ1 hK hC h

end GroupApproximation.Taut.Kazhdan
