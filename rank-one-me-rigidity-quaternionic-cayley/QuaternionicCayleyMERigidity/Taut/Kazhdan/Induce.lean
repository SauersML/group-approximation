/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Kazhdan.Kazhdan
public import QuaternionicCayleyMERigidity.Taut.Couplings.Haar
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.InduceSpace
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UrysohnsLemma

/-!
# Property (T) goes down to a lattice

Let `G` be a Hausdorff, locally compact, second countable, unimodular group.  Suppose that there are
a compact set `K` and a constant `C` such that, for every strongly continuous representation of `G`
by isometries of a real Hilbert space, every vector that `K` moves by at most `s` lies within `C s`
of a fixed vector.  Then every lattice `Γ` in `G` has Kazhdan's property (T)
(`hasKazhdanPropertyT_of_isLattice`).  The lattice may have torsion, and the quotient need not be
compact.

Let `D` be a fundamental domain of finite measure, and let `A` be a part of `D` with compact closure
that is almost all of `D`.  Let `v` be a unit vector of a representation `π` of `Γ` that is moved
little by finitely many elements.  There is a cut-off function `χ` with compact support whose
translates by `Γ` have the sum 1 on `A` and at most 1 elsewhere (`exists_cutoff`).  The function
`g ↦ ∑ γ, χ (γ g) • π γ⁻¹ v` is a vector of the induced representation (`start`).  It is bounded by
1, and on `A` it is close to `v`.  For `k` in `K` and `g` in `D` the points `g` and `g k` lie in
`Γ A`, except for a set of small measure.  So the function is moved little on `K`, and there is a
fixed vector `u` of the completed representation close to it.  The mean over `A` extends to the
completion, the mean of `u` is fixed by `Γ` (`meanExt_fixed`), and it is not zero, because it is
close to a multiple of `v`.

That lattices inherit property (T) is due to D. A. Kazhdan, and this is the usual way to induce a
representation.  The functions are continuous, so no measurable choice is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Filter Topology UniformSpace
open QuaternionicCayleyMERigidity.Lib.KirchbergCompletion (completionRep completionRep_coe)
open scoped ENNReal RealInnerProductSpace Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {Γ : Subgroup G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The mean on the completion -/

section Mean

variable {μ : Measure G} [μ.IsHaarMeasure] {D : Domain μ Γ} (A : Core D) (π : Γ →* (E ≃ₗᵢ[ℝ] E))

/-- The mean over a part of the fundamental domain, extended to the completion. -/
noncomputable def meanExt : Completion (Ind D π) →L[ℝ] E :=
  (mean π A).extend Completion.toComplL

variable {A π}

theorem meanExt_coe (Φ : Ind D π) : meanExt A π (Φ : Completion (Ind D π)) = mean π A Φ :=
  ContinuousLinearMap.extend_eq (f := mean π A) (e := Completion.toComplL)
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) Φ

theorem norm_meanExt_le (x : Completion (Ind D π)) :
    ‖meanExt A π x‖ ≤ √(μ.real A.carrier) * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (meanExt A π).continuous)
      (continuous_const.mul continuous_norm)
  | ih Φ =>
    rw [meanExt_coe, Completion.norm_coe]
    exact norm_setIntegral_fn_le A Φ

variable [Countable Γ] [μ.IsMulRightInvariant]

/-- The mean of a vector that is fixed by `G` is fixed by `Γ`. -/
theorem meanExt_fixed {u : Completion (Ind D π)}
    (hu : ∀ k, completionRep (shiftRep D π) k u = u) (γ : Γ) :
    π γ (meanExt A π u) = meanExt A π u := by
  obtain ⟨q, hq⟩ : ∃ q, q = μ.real ((closure A.carrier)⁻¹ * ({(γ : G)} * closure A.carrier)) :=
    ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact measureReal_nonneg
  obtain ⟨V, hV⟩ : ∃ V, V = √(μ.real A.carrier) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Real.sqrt_nonneg _
  have key : ∀ ε : ℝ, 0 < ε →
      ‖π γ (meanExt A π u) - meanExt A π u‖ ≤ ε * (2 * V + 2 * √q) := by
    intro ε hε
    obtain ⟨Φ, hΦ⟩ := (Completion.denseRange_coe (α := Ind D π)).exists_dist_lt u hε
    rw [dist_eq_norm] at hΦ
    have h1 : ∀ k, ‖shiftRep D π k Φ - Φ‖ ≤ 2 * ε := by
      intro k
      have e : ((shiftRep D π k Φ - Φ : Ind D π) : Completion (Ind D π)) =
          completionRep (shiftRep D π) k ((Φ : Completion (Ind D π)) - u) +
            (u - (Φ : Completion (Ind D π))) := by
        rw [Completion.coe_sub, map_sub, hu k, completionRep_coe]
        abel
      rw [← Completion.norm_coe, e]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev (Φ : Completion (Ind D π)) u]
      linarith
    have h2 : ‖π γ (mean π A Φ) - mean π A Φ‖ ≤ √q * (2 * ε) := by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two hε.le))).1 ?_
      rw [mul_pow, Real.sq_sqrt hq0, hq]
      exact norm_mean_sub_sq_le A γ Φ h1
    have h3 : ‖meanExt A π u - mean π A Φ‖ ≤ V * ε := by
      rw [← meanExt_coe, ← map_sub, hV]
      exact (norm_meanExt_le _).trans (mul_le_mul_of_nonneg_left hΦ.le (Real.sqrt_nonneg _))
    have e : π γ (meanExt A π u) - meanExt A π u =
        π γ (meanExt A π u - mean π A Φ) + (π γ (mean π A Φ) - mean π A Φ) +
          (mean π A Φ - meanExt A π u) := by
      rw [map_sub]
      abel
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev (mean π A Φ)]
    linarith
  by_contra hne
  have ha : 0 < ‖π γ (meanExt A π u) - meanExt A π u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hC : 0 < 2 * V + 2 * √q + 1 := by
    have := Real.sqrt_nonneg q
    linarith
  have h := key _ (div_pos ha hC)
  rw [div_mul_eq_mul_div, le_div_iff₀ hC] at h
  linarith

end Mean

/-! ### The cut-off function -/

/-- Only finitely many elements of a discrete subgroup move a point of a compact set to another
compact set. -/
theorem finite_translates (hd : DiscreteTopology Γ) {L L' : Set G} (hL : IsCompact L)
    (hL' : IsCompact L') : {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite := by
  have h := Couplings.finite_of_isCompact (j := Γ.subtype) Γ.subtype_injective
    (by rw [Subgroup.range_subtype]; exact hd) (hL'.mul hL.inv)
  refine h.subset ?_
  rintro γ ⟨g, hg, hγ⟩
  have h2 := Set.mul_mem_mul hγ (Set.inv_mem_inv.2 hg)
  rw [Subgroup.smul_def, smul_eq_mul, mul_inv_cancel_right] at h2
  exact h2

/-- For every compact set `A` there is a continuous function with compact support whose translates
by `Γ` have the sum 1 on the translates of `A` and at most 1 elsewhere. -/
theorem exists_cutoff
    (hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite)
    {A : Set G} (hA : IsCompact A) :
    ∃ χ : G → ℝ, Continuous χ ∧ (∀ g, 0 ≤ χ g) ∧ HasCompactSupport χ ∧
      (∀ g, ∑ᶠ γ : Γ, χ (γ • g) ≤ 1) ∧
      ∀ (δ : Γ) (g : G), δ • g ∈ A → ∑ᶠ γ : Γ, χ (γ • g) = 1 := by
  obtain ⟨ψ, hψ1, -, hψc, hψI⟩ :=
    exists_continuous_one_zero_of_isCompact hA isClosed_empty (Set.disjoint_empty A)
  have hψ0 : ∀ g, 0 ≤ ψ g := fun g => (hψI g).1
  have hloc : LocallyFinite fun γ : Γ => Function.support fun g : G => ψ (γ • g) := fun g => by
    obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds g
    refine ⟨N, hN, (hfin N _ hNc hψc).subset ?_⟩
    rintro γ ⟨y, hy, hyN⟩
    exact ⟨y, hyN, subset_tsupport ψ hy⟩
  have hf : ∀ g : G, (Function.support fun γ : Γ => ψ (γ • g)).Finite := fun g => by
    refine (hfin {g} _ isCompact_singleton hψc).subset fun γ hγ => ?_
    exact ⟨g, rfl, subset_tsupport ψ hγ⟩
  obtain ⟨s, hs⟩ : ∃ s : G → ℝ, ∀ g, s g = ∑ᶠ γ : Γ, ψ (γ • g) := ⟨_, fun _ => rfl⟩
  have hsc : Continuous s := by
    rw [funext hs]
    exact continuous_finsum (fun γ => ψ.continuous.comp (continuous_const_mul (γ : G))) hloc
  have hs1 : ∀ (δ : Γ) (g : G), δ • g ∈ A → 1 ≤ s g := fun δ g hδ => by
    have h1 : ψ (δ • g) = 1 := hψ1 hδ
    have h2 : δ ∈ (hf g).toFinset := by
      rw [Set.Finite.mem_toFinset]
      change ψ (δ • g) ≠ 0
      rw [h1]
      exact one_ne_zero
    rw [hs, finsum_eq_sum_of_support_subset _ (s := (hf g).toFinset) (by simp)]
    calc (1 : ℝ) = ψ (δ • g) := h1.symm
      _ ≤ ∑ γ ∈ (hf g).toFinset, ψ (γ • g) :=
        Finset.single_le_sum (f := fun γ : Γ => ψ (γ • g)) (fun γ _ => hψ0 _) h2
  have hinv : ∀ (γ : Γ) (g : G), s (γ • g) = s g := fun γ g => by
    rw [hs, hs, ← finsum_comp_equiv (Equiv.mulRight γ) (f := fun γ' : Γ => ψ (γ' • g))]
    exact finsum_congr fun γ' => by rw [Equiv.coe_mulRight, mul_smul]
  have hm : ∀ g, 0 < max (s g) 1 := fun g => zero_lt_one.trans_le (le_max_right _ _)
  have hsum : ∀ g, ∑ᶠ γ : Γ, ψ (γ • g) * (max (s (γ • g)) 1)⁻¹ = s g * (max (s g) 1)⁻¹ :=
    fun g => by
      have h2 : ∀ γ : Γ, ψ (γ • g) * (max (s (γ • g)) 1)⁻¹ = ψ (γ • g) * (max (s g) 1)⁻¹ :=
        fun γ => by rw [hinv]
      rw [finsum_congr h2, ← finsum_mul, ← hs]
  refine ⟨fun g => ψ g * (max (s g) 1)⁻¹,
    ψ.continuous.mul ((hsc.max continuous_const).inv₀ fun g => (hm g).ne'),
    fun g => mul_nonneg (hψ0 g) (inv_nonneg.2 (hm g).le), hψc.mul_right, fun g => ?_,
    fun δ g hδ => ?_⟩
  · refine (hsum g).trans_le ?_
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (le_max_left _ _) (hm g).le
  · refine (hsum g).trans ?_
    rw [max_eq_left (hs1 δ g hδ), mul_inv_cancel₀ (zero_lt_one.trans_le (hs1 δ g hδ)).ne']

/-! ### The vector to start from -/

section Start

variable {χ : G → ℝ}

/-- A sum of translates with weights `χ (γ g)` is close to `v` if all terms that occur are. -/
theorem norm_finsum_sub_le (hχ0 : ∀ g, 0 ≤ χ g) (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) {ε : ℝ} (g : G)
    (hχ1 : ∑ᶠ γ : Γ, χ (γ • g) = 1) {S : Set Γ} (hS : S.Finite)
    (hg : ∀ γ : Γ, χ (γ • g) ≠ 0 → γ ∈ S) (hv : ∀ γ ∈ S, ‖π γ⁻¹ v - v‖ ≤ ε) :
    ‖∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v - v‖ ≤ ε := by
  have h1 : ∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v = ∑ γ ∈ hS.toFinset, χ (γ • g) • π γ⁻¹ v :=
    finsum_eq_sum_of_support_subset _ fun γ hγ =>
      Finset.mem_coe.2 (hS.mem_toFinset.2 (hg γ
        (left_ne_zero_of_smul (show χ (γ • g) • π γ⁻¹ v ≠ 0 from hγ))))
  have h2 : ∑ γ ∈ hS.toFinset, χ (γ • g) = 1 := by
    rw [← hχ1]
    exact (finsum_eq_sum_of_support_subset _ fun γ hγ =>
      Finset.mem_coe.2 (hS.mem_toFinset.2 (hg γ hγ))).symm
  have h3 : ∑ γ ∈ hS.toFinset, χ (γ • g) • π γ⁻¹ v - v =
      ∑ γ ∈ hS.toFinset, χ (γ • g) • (π γ⁻¹ v - v) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
  rw [h1, h3]
  calc ‖∑ γ ∈ hS.toFinset, χ (γ • g) • (π γ⁻¹ v - v)‖
      ≤ ∑ γ ∈ hS.toFinset, ‖χ (γ • g) • (π γ⁻¹ v - v)‖ := norm_sum_le _ _
    _ ≤ ∑ γ ∈ hS.toFinset, χ (γ • g) * ε := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hχ0 _)]
        exact mul_le_mul_of_nonneg_left (hv γ (hS.mem_toFinset.1 hγ)) (hχ0 _)
    _ = ε := by rw [← Finset.sum_mul, h2, one_mul]

theorem continuous_start (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite)
    (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) : Continuous fun g => ∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v := by
  refine continuous_finsum
    (fun γ => (hχ.comp (continuous_const_mul (γ : G))).smul continuous_const) fun g => ?_
  obtain ⟨L, hL, hLg⟩ := exists_compact_mem_nhds g
  refine ⟨L, hLg, (hfin L (tsupport χ) hL hχc).subset ?_⟩
  rintro γ ⟨x, hx, hxL⟩
  exact ⟨x, hxL, subset_tsupport χ
    (left_ne_zero_of_smul (show χ (γ • x) • π γ⁻¹ v ≠ 0 from hx))⟩

theorem start_smul (χ : G → ℝ) (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) (δ : Γ) (g : G) :
    ∑ᶠ γ : Γ, χ (γ • δ • g) • π γ⁻¹ v = π δ (∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v) := by
  have h1 : π δ (∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v) = ∑ᶠ γ : Γ, π δ (χ (γ • g) • π γ⁻¹ v) :=
    (π δ).toLinearEquiv.toAddEquiv.map_finsum _
  rw [h1]
  refine Eq.trans (finsum_congr fun γ => ?_) (finsum_comp_equiv (Equiv.mulRight δ))
  change χ (γ • δ • g) • π γ⁻¹ v = π δ (χ ((γ * δ) • g) • π (γ * δ)⁻¹ v)
  have h2 : π δ (π (γ * δ)⁻¹ v) = π γ⁻¹ v := by
    have h : π (δ * (γ * δ)⁻¹) v = π δ (π (γ * δ)⁻¹ v) := by
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [← h, mul_inv_rev, mul_inv_cancel_left]
  rw [LinearIsometryEquiv.map_smul, h2, mul_smul]

/-- A sum of translates with weights `χ (γ g)` is not longer than `v`. -/
theorem norm_start_le (hχ0 : ∀ g, 0 ≤ χ g) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ g, ∑ᶠ γ : Γ, χ (γ • g) ≤ 1)
    (hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite)
    (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) (g : G) : ‖∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v‖ ≤ ‖v‖ := by
  have hS : {γ : Γ | χ (γ • g) ≠ 0}.Finite :=
    (hfin {g} (tsupport χ) isCompact_singleton hχc).subset fun γ hγ =>
      ⟨g, rfl, subset_tsupport χ hγ⟩
  have h1 : ∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v = ∑ γ ∈ hS.toFinset, χ (γ • g) • π γ⁻¹ v :=
    finsum_eq_sum_of_support_subset _ fun γ hγ =>
      Finset.mem_coe.2 (hS.mem_toFinset.2
        (left_ne_zero_of_smul (show χ (γ • g) • π γ⁻¹ v ≠ 0 from hγ)))
  have h2 : ∑ γ ∈ hS.toFinset, χ (γ • g) ≤ 1 := by
    refine (finsum_eq_sum_of_support_subset (fun γ : Γ => χ (γ • g)) fun γ hγ => ?_).symm.trans_le
      (hχ1 g)
    exact Finset.mem_coe.2 (hS.mem_toFinset.2 hγ)
  rw [h1]
  calc ‖∑ γ ∈ hS.toFinset, χ (γ • g) • π γ⁻¹ v‖
      ≤ ∑ γ ∈ hS.toFinset, ‖χ (γ • g) • π γ⁻¹ v‖ := norm_sum_le _ _
    _ = (∑ γ ∈ hS.toFinset, χ (γ • g)) * ‖v‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hχ0 _), LinearIsometryEquiv.norm_map]
    _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) h2

/-- The vector of the induced representation that belongs to `v`. -/
noncomputable def start {μ : Measure G} [μ.IsHaarMeasure] (D : Domain μ Γ)
    (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (hχ : Continuous χ) (hχ0 : ∀ g, 0 ≤ χ g) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ g, ∑ᶠ γ : Γ, χ (γ • g) ≤ 1)
    (hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite)
    (v : E) : Ind D π :=
  ⟨fun g => ∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v, mem_equivariant.2 ⟨continuous_start hχ hχc hfin π v,
    ⟨‖v‖, norm_start_le hχ0 hχc hχ1 hfin π v⟩, start_smul χ π v⟩⟩

end Start

/-! ### The theorem -/

universe u v

/-- **Property (T) goes down to a lattice.** Let `G` be a Hausdorff, locally compact, second
countable, unimodular group, and `Γ` a lattice in `G`, that is, a discrete subgroup of finite
covolume. The premise `h` is property (T) of `G`: for the compact set `K` and the constant `C`, and
for every strongly continuous representation of `G` by isometries of a real Hilbert space, a vector
that is moved by at most `s` by the elements of `K` has a fixed vector at distance at most `C s`.
Then `Γ` has property (T). -/
theorem hasKazhdanPropertyT_of_isLattice
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Γ : Subgroup G}
    (hΓ : Couplings.IsLattice μ Γ) {K : Set G} {C : ℝ} (hK : IsCompact K) (hC : 0 ≤ C)
    (h : ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
      0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u) :
    HasKazhdanPropertyT.{u, v} Γ := by
  classical
  haveI : Countable Γ := Couplings.countable_of_discrete hΓ.discrete
  have hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite :=
    fun L L' hL hL' => finite_translates hΓ.discrete hL hL'
  obtain ⟨D₀, hD, hDf, hDu⟩ := Couplings.exists_left_domain (μ := μ) (ι := Γ.subtype)
    Γ.subtype_injective (by rw [Subgroup.range_subtype]; exact hΓ)
  obtain ⟨D⟩ : Nonempty (Domain μ Γ) := ⟨⟨D₀, hD, hDf, hDu⟩⟩
  obtain ⟨V, hVe⟩ : ∃ V, V = μ.real D.carrier := ⟨_, rfl⟩
  have hV : 0 < V := by
    rw [hVe]
    exact D.measureReal_pos
  -- how little the vector has to be moved, and how much of the domain is covered
  obtain ⟨ε, he⟩ : ∃ ε : ℝ, ε = 1 / (4 * C + 2) := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [he]
    positivity
  have hεC : ε * (4 * C + 2) = 1 := by
    rw [he]
    exact one_div_mul_cancel (by positivity)
  have hε1 : ε ≤ 1 := by nlinarith [mul_nonneg hC hε.le]
  obtain ⟨A, hA⟩ := exists_core D (δ := ε ^ 2 * V / 2) (by positivity)
  obtain ⟨a, hae⟩ : ∃ a, a = μ.real A.carrier := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [hae]
    exact A.pos
  have haV : V ≤ 2 * a := by
    have h1 : μ.real (D.carrier \ A.carrier) = V - a := by
      rw [hVe, hae]
      exact measureReal_sdiff A.subset A.measurableSet D.measure_ne_top
    rw [h1] at hA
    have h2 : ε ^ 2 * V ≤ 1 * V := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε1) hV.le
    linarith
  have haa : √a * √a = a := Real.mul_self_sqrt ha.le
  obtain ⟨χ, hχ, hχ0, hχc, hχ1, hχA⟩ := exists_cutoff hfin A.isCompact_closure
  -- the finitely many elements that occur in the sums near `A`
  have hS := hfin (closure A.carrier ∪ closure A.carrier * K) (tsupport χ)
    (A.isCompact_closure.union (A.isCompact_closure.mul hK)) hχc
  refine ⟨hS.toFinset.image fun γ => γ⁻¹, ε, hε, fun E _ _ _ π v hv hQ => ?_⟩
  let Φ : Ind D π := start D π hχ hχ0 hχc hχ1 hfin v
  have near : ∀ g ∈ closure A.carrier ∪ closure A.carrier * K, (∃ γ : Γ, γ • g ∈ A.carrier) →
      ‖Φ.fn g - v‖ ≤ ε := by
    rintro g hg ⟨δ, hδ⟩
    exact norm_finsum_sub_le hχ0 π v g (hχA δ g (subset_closure hδ)) hS
      (fun γ hγ => ⟨g, hg, subset_tsupport χ hγ⟩) fun γ hγ =>
        (hQ γ⁻¹ (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 hγ))).le
  have small : ∀ g, ‖Φ.fn g‖ ≤ 1 := fun g =>
    (norm_start_le hχ0 hχc hχ1 hfin π v g).trans hv.le
  -- the vector to start from is moved little on `K`
  obtain ⟨β, hβm, hβ0, hβ1, hβA, hβI⟩ := A.exists_tail
  have move : ∀ k ∈ K, ‖shiftRep D π k Φ - Φ‖ ≤ 4 * ε * √a := by
    intro k hk
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_shiftRep_sub_self_sq, mul_pow, Real.sq_sqrt ha.le]
    have hb : ∀ l : G, Integrable (fun g => β (g * l)) (μ.restrict D.carrier) := fun l =>
      Integrable.of_bound (hβm.comp (continuous_mul_const l).measurable).aestronglyMeasurable 1
        (ae_of_all _ fun g => by
          rw [Real.norm_of_nonneg (hβ0 _)]
          exact hβ1 _)
    have hb1 : Integrable β (μ.restrict D.carrier) := by
      have h1 := hb 1
      simp only [mul_one] at h1
      exact h1
    have hI1 : ∫ g in D.carrier, β g ∂μ = μ.real (D.carrier \ A.carrier) := by
      have h1 := hβI 1
      simp only [mul_one] at h1
      exact h1
    have i3 : Integrable (fun g => 4 * β g + 4 * β (g * k)) (μ.restrict D.carrier) :=
      (hb1.const_mul 4).add ((hb k).const_mul 4)
    have h1 : ∀ g ∈ D.carrier, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ≤
        (2 * ε) ^ 2 + (4 * β g + 4 * β (g * k)) := by
      intro g hg
      have h4 : ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ≤ (1 + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (small _) (small _))) 2
      have p1 := hβ0 g
      have p2 := hβ0 (g * k)
      have p3 := sq_nonneg (2 * ε)
      rcases hβA g with h2 | ⟨γ, hγ⟩
      · rw [h2]
        linarith
      rcases hβA (g * k) with h3 | h3
      · rw [h3]
        linarith
      have hgA := A.mem_of_smul_mem hg hγ
      have h5 := near g (Or.inl (subset_closure hgA)) ⟨γ, hγ⟩
      have h6 := near (g * k) (Or.inr (Set.mul_mem_mul (subset_closure hgA) hk)) h3
      have e : Φ.fn (g * k) - Φ.fn g = (Φ.fn (g * k) - v) - (Φ.fn g - v) := by abel
      have h7 : ‖Φ.fn (g * k) - Φ.fn g‖ ≤ 2 * ε := by
        rw [e]
        exact (norm_sub_le _ _).trans (by linarith)
      have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
      linarith
    have h6 : ∫ g in D.carrier, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ ≤
        ∫ g in D.carrier, ((2 * ε) ^ 2 + (4 * β g + 4 * β (g * k))) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _) ((integrable_const _).add i3)
        (ae_restrict_of_forall_mem D.measurableSet h1)
    rw [integral_add (integrable_const _) i3, integral_const,
      integral_add (hb1.const_mul 4) ((hb k).const_mul 4), integral_const_mul, integral_const_mul,
      hI1, hβI k, measureReal_restrict_apply_univ, ← hVe, smul_eq_mul] at h6
    have h8 : ε ^ 2 * V ≤ ε ^ 2 * (2 * a) := mul_le_mul_of_nonneg_left haV (sq_nonneg ε)
    refine h6.trans ?_
    linarith
  obtain ⟨u, hu1, hu2⟩ := h (Completion (Ind D π)) (completionRep (shiftRep D π))
    (continuous_completionRep _ continuous_shiftRep) (Φ : Completion (Ind D π)) (4 * ε * √a)
    (by positivity) fun k hk => by
      rw [completionRep_coe, ← Completion.coe_sub, Completion.norm_coe]
      exact move k hk
  refine ⟨meanExt A π u, fun h0 => ?_, meanExt_fixed hu2⟩
  -- the mean of the fixed vector is close to `a • v`
  have a1 : ‖meanExt A π u - mean π A Φ‖ ≤ √a * (C * (4 * ε * √a)) := by
    rw [← meanExt_coe, ← map_sub]
    refine (norm_meanExt_le _).trans ?_
    rw [← hae]
    exact mul_le_mul_of_nonneg_left hu1 (Real.sqrt_nonneg _)
  have a2 : ‖mean π A Φ - a • v‖ ≤ ε * a := by
    have i1 : Integrable Φ.fn (μ.restrict A.carrier) := A.integrable Φ.continuous
    have hau : (μ.restrict A.carrier).real Set.univ = a := by
      rw [measureReal_restrict_apply_univ, hae]
    have e : mean π A Φ - a • v = ∫ g in A.carrier, (Φ.fn g - v) ∂μ := by
      rw [integral_sub i1 (integrable_const _), integral_const, hau]
      rfl
    have b := norm_integral_le_of_norm_le_const (μ := μ.restrict A.carrier)
      (f := fun g => Φ.fn g - v) (ae_restrict_of_forall_mem A.measurableSet fun g hg =>
        near g (Or.inl (subset_closure hg)) ⟨1, by rwa [one_smul]⟩)
    rw [hau] at b
    rw [e]
    exact b
  have a3 : ‖a • v‖ = a := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ha.le]
  rw [h0, zero_sub, norm_neg] at a1
  have a4 : a ≤ ‖mean π A Φ - a • v‖ + ‖mean π A Φ‖ := by
    calc a = ‖a • v‖ := a3.symm
      _ = ‖mean π A Φ - (mean π A Φ - a • v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖mean π A Φ‖ + ‖mean π A Φ - a • v‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have a5 : √a * (C * (4 * ε * √a)) = 4 * C * ε * a := by
    calc √a * (C * (4 * ε * √a)) = 4 * C * ε * (√a * √a) := by ring
      _ = _ := by rw [haa]
  have a6 : ε * (4 * C + 1) = 1 - ε := by linarith
  have a7 : a ≤ a * (1 - ε) := by
    calc a ≤ ε * a + 4 * C * ε * a := by linarith
      _ = a * (ε * (4 * C + 1)) := by ring
      _ = _ := by rw [a6]
  have a8 : 0 < a * ε := mul_pos ha hε
  linarith

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
