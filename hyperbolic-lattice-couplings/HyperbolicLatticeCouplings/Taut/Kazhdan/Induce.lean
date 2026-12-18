/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Kazhdan.Kazhdan
public import HyperbolicLatticeCouplings.Taut.Kazhdan.InduceSpace
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.Monoid

/-!
# Property (T) goes down to a cocompact lattice

Let `G` be a locally compact group in which every vector that is moved by at most `s` on a compact
set `K` lies within `C s` of a fixed vector, for every orthogonal representation.  Then a discrete
subgroup `Γ` with a fundamental domain of compact closure has Kazhdan's property (T)
(`hasKazhdanPropertyT_of_exists_fixed`).

Let `v` be a unit vector of a representation `π` of `Γ` that is moved little by finitely many
elements. With a cut-off function `χ`, whose translates by `Γ` add up to one, the function `g ↦ ∑
γ, χ (γ g) • π γ⁻¹ v` is a vector of the induced representation (`start`).  Near the fundamental
domain it is close to `v`, so it is moved little on `K`, and there is a fixed vector `u` of the
completed representation close to it.  The mean over the fundamental domain extends to the
completion, the mean of `u` is fixed by `Γ` (`meanExt_fixed`), and it is not zero, because it is
close to a multiple of `v`.

This is the usual way to induce a representation, due to D. A. Kazhdan.  The functions are
continuous, so no measurable choice is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Filter Topology UniformSpace
open HyperbolicLatticeCouplings.Lib.KirchbergCompletion (completionRep completionRep_coe)
open scoped RealInnerProductSpace Pointwise

namespace HyperbolicLatticeCouplings.Lib.Taut.Kazhdan

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {Γ : Subgroup G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The mean on the completion -/

section Mean

variable (μ : Measure G) [μ.IsHaarMeasure] (D : Domain Γ) (π : Γ →* (E ≃ₗᵢ[ℝ] E))

/-- The mean over the fundamental domain, extended to the completion. -/
noncomputable def meanExt : Completion (Ind μ D π) →L[ℝ] E :=
  (mean μ D π).extend Completion.toComplL

variable {μ D π}

theorem meanExt_coe (Φ : Ind μ D π) : meanExt μ D π (Φ : Completion (Ind μ D π)) = mean μ D π Φ :=
  ContinuousLinearMap.extend_eq (f := mean μ D π) (e := Completion.toComplL)
    Completion.denseRange_coe (Completion.isUniformInducing_coe _) Φ

theorem norm_meanExt_le (x : Completion (Ind μ D π)) :
    ‖meanExt μ D π x‖ ≤ √(μ.real D.carrier) * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (meanExt μ D π).continuous)
      (continuous_const.mul continuous_norm)
  | ih Φ =>
    rw [meanExt_coe, Completion.norm_coe]
    exact norm_setIntegral_fn_le Φ

variable [Countable Γ] [μ.IsMulRightInvariant]

/-- The mean of a vector that is fixed by `G` is fixed by `Γ`. -/
theorem meanExt_fixed {u : Completion (Ind μ D π)}
    (hu : ∀ k, completionRep (shiftRep μ D π) k u = u) (γ : Γ) :
    π γ (meanExt μ D π u) = meanExt μ D π u := by
  obtain ⟨q, hq⟩ : ∃ q, q = μ.real ((closure D.carrier)⁻¹ * ({(γ : G)} * closure D.carrier)) :=
    ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact measureReal_nonneg
  obtain ⟨V, hV⟩ : ∃ V, V = √(μ.real D.carrier) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Real.sqrt_nonneg _
  have key : ∀ ε : ℝ, 0 < ε →
      ‖π γ (meanExt μ D π u) - meanExt μ D π u‖ ≤ ε * (2 * V + 2 * √q) := by
    intro ε hε
    obtain ⟨Φ, hΦ⟩ := (Completion.denseRange_coe (α := Ind μ D π)).exists_dist_lt u hε
    rw [dist_eq_norm] at hΦ
    have h1 : ∀ k, ‖shiftRep μ D π k Φ - Φ‖ ≤ 2 * ε := by
      intro k
      have e : ((shiftRep μ D π k Φ - Φ : Ind μ D π) : Completion (Ind μ D π)) =
          completionRep (shiftRep μ D π) k ((Φ : Completion (Ind μ D π)) - u) +
            (u - (Φ : Completion (Ind μ D π))) := by
        rw [Completion.coe_sub, map_sub, hu k, completionRep_coe]
        abel
      rw [← Completion.norm_coe, e]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev (Φ : Completion (Ind μ D π)) u]
      linarith
    have h2 : ‖π γ (mean μ D π Φ) - mean μ D π Φ‖ ≤ √q * (2 * ε) := by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two hε.le))).1 ?_
      rw [mul_pow, Real.sq_sqrt hq0, hq]
      exact norm_mean_sub_sq_le γ Φ h1
    have h3 : ‖meanExt μ D π u - mean μ D π Φ‖ ≤ V * ε := by
      rw [← meanExt_coe, ← map_sub, hV]
      exact (norm_meanExt_le _).trans (mul_le_mul_of_nonneg_left hΦ.le (Real.sqrt_nonneg _))
    have e : π γ (meanExt μ D π u) - meanExt μ D π u =
        π γ (meanExt μ D π u - mean μ D π Φ) + (π γ (mean μ D π Φ) - mean μ D π Φ) +
          (mean μ D π Φ - meanExt μ D π u) := by
      rw [map_sub]
      abel
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev (mean μ D π Φ)]
    linarith
  by_contra hne
  have ha : 0 < ‖π γ (meanExt μ D π u) - meanExt μ D π u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hC : 0 < 2 * V + 2 * √q + 1 := by
    have := Real.sqrt_nonneg q
    linarith
  have h := key _ (div_pos ha hC)
  rw [div_mul_eq_mul_div, le_div_iff₀ hC] at h
  linarith

end Mean

/-! ### The vector to start from -/

section Start

variable {χ : G → ℝ}

/-- A sum of translates with weights `χ (γ g)` is close to `v` if all terms that occur are. -/
theorem norm_finsum_sub_le (hχ0 : ∀ g, 0 ≤ χ g) (hχ1 : ∀ g, ∑ᶠ γ : Γ, χ (γ • g) = 1)
    (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (v : E) {ε : ℝ} (g : G) {S : Set Γ} (hS : S.Finite)
    (hg : ∀ γ : Γ, χ (γ • g) ≠ 0 → γ ∈ S) (hv : ∀ γ ∈ S, ‖π γ⁻¹ v - v‖ ≤ ε) :
    ‖∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v - v‖ ≤ ε := by
  have h1 : ∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v = ∑ γ ∈ hS.toFinset, χ (γ • g) • π γ⁻¹ v :=
    finsum_eq_sum_of_support_subset _ fun γ hγ =>
      Finset.mem_coe.2 (hS.mem_toFinset.2 (hg γ
        (left_ne_zero_of_smul (show χ (γ • g) • π γ⁻¹ v ≠ 0 from hγ))))
  have h2 : ∑ γ ∈ hS.toFinset, χ (γ • g) = 1 := by
    rw [← hχ1 g]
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

/-- The vector of the induced representation that belongs to `v`. -/
noncomputable def start (μ : Measure G) [μ.IsHaarMeasure] (D : Domain Γ) (π : Γ →* (E ≃ₗᵢ[ℝ] E))
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite)
    (v : E) : Ind μ D π :=
  ⟨fun g => ∑ᶠ γ : Γ, χ (γ • g) • π γ⁻¹ v,
    mem_equivariant.2 ⟨continuous_start hχ hχc hfin π v, start_smul χ π v⟩⟩

end Start

/-! ### The theorem -/

/-- **Property (T) goes down to a cocompact lattice.** The following are premises: a Haar measure
`μ` that is also invariant from the right, the finiteness `hfin`, the fundamental domain `D` and
the cut-off function `χ`. For the torsion-free cocompact lattices in `Sp(n,1)` they are supplied by
`exists_latticeData`. The premise `h` is property (T) of `G`, in the form of `exists_fixed`. -/
theorem hasKazhdanPropertyT_of_exists_fixed
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ]
    (hfin : ∀ L L' : Set G, IsCompact L → IsCompact L' → {γ : Γ | ∃ g ∈ L, γ • g ∈ L'}.Finite)
    {D : Set G} (hD : MeasurableSet D) (hDc : IsCompact (closure D))
    (hDu : ∀ g : G, ∃! γ : Γ, γ • g ∈ D)
    {χ : G → ℝ} (hχ : Continuous χ) (hχ0 : ∀ g, 0 ≤ χ g) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ g, ∑ᶠ γ : Γ, χ (γ • g) = 1)
    {K : Set G} {C : ℝ} (hK : IsCompact K) (hC : 0 ≤ C)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (_ : ∀ v, Continuous fun g => ρ g v) (v : H) (s : ℝ),
      0 ≤ s → (∀ g ∈ K, ‖ρ g v - v‖ ≤ s) → ∃ u : H, ‖u - v‖ ≤ C * s ∧ ∀ g, ρ g u = u) :
    HasKazhdanPropertyT.{0, 0} Γ := by
  classical
  -- the finitely many elements that occur in the sums near the fundamental domain
  have hS := hfin (closure D ∪ closure D * K) (tsupport χ) (hDc.union (hDc.mul hK)) hχc
  have hε : (0 : ℝ) < 1 / (2 * C + 2) := by positivity
  have hεC : 1 / (2 * C + 2) * (2 * C + 2) = 1 := one_div_mul_cancel (by positivity)
  obtain ⟨ε, he⟩ : ∃ ε : ℝ, ε = 1 / (2 * C + 2) := ⟨_, rfl⟩
  rw [← he] at hε hεC
  refine ⟨hS.toFinset.image fun γ => γ⁻¹, ε, hε, fun E _ _ _ π v hv hQ => ?_⟩
  let D' : Domain Γ := ⟨D, hD, hDc, hDu⟩
  let Φ : Ind μ D' π := start μ D' π hχ hχc hfin v
  have near : ∀ g ∈ closure D ∪ closure D * K, ‖Φ.fn g - v‖ ≤ ε := fun g hg =>
    norm_finsum_sub_le hχ0 hχ1 π v g hS (fun γ hγ => ⟨g, hg, subset_tsupport χ hγ⟩) fun γ hγ =>
      (hQ γ⁻¹ (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 hγ))).le
  have hV : 0 < μ.real D := D'.measureReal_pos μ
  have hVu : (μ.restrict D).real Set.univ = μ.real D := measureReal_restrict_apply_univ D
  haveI : IsFiniteMeasure (μ.restrict D) := D'.isFiniteMeasure μ
  obtain ⟨V, hVe⟩ : ∃ V, V = μ.real D := ⟨_, rfl⟩
  rw [← hVe] at hV hVu
  have hVV : √V * √V = V := Real.mul_self_sqrt hV.le
  -- the vector to start from is moved little on `K`
  have move : ∀ k ∈ K, ‖shiftRep μ D' π k Φ - Φ‖ ≤ 2 * ε * √V := by
    intro k hk
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_shiftRep_sub_self_sq, mul_pow, Real.sq_sqrt hV.le]
    have h1 : ∀ g ∈ D, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ≤ (2 * ε) ^ 2 := by
      intro g hg
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h2 := near g (Or.inl (subset_closure hg))
      have h3 := near (g * k) (Or.inr (Set.mul_mem_mul (subset_closure hg) hk))
      have e : Φ.fn (g * k) - Φ.fn g = (Φ.fn (g * k) - v) - (Φ.fn g - v) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have h4 : ∫ g in D, ‖Φ.fn (g * k) - Φ.fn g‖ ^ 2 ∂μ ≤ ∫ _ in D, (2 * ε) ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun g => sq_nonneg _) (integrable_const _)
        (ae_restrict_of_forall_mem hD h1)
    rw [integral_const, hVu, smul_eq_mul, mul_comm V] at h4
    exact h4
  obtain ⟨u, hu1, hu2⟩ := h (Completion (Ind μ D' π)) (completionRep (shiftRep μ D' π))
    (continuous_completionRep _ continuous_shiftRep) (Φ : Completion (Ind μ D' π)) (2 * ε * √V)
    (by positivity) fun k hk => by
      rw [completionRep_coe, ← Completion.coe_sub, Completion.norm_coe]
      exact move k hk
  refine ⟨meanExt μ D' π u, fun h0 => ?_, meanExt_fixed hu2⟩
  -- the mean of the fixed vector is close to `V • v`
  have a1 : ‖meanExt μ D' π u - mean μ D' π Φ‖ ≤ √V * (C * (2 * ε * √V)) := by
    rw [← meanExt_coe, ← map_sub]
    refine (norm_meanExt_le _).trans ?_
    change √(μ.real D) * _ ≤ _
    rw [← hVe]
    exact mul_le_mul_of_nonneg_left hu1 (Real.sqrt_nonneg _)
  have a2 : ‖mean μ D' π Φ - V • v‖ ≤ ε * V := by
    have i1 : Integrable Φ.fn (μ.restrict D) := D'.integrable μ Φ.continuous
    have e : mean μ D' π Φ - V • v = ∫ g in D, (Φ.fn g - v) ∂μ := by
      rw [integral_sub i1 (integrable_const _), integral_const, hVu]
      rfl
    have b := norm_integral_le_of_norm_le_const (μ := μ.restrict D) (f := fun g => Φ.fn g - v)
      (ae_restrict_of_forall_mem hD fun g hg => near g (Or.inl (subset_closure hg)))
    rw [hVu] at b
    rw [e]
    exact b
  have a3 : ‖V • v‖ = V := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hV.le]
  rw [h0, zero_sub, norm_neg] at a1
  have a4 : V ≤ ‖mean μ D' π Φ - V • v‖ + ‖mean μ D' π Φ‖ := by
    calc V = ‖V • v‖ := a3.symm
      _ = ‖mean μ D' π Φ - (mean μ D' π Φ - V • v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖mean μ D' π Φ‖ + ‖mean μ D' π Φ - V • v‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have a5 : √V * (C * (2 * ε * √V)) = 2 * C * ε * V := by
    calc √V * (C * (2 * ε * √V)) = 2 * C * ε * (√V * √V) := by ring
      _ = _ := by rw [hVV]
  have a6 : ε * (2 * C + 1) = 1 - ε := by linarith
  have a7 : V ≤ V * (1 - ε) := by
    calc V ≤ ε * V + 2 * C * ε * V := by linarith
      _ = V * (ε * (2 * C + 1)) := by ring
      _ = _ := by rw [a6]
  have a8 : 0 < V * ε := mul_pos hV hε
  linarith

end HyperbolicLatticeCouplings.Lib.Taut.Kazhdan
