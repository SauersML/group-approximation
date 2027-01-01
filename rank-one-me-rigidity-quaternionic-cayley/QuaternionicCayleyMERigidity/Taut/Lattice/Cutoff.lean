/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Separation.Regular

set_option autoImplicit false

/-!
# A smooth cut-off function whose translates sum to 1

Take a smooth function `ψ ≥ 0` with compact support that is positive on a compact set which meets
every orbit, and divide it by the sum of its translates. The sum is locally finite, because the
action is properly discontinuous.
-/

@[expose] public section

open scoped ContDiff
open Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {Γ H E : Type*} [Group Γ] [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H]
  [MulAction Γ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutoffOfUniform (Γ H E : Type*) [Group Γ] [TopologicalSpace H] [T2Space H]
    [LocallyCompactSpace H] [MulAction Γ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CutoffOfUniform Γ H E := by
  intro φ h hφ hsm
  choose a ha haφ using hsm
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨K, hK, hcov⟩ := h.cocompact
  obtain ⟨V, hVo, hKV, hVφ, hVc⟩ := exists_open_between_and_isCompact_closure
    (hK.image hφ.continuous) hφ.isOpen_range (Set.image_subset_range φ K)
  obtain ⟨ψ, hψV, hψs, hψr⟩ := hVo.exists_contDiff_support_eq (n := ⊤)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hψr ⟨x, rfl⟩).1
  have hψK : ∀ y ∈ K, 0 < ψ (φ y) := by
    intro y hy
    refine lt_of_le_of_ne (hψ0 _) (Ne.symm ?_)
    have h1 : φ y ∈ Function.support ψ := by
      rw [hψV]
      exact hKV ⟨y, hy, rfl⟩
    exact h1
  have hts : tsupport ψ = closure V := by rw [tsupport, hψV]
  -- the compact set of the points of `H` in the support
  have hC : IsCompact (φ ⁻¹' closure V) := (hφ.isInducing.isCompact_preimage_iff hVφ).2 hVc
  have hzero : ∀ y : H, y ∉ φ ⁻¹' closure V → ψ (φ y) = 0 := by
    intro y hy
    by_contra hne
    have h1 : φ y ∈ Function.support ψ := hne
    rw [hψV] at h1
    exact hy (subset_closure h1)
  have hfin : ∀ y : H, (Function.support fun g : Γ => ψ (φ (g • y))).Finite := by
    intro y
    refine (h.finite_inter {y} _ isCompact_singleton hC).subset fun g hg => ?_
    refine ⟨y, rfl, ?_⟩
    by_contra hne
    exact hg (hzero _ hne)
  -- the sum of the translates
  have hDpos : ∀ y : H, 0 < ∑ᶠ g : Γ, ψ (φ (g • y)) := by
    intro y
    obtain ⟨g, hg⟩ := hcov y
    rw [finsum_eq_sum_of_support_subset _ (s := (hfin y).toFinset) (by simp)]
    refine Finset.sum_pos' (fun g _ => hψ0 _) ⟨g, ?_, hψK _ hg⟩
    rw [Set.Finite.mem_toFinset]
    exact (hψK _ hg).ne'
  have hDφ : ∀ y : H, ∑ᶠ g : Γ, ψ (a g (φ y)) = ∑ᶠ g : Γ, ψ (φ (g • y)) := fun y =>
    finsum_congr fun g => by rw [haφ]
  have hDinv : ∀ (g : Γ) (y : H),
      ∑ᶠ g' : Γ, ψ (φ (g' • g • y)) = ∑ᶠ g' : Γ, ψ (φ (g' • y)) := by
    intro g y
    rw [← finsum_comp_equiv (Equiv.mulRight g) (f := fun g' : Γ => ψ (φ (g' • y)))]
    exact finsum_congr fun g' => by rw [Equiv.coe_mulRight, mul_smul]
  have hsub : (Function.support fun x => ψ x / ∑ᶠ g : Γ, ψ (a g x)) ⊆ Function.support ψ := by
    intro x hx hψx
    refine hx ?_
    change ψ x / _ = 0
    rw [hψx, zero_div]
  have hχφ : ∀ (y : H) (g : Γ), ψ (φ (g • y)) / ∑ᶠ g' : Γ, ψ (a g' (φ (g • y))) =
      ψ (φ (g • y)) * (∑ᶠ g' : Γ, ψ (φ (g' • y)))⁻¹ := by
    intro y g
    rw [hDφ, hDinv, div_eq_mul_inv]
  refine ⟨fun x => ψ x / ∑ᶠ g : Γ, ψ (a g x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport ψ
    · rw [hts] at hx
      obtain ⟨y, rfl⟩ := hVφ hx
      obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds y
      have hT := h.finite_inter N _ hNc hC
      have hev : (fun x => ∑ᶠ g : Γ, ψ (a g x)) =ᶠ[𝓝 (φ y)]
          fun x => ∑ g ∈ hT.toFinset, ψ (a g x) := by
        have h1 : φ '' N ∈ 𝓝 (φ y) := hφ.isOpenMap.image_mem_nhds hN
        filter_upwards [h1]
        rintro _ ⟨z, hz, rfl⟩
        refine finsum_eq_sum_of_support_subset _ fun g hg => ?_
        rw [Set.Finite.coe_toFinset]
        refine ⟨z, hz, ?_⟩
        by_contra hne
        refine hg ?_
        change ψ (a g (φ z)) = 0
        rw [haφ]
        exact hzero _ hne
      have hD : ContDiffAt ℝ ∞ (fun x => ∑ᶠ g : Γ, ψ (a g x)) (φ y) := by
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        refine ContDiffAt.sum fun g _ => ?_
        exact hψs.contDiffAt.comp (φ y)
          ((ha g).contDiffAt (hφ.isOpen_range.mem_nhds (Set.mem_range_self y)))
      refine hψs.contDiffAt.div hD ?_
      rw [hDφ]
      exact (hDpos y).ne'
    · have hev : (fun x => ψ x / ∑ᶠ g : Γ, ψ (a g x)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have h1 : (tsupport ψ)ᶜ ∈ 𝓝 x := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
        filter_upwards [h1] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hc : HasCompactSupport ψ := by
      rw [HasCompactSupport, hts]
      exact hVc
    exact hc.mono hsub
  · refine (closure_mono hsub).trans ?_
    rw [hψV]
    exact hVφ
  · exact fun x => div_nonneg (hψ0 x) (finsum_nonneg fun g => hψ0 _)
  · intro y
    refine (hfin y).subset fun g hg hψg => hg ?_
    change ψ (φ (g • y)) / _ = 0
    have h1 : ψ (φ (g • y)) = 0 := hψg
    rw [h1, zero_div]
  · intro y
    calc ∑ᶠ g : Γ, ψ (φ (g • y)) / ∑ᶠ g' : Γ, ψ (a g' (φ (g • y)))
        = ∑ᶠ g : Γ, ψ (φ (g • y)) * (∑ᶠ g' : Γ, ψ (φ (g' • y)))⁻¹ := finsum_congr (hχφ y)
      _ = (∑ᶠ g : Γ, ψ (φ (g • y))) * (∑ᶠ g' : Γ, ψ (φ (g' • y)))⁻¹ := (finsum_mul _ _).symm
      _ = 1 := mul_inv_cancel₀ (hDpos y).ne'

end QuaternionicCayleyMERigidity.Lib.Taut
