/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.External.TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import QuaternionicCayleyMERigidity.Kazhdan.KazhdanOrthogonal
public import QuaternionicCayleyMERigidity.Kazhdan.KazhdanProjection
public import QuaternionicCayleyMERigidity.Kazhdan.KazhdanUniverse
public import QuaternionicCayleyMERigidity.Algebra.WordMetric
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Filter.CountableSeparatingOn

/-!
# The spectral gap of ergodic actions of a group with property (T)

Let `G` have property (T), and let `S` be a finite symmetric generating set. There is a constant `K`
such that for every ergodic probability measure preserving action and every bounded measurable
function `f`

  `∫ f ^ 2 ≤ K * ∑ s ∈ S, ∫ (f (s x) - f x) ^ 2 + (∫ f) ^ 2`

(`exists_gap`). This is the standard reformulation of property (T) for the representation on `L²`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

open QuaternionicCayleyMERigidity.Lib.WordMetric

universe u v w

section Koopman

variable {G : Type u} {X : Type w} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]

/-- The isometry `f ↦ f (g⁻¹ x)` of `L²`. -/
noncomputable def koopmanEquiv (g : G) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_smul g⁻¹ μ) (measurePreserving_smul g μ)
    (EventuallyEq.of_eq (funext fun x => inv_smul_smul g x))

theorem coeFn_koopmanEquiv (g : G) (f : Lp ℝ 2 μ) :
    (koopmanEquiv μ g f : X → ℝ) =ᵐ[μ] fun x => f (g⁻¹ • x) := by
  rw [koopmanEquiv, Lp.compMeasurePreservingₗᵢEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving f _

/-- The representation of `G` on `L²`. -/
noncomputable def koopman : G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) where
  toFun := koopmanEquiv μ
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro f
    refine Lp.ext ((coeFn_koopmanEquiv μ 1 f).trans (EventuallyEq.of_eq (funext fun x => ?_)))
    rw [inv_one, one_smul]
    rfl
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro f
    refine Lp.ext ((coeFn_koopmanEquiv μ (g * h) f).trans ?_)
    refine ((coeFn_koopmanEquiv μ g (koopmanEquiv μ h f)).trans ?_).symm
    refine ((measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_koopmanEquiv μ h f)).trans (EventuallyEq.of_eq (funext fun x => ?_))
    simp only [Function.comp_apply, mul_inv_rev, mul_smul]

theorem coeFn_koopman (g : G) (f : Lp ℝ 2 μ) :
    (koopman μ g f : X → ℝ) =ᵐ[μ] fun x => f (g⁻¹ • x) :=
  coeFn_koopmanEquiv μ g f

end Koopman

section Ergodic

variable {G : Type u} {X : Type w} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X}

omit [MeasurableConstSMul G X] in
/-- An invariant function of an ergodic action is constant. -/
theorem exists_ae_eq_const_of_invariant [ErgodicSMul G X μ] {f : X → ℝ} (hf : Measurable f)
    (hinv : ∀ g : G, (fun x => f (g • x)) =ᵐ[μ] f) : ∃ κ : ℝ, f =ᵐ[μ] Function.const X κ := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have h1 : EventuallyEmptyOrUniv (f ⁻¹' U) (ae μ) := by
    refine aeconst_of_forall_preimage_smul_ae_eq G (hf hU).nullMeasurableSet fun g => ?_
    refine eventuallyEqSet_iff.2 ((hinv g).mono fun x hx => ?_)
    simp only [Set.mem_preimage, hx]
  exact eventuallyEmptyOrUniv_iff.1 h1

end Ergodic

/-- **Spectral gap.** The constant depends on the group and the generating set only. -/
theorem exists_gap {G : Type u} [Group G] (hT : HasKazhdanPropertyT.{u, u} G) {S : Finset G}
    (hS : IsSymmetricGeneratingSet (S : Set G)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Type w) [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
      (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ] (f : X → ℝ) (C : ℝ),
      Measurable f → (∀ x, |f x| ≤ C) →
      ∫ x, f x ^ 2 ∂μ ≤ K * ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ + (∫ x, f x ∂μ) ^ 2 := by
  obtain ⟨ε, hε⟩ := KazhdanGenerators.exists_pair_on_generators hT.liftUniverse S
    (fun g hg => hS.inv_mem g hg) hS.closure_eq
  have hε0 : 0 < ε := hε.1
  refine ⟨(ε ^ 2)⁻¹, by positivity, ?_⟩
  intro X _ _ _ μ _ _ f C hf hC
  have hL : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all μ hC)
  have h1L : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  let ρ : G →* (Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) := koopman μ
  let v : Lp ℝ 2 μ := hL.toLp f
  let one : Lp ℝ 2 μ := h1L.toLp _
  have hv : (v : X → ℝ) =ᵐ[μ] f := hL.coeFn_toLp
  have hone : (one : X → ℝ) =ᵐ[μ] fun _ => 1 := h1L.coeFn_toLp
  let U := KazhdanOrthogonal.invariantSubmodule ρ
  haveI : CompleteSpace U :=
    (KazhdanProjection.isClosed_invariantSubmodule ρ).completeSpace_coe
  let p : Lp ℝ 2 μ := U.starProjection v
  let m : Lp ℝ 2 μ := v - p
  have hpU : p ∈ U := U.starProjection_apply_mem v
  have hmU : m ∈ Uᗮ := U.sub_starProjection_mem_orthogonal v
  have hvpm : v = p + m := by simp only [m]; abel
  -- the invariant part is constant
  have honeU : one ∈ U := by
    intro g
    refine Lp.ext ((coeFn_koopman μ g one).trans ?_)
    refine EventuallyEq.trans ?_ hone.symm
    exact (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae_eq_comp hone
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, (p : X → ℝ) =ᵐ[μ] Function.const X κ := by
    refine exists_ae_eq_const_of_invariant (G := G) (Lp.stronglyMeasurable p).measurable fun g => ?_
    have h1 := coeFn_koopman μ g⁻¹ p
    have h2 : koopman μ g⁻¹ p = p := hpU g⁻¹
    rw [h2, inv_inv] at h1
    exact h1.symm
  have hin : ∀ a b : Lp ℝ 2 μ, ⟪a, b⟫_ℝ = ∫ x, a x * b x ∂μ := by
    intro a b
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all μ fun x => ?_)
    simp [mul_comm]
  have h1v : ⟪one, v⟫_ℝ = ∫ x, f x ∂μ := by
    rw [hin]
    refine integral_congr_ae ?_
    filter_upwards [hv, hone] with x h1 h2
    rw [h1, h2, one_mul]
  have h1p : ⟪one, p⟫_ℝ = κ := by
    rw [hin]
    have h2 : ∫ x, one x * p x ∂μ = ∫ _, κ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hκ, hone] with x h1 h2
      rw [h1, h2, one_mul, Function.const_apply]
    rw [h2, integral_const, probReal_univ, one_smul]
  have h1m : ⟪one, m⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal honeU hmU
  have hmean : ∫ x, f x ∂μ = κ := by
    rw [← h1v, hvpm, inner_add_right, h1p, h1m, add_zero]
  have hpn : ‖p‖ ^ 2 = κ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin]
    have h2 : ∫ x, p x * p x ∂μ = ∫ _, κ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hκ] with x h1
      rw [h1, Function.const_apply, sq]
    rw [h2, integral_const, probReal_univ, one_smul]
  have hvn : ‖v‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, hin]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x h1
    rw [h1, sq]
  have hpy : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖m‖ ^ 2 := by
    rw [hvpm, norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal hpU hmU]
    ring
  -- the displacement
  have hdisp : ∀ q : G, ‖ρ q v - v‖ ^ 2 = ∫ x, (f (q⁻¹ • x) - f x) ^ 2 ∂μ := by
    intro q
    rw [← real_inner_self_eq_norm_sq, hin]
    refine integral_congr_ae ?_
    have h1 : (fun x => (v : X → ℝ) (q⁻¹ • x)) =ᵐ[μ] fun x => f (q⁻¹ • x) :=
      (measurePreserving_smul q⁻¹ μ).quasiMeasurePreserving.ae_eq_comp hv
    filter_upwards [hv, h1, coeFn_koopman μ q v, Lp.coeFn_sub (ρ q v) v] with x h2 h3 h4 h5
    have h6 : (ρ q v : X → ℝ) x = f (q⁻¹ • x) := h4.trans h3
    rw [h5, Pi.sub_apply, h6, h2, sq]
  have hsum0 : ∀ s ∈ S, 0 ≤ ∫ x, (f (s • x) - f x) ^ 2 ∂μ := fun s _ =>
    integral_nonneg fun x => sq_nonneg _
  have hm : ε ^ 2 * ‖m‖ ^ 2 ≤ ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ := by
    by_cases hm0 : m = 0
    · rw [hm0, norm_zero]
      have := Finset.sum_nonneg hsum0
      simpa using this
    · obtain ⟨q, hq, hmove⟩ :=
        KazhdanOrthogonal.exists_moved_mul_norm_of_mem_orthogonal hε ρ hmU hm0
      have hpfix : ρ q p = p := hpU q
      have h1 : ρ q m - m = ρ q v - v := by
        have h2 : ρ q v = ρ q p + ρ q m := by rw [← map_add, ← hvpm]
        rw [h2, hpfix]
        simp only [m]
        abel
      rw [h1] at hmove
      have h3 : (ε * ‖m‖) ^ 2 ≤ ‖ρ q v - v‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hε0.le (norm_nonneg m)) hmove 2
      rw [mul_pow, hdisp] at h3
      exact h3.trans (Finset.single_le_sum
        (f := fun s => ∫ x, (f (s • x) - f x) ^ 2 ∂μ) hsum0 (hS.inv_mem q hq))
  rw [← hvn, hpy, hpn, hmean]
  have h2 : ‖m‖ ^ 2 ≤ (ε ^ 2)⁻¹ * ∑ s ∈ S, ∫ x, (f (s • x) - f x) ^ 2 ∂μ := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hm
  linarith

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
