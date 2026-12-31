/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Dim

/-!
# The projection onto the closed span of countably many measurable vector fields
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The closed span of a family. -/
def cspan {Λ : Type*} (u : Λ → E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range u)).topologicalClosure

instance {Λ : Type*} (u : Λ → E) : CompleteSpace (cspan u) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem mem_cspan {Λ : Type*} (u : Λ → E) (j : Λ) : u j ∈ cspan u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)

theorem measurable_starProjection_cspan {Ω Λ : Type*} [MeasurableSpace Ω] [Countable Λ]
    (u : Ω → Λ → E) (hu : ∀ j, StronglyMeasurable fun ω => u ω j) :
    MeasOp fun ω => (cspan (u ω)).starProjection := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Λ
  set δ : Λ → ℝ := fun j => (1 / 2) ^ enc j / 2 with hδ
  have δ0 : ∀ j, 0 < δ j := fun j => by simp only [hδ]; positivity
  have δs : Summable δ := (summable_geometric_two.comp_injective henc).div_const 2
  have δ1 : ∑' j, δ j ≤ 1 := by
    simp only [hδ]
    rw [tsum_div_const]
    have h : ∑' j, (1 / 2 : ℝ) ^ enc j ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
      tsum_comp_le_tsum_of_inj summable_geometric_two (fun _ => by positivity) henc
    rw [tsum_geometric_two] at h
    linarith
  set w : Ω → Λ → E := fun ω j => ((1 + ‖u ω j‖)⁻¹ : ℂ) • u ω j with hw
  have wm : ∀ j, StronglyMeasurable fun ω => w ω j := by
    intro j
    have h1 : Measurable fun ω => ((1 + ‖u ω j‖)⁻¹ : ℂ) :=
      (measurable_const.add (Complex.measurable_ofReal.comp (hu j).norm.measurable)).inv
    exact h1.stronglyMeasurable.smul (hu j)
  have w1 : ∀ ω j, ‖w ω j‖ ≤ 1 := by
    intro ω j
    have e : ‖((1 + ‖u ω j‖)⁻¹ : ℂ)‖ = (1 + ‖u ω j‖)⁻¹ := by
      have h : (1 : ℂ) + (‖u ω j‖ : ℂ) = ((1 + ‖u ω j‖ : ℝ) : ℂ) := by push_cast; ring
      rw [h, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [hw]
    rw [norm_smul, e, inv_mul_eq_div, div_le_one (by positivity)]
    linarith
  set op : Ω → Λ → E →L[ℂ] E := fun ω j => (δ j : ℂ) • (innerSL ℂ (w ω j)).smulRight (w ω j)
    with hop
  have opv : ∀ ω j v, op ω j v = (δ j : ℂ) • (⟪w ω j, v⟫_ℂ • w ω j) := fun ω j v => rfl
  have opn : ∀ ω j, ‖op ω j‖ ≤ δ j := by
    intro ω j
    refine opNorm_le_bound _ (δ0 j).le fun v => ?_
    rw [opv, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (δ0 j).le]
    refine mul_le_mul_of_nonneg_left ?_ (δ0 j).le
    refine (mul_le_mul (norm_inner_le_norm _ _) (w1 ω j) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (w1 ω j)
  have ops : ∀ ω, Summable (op ω) := fun ω => Summable.of_norm_bounded δs (opn ω)
  set A : Ω → E →L[ℂ] E := fun ω => ∑' j, op ω j with hA
  have Av : ∀ ω v, HasSum (fun j => op ω j v) (A ω v) := fun ω v =>
    (ops ω).hasSum.mapL (ContinuousLinearMap.apply ℂ E v)
  have Ain : ∀ ω v, HasSum (fun j => ((δ j * ‖⟪w ω j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪v, A ω v⟫_ℂ := by
    intro ω v
    refine ((Av ω v).mapL (innerSL ℂ v)).congr_fun fun j => ?_
    rw [innerSL_apply_apply, opv, inner_smul_right, inner_smul_right,
      ← inner_conj_symm v (w ω j), RCLike.mul_conj]
    push_cast
    rfl
  have Asa : ∀ ω (a b : E), ⟪A ω a, b⟫_ℂ = ⟪a, A ω b⟫_ℂ := by
    intro ω a b
    have h1 := (Av ω a).mapL (innerSLFlip ℂ b)
    have h2 := (Av ω b).mapL (innerSL ℂ a)
    refine h1.unique (h2.congr_fun fun j => ?_)
    rw [innerSLFlip_apply_apply, innerSL_apply_apply, opv, opv, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_conj_symm, Complex.conj_ofReal]
    ring
  have A0 : ∀ ω, 0 ≤ A ω := by
    intro ω
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨isSelfAdjoint_iff_isSymmetric.2 (Asa ω), fun v => ?_⟩
    rw [reApplyInnerSelf_apply, Asa]
    rw [← (Ain ω v).tsum_eq, ← Complex.ofReal_tsum]
    exact tsum_nonneg fun j => mul_nonneg (δ0 j).le (sq_nonneg _)
  have A1 : ∀ ω, ‖A ω‖ ≤ 1 := fun ω =>
    (tsum_of_norm_bounded δs.hasSum (opn ω)).trans δ1
  have Ar : ∀ ω v, A ω v ∈ cspan (u ω) := by
    intro ω v
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (Av ω v)
      (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [opv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (mem_cspan (u ω) j)))
  have Ad : ∀ ω, cspan (u ω) ≤ (LinearMap.range (A ω : E →ₗ[ℂ] E)).topologicalClosure := by
    intro ω
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨j, rfl⟩
    haveI : CompleteSpace (LinearMap.range (A ω : E →ₗ[ℂ] E)).topologicalClosure :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    rw [SetLike.mem_coe,
      ← (LinearMap.range (A ω : E →ₗ[ℂ] E)).topologicalClosure.orthogonal_orthogonal,
      Submodule.mem_orthogonal]
    intro v hv
    have h0 : ⟪v, A ω v⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self (A ω : E →ₗ[ℂ] E) v)) hv
    have h1 := Ain ω v
    rw [h0] at h1
    have h2 : HasSum (fun j => δ j * ‖⟪w ω j, v⟫_ℂ‖ ^ 2) 0 := by
      rw [← Complex.hasSum_ofReal, Complex.ofReal_zero]
      exact h1
    have h3 : δ j * ‖⟪w ω j, v⟫_ℂ‖ ^ 2 = 0 := by
      have := (hasSum_zero_iff_of_nonneg fun j => mul_nonneg (δ0 j).le (sq_nonneg _)).1 h2
      exact congrFun this j
    have h4 : ⟪w ω j, v⟫_ℂ = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (δ0 j).ne'
      · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)
    have h5 : ⟪((1 + ‖u ω j‖)⁻¹ : ℂ) • u ω j, v⟫_ℂ = 0 := h4
    rw [inner_smul_left] at h5
    have h6 : ((1 + ‖u ω j‖)⁻¹ : ℂ) ≠ 0 := by
      refine inv_ne_zero ?_
      have h : (1 : ℂ) + (‖u ω j‖ : ℂ) = ((1 + ‖u ω j‖ : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.ofReal_ne_zero]
      positivity
    have h7 := (mul_eq_zero.1 h5).resolve_left ((map_ne_zero _).2 h6)
    rw [← inner_conj_symm, h7, map_zero]
  have Am : MeasOp A := by
    intro v
    refine stronglyMeasurable_of_tendsto (u := (atTop : Filter (Finset Λ)))
      (f := fun s ω => ∑ j ∈ s, op ω j v) (fun s => ?_)
      (tendsto_pi_nhds.2 fun ω => Av ω v)
    refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
    simp only [opv]
    exact (((wm j).inner stronglyMeasurable_const).smul (wm j)).const_smul _
  intro v
  have hm : ∀ k : ℕ, StronglyMeasurable fun ω => v - ((1 - A ω) ^ k) v := by
    intro k
    have h1 : MeasOp fun ω => 1 - A ω := fun x => by
      simp only [_root_.sub_apply, one_apply_eq_self]
      exact stronglyMeasurable_const.sub (Am x)
    exact stronglyMeasurable_const.sub (h1.pow k v)
  exact stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.2 fun ω =>
    tendsto_one_sub_pow (A0 ω) (A1 ω) (cspan (u ω)) (Ar ω) (Ad ω) v)

end RankOneMERigidity.Lib.Pull
