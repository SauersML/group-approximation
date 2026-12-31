/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Ell
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Dimensions of equivariant fields of subspaces

For a measurable equivariant field of contractions the dimension of the closure of the range,
summed over the base points, is at most the measure of the set where the columns do not vanish.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open ContinuousLinearMap Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise

section Range

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The closure of the range. -/
def crange (T : F →L[ℂ] E) : Submodule ℂ E :=
  (LinearMap.range (T : F →ₗ[ℂ] E)).topologicalClosure

instance (T : F →L[ℂ] E) : CompleteSpace (crange T) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem measurable_tsum_ennreal {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {f : ι → α → ℝ≥0∞} (h : ∀ i, Measurable (f i)) : Measurable fun x => ∑' i, f i x := by
  simp only [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun i _ => h i

theorem mem_crange (T : F →L[ℂ] E) (w : F) : T w ∈ crange T :=
  Submodule.le_topologicalClosure _ ⟨w, rfl⟩

theorem crange_le_comp_adjoint (T : F →L[ℂ] E) : crange T ≤ crange (T ∘L adjoint T) := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨w, rfl⟩
  rw [← (crange (T ∘L adjoint T)).orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro u hu
  have h1 : adjoint T u = 0 := by
    have h2 := Submodule.inner_left_of_mem_orthogonal
      (mem_crange (T ∘L adjoint T) u) hu
    rw [comp_apply] at h2
    rw [← inner_self_eq_zero (𝕜 := ℂ), adjoint_inner_left]
    exact h2
  change ⟪u, T w⟫_ℂ = 0
  rw [← adjoint_inner_left, h1, inner_zero_left]

theorem tendsto_norm_sq_Vk (T : F →L[ℂ] E) (h : ‖T‖ ≤ 1) (v : E) :
    Tendsto (fun k => ‖Vk T k v‖ ^ 2) atTop (𝓝 (‖(crange T).starProjection v‖ ^ 2)) := by
  have ht := tendsto_one_sub_pow (comp_adjoint_nonneg T) (norm_comp_adjoint_le T h) (crange T)
    (fun w => mem_crange T _) (crange_le_comp_adjoint T) v
  have e : ‖(crange T).starProjection v‖ ^ 2 =
      RCLike.re ⟪v, (crange T).starProjection v⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), (crange T).inner_starProjection_left_eq_right,
      (crange T).starProjection_eq_self_iff.2 ((crange T).starProjection_apply_mem v)]
  rw [e]
  simp only [norm_sq_Vk T h]
  exact (RCLike.continuous_re.tendsto _).comp (tendsto_const_nhds.inner ht)

end Range

section Transport

variable {G H Ω : Type*} [Group G] [Group H] [Countable G] [Countable H]
  [MeasurableSpace Ω] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]
  [MeasurableConstSMul G Ω] [MeasurableConstSMul H Ω]
  {μ : Measure Ω} [SMulInvariantMeasure G Ω μ] [SMulInvariantMeasure H Ω μ]
  {X Y : Set Ω} (hX : IsFundamentalDomain G X μ) (hY : IsFundamentalDomain H Y μ)

include hX hY in
/-- Mass transport: the columns are moved by `H`. -/
theorem transport_free {I J : Type*} (a : Ω → G × I → H × J → ℝ≥0∞)
    (ha : ∀ x y, Measurable fun ω => a ω x y)
    (hg : ∀ (g : G) ω x y, a (g • ω) (g * x.1, x.2) y = a ω x y)
    (hh : ∀ (h : H) ω x y, a (h • ω) x (h * y.1, y.2) = a ω x y)
    (s : Finset I) (t : Finset J) :
    ∑ i ∈ s, ∫⁻ ω in Y, ∑' h : H, ∑ j ∈ t, a ω (1, i) (h, j) ∂μ =
      ∑ j ∈ t, ∫⁻ ω in X, ∑' g : G, ∑ i ∈ s, a ω (g, i) (1, j) ∂μ := by
  have e1 : ∀ i, ∫⁻ ω in Y, ∑' h : H, ∑ j ∈ t, a ω (1, i) (h, j) ∂μ =
      ∑ j ∈ t, ∫⁻ ω, a ω (1, i) (1, j) ∂μ := by
    intro i
    have e : ∀ ω (h : H), ∑ j ∈ t, a ω (1, i) (h, j) = ∑ j ∈ t, a (h⁻¹ • ω) (1, i) (1, j) := by
      intro ω h
      refine sum_congr rfl fun j _ => ?_
      have := hh h⁻¹ ω (1, i) (h, j)
      rw [inv_mul_cancel] at this
      exact this.symm
    have e' : (fun ω => ∑' h : H, ∑ j ∈ t, a ω (1, i) (h, j)) =
        fun ω => ∑' h : H, ∑ j ∈ t, a (h⁻¹ • ω) (1, i) (1, j) :=
      funext fun ω => tsum_congr (e ω)
    rw [e']
    rw [lintegral_tsum (f := fun (h : H) ω => ∑ j ∈ t, a (h⁻¹ • ω) (1, i) (1, j)) fun h =>
      (show Measurable fun ω => ∑ j ∈ t, a (h⁻¹ • ω) (1, i) (1, j) from
        Finset.measurable_fun_sum _ fun j _ =>
          (ha _ _).comp (measurable_const_smul _)).aemeasurable,
      ← hY.lintegral_eq_tsum' (fun ω => ∑ j ∈ t, a ω (1, i) (1, j)),
      lintegral_finsetSum _ fun j _ => ha _ _]
  have e2 : ∀ j, ∫⁻ ω in X, ∑' g : G, ∑ i ∈ s, a ω (g, i) (1, j) ∂μ =
      ∑ i ∈ s, ∫⁻ ω, a ω (1, i) (1, j) ∂μ := by
    intro j
    have e : ∀ ω (g : G), ∑ i ∈ s, a ω (g, i) (1, j) = ∑ i ∈ s, a (g⁻¹ • ω) (1, i) (1, j) := by
      intro ω g
      refine sum_congr rfl fun i _ => ?_
      have := hg g⁻¹ ω (g, i) (1, j)
      rw [inv_mul_cancel] at this
      exact this.symm
    have e' : (fun ω => ∑' g : G, ∑ i ∈ s, a ω (g, i) (1, j)) =
        fun ω => ∑' g : G, ∑ i ∈ s, a (g⁻¹ • ω) (1, i) (1, j) :=
      funext fun ω => tsum_congr (e ω)
    rw [e']
    rw [lintegral_tsum (f := fun (g : G) ω => ∑ i ∈ s, a (g⁻¹ • ω) (1, i) (1, j)) fun g =>
      (show Measurable fun ω => ∑ i ∈ s, a (g⁻¹ • ω) (1, i) (1, j) from
        Finset.measurable_fun_sum _ fun i _ =>
          (ha _ _).comp (measurable_const_smul _)).aemeasurable,
      ← hX.lintegral_eq_tsum' (fun ω => ∑ i ∈ s, a ω (1, i) (1, j)),
      lintegral_finsetSum _ fun i _ => ha _ _]
  simp only [e1, e2]
  exact sum_comm

include hY in
/-- Mass transport: both indices are moved by `G`, the field is `H`-invariant. -/
theorem transport_diag {I J : Type*} (a : Ω → G × I → G × J → ℝ≥0∞)
    (ha : ∀ x y, Measurable fun ω => a ω x y)
    (hg : ∀ (g : G) ω x y, a (g • ω) (g * x.1, x.2) (g * y.1, y.2) = a ω x y)
    (hh : ∀ (h : H) ω x y, a (h • ω) x y = a ω x y)
    (s : Finset I) (t : Finset J) :
    ∑ i ∈ s, ∫⁻ ω in Y, ∑' g : G, ∑ j ∈ t, a ω (1, i) (g, j) ∂μ =
      ∑ j ∈ t, ∫⁻ ω in Y, ∑' g : G, ∑ i ∈ s, a ω (g, i) (1, j) ∂μ := by
  have move : ∀ (g : G) (i : I) (j : J), ∫⁻ ω in Y, a ω (1, i) (g, j) ∂μ =
      ∫⁻ ω in Y, a ω (g⁻¹, i) (1, j) ∂μ := by
    intro g i j
    have e : ∀ ω, a ω (1, i) (g, j) = a (g⁻¹ • ω) (g⁻¹, i) (1, j) := by
      intro ω
      have := hg g⁻¹ ω (1, i) (g, j)
      rw [inv_mul_cancel, mul_one] at this
      exact this.symm
    simp only [e]
    have hmp := measurePreserving_smul (μ := μ) g⁻¹
    rw [hmp.setLIntegral_comp_emb (measurableEmbedding_const_smul _)
      (fun ω => a ω (g⁻¹, i) (1, j)), Set.image_smul]
    exact (hY.smul_of_comm g⁻¹).setLIntegral_eq hY _ fun h ω => hh h ω _ _
  have m : ∀ (i : G × I) (j : G × J), AEMeasurable (fun ω => a ω i j) (μ.restrict Y) :=
    fun i j => (ha i j).aemeasurable
  calc ∑ i ∈ s, ∫⁻ ω in Y, ∑' g : G, ∑ j ∈ t, a ω (1, i) (g, j) ∂μ
      = ∑ i ∈ s, ∑' g : G, ∑ j ∈ t, ∫⁻ ω in Y, a ω (g⁻¹, i) (1, j) ∂μ := by
        refine sum_congr rfl fun i _ => ?_
        rw [lintegral_tsum fun g =>
          (Finset.measurable_fun_sum _ fun j _ => ha _ _).aemeasurable]
        refine tsum_congr fun g => ?_
        rw [lintegral_finsetSum' _ fun j _ => m _ _]
        exact sum_congr rfl fun j _ => move g i j
    _ = ∑ i ∈ s, ∑' g : G, ∑ j ∈ t, ∫⁻ ω in Y, a ω (g, i) (1, j) ∂μ := by
        refine sum_congr rfl fun i _ => ?_
        exact (Equiv.inv G).tsum_eq fun g => ∑ j ∈ t, ∫⁻ ω in Y, a ω (g, i) (1, j) ∂μ
    _ = ∑ j ∈ t, ∑' g : G, ∑ i ∈ s, ∫⁻ ω in Y, a ω (g, i) (1, j) ∂μ := by
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
          ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact tsum_congr fun g => sum_comm
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [lintegral_tsum fun g =>
          (Finset.measurable_fun_sum _ fun i _ => ha _ _).aemeasurable]
        exact tsum_congr fun g => (lintegral_finsetSum' _ fun i _ => m _ _).symm

end Transport

/-! ### The dimension lemma -/

theorem tsum_norm_sq_enorm {I : Type*} (v : L2 I) :
    ∑' i, ENNReal.ofReal (‖v i‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [norm_sq_L2, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_L2 v)]

theorem tsum_prod_fin {A B : Type*} [Fintype B] (f : A × B → ℝ≥0∞) :
    ∑' x, f x = ∑' g : A, ∑ j : B, f (g, j) := by
  rw [ENNReal.tsum_prod']
  exact tsum_congr fun g => tsum_fintype _

section Fields

variable {I J Ω : Type*} [DecidableEq I] [DecidableEq J]

/-- The squared entry of `Vₖ`. -/
def entry (T : Ω → L2 J →L[ℂ] L2 I) (k : ℕ) (ω : Ω) (x : I) (y : J) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Vk (T ω) k (e x) y‖ ^ 2)

theorem tsum_entry_col (T : Ω → L2 J →L[ℂ] L2 I) (k : ℕ) (ω : Ω) (x : I) :
    ∑' y, entry T k ω x y = ENNReal.ofReal (‖Vk (T ω) k (e x)‖ ^ 2) :=
  tsum_norm_sq_enorm _

theorem tsum_entry_row (T : Ω → L2 J →L[ℂ] L2 I) (k : ℕ) (ω : Ω) (y : J) :
    ∑' x, entry T k ω x y = ENNReal.ofReal (‖adjoint (Vk (T ω) k) (e y)‖ ^ 2) := by
  rw [← tsum_norm_sq_enorm]
  refine tsum_congr fun x => ?_
  have h : adjoint (Vk (T ω) k) (e y) x = (starRingEnd ℂ) (Vk (T ω) k (e x) y) := by
    rw [← inner_e x, adjoint_inner_right, ← inner_e y, inner_conj_symm]
  rw [entry, h, RCLike.norm_conj]

theorem tsum_entry_row_le (T : Ω → L2 J →L[ℂ] L2 I) (hT : ∀ ω, ‖T ω‖ ≤ 1) (k : ℕ) (ω : Ω)
    (y : J) : ∑' x, entry T k ω x y ≤ {ω | T ω (e y) ≠ 0}.indicator 1 ω := by
  rw [tsum_entry_row]
  by_cases h : T ω (e y) = 0
  · rw [adjoint_Vk_eq_zero (T ω) (hT ω) k h]
    simp
  · rw [Set.indicator_of_mem (s := {ω | T ω (e y) ≠ 0}) h]
    refine ENNReal.ofReal_le_one.2 ((norm_adjoint_Vk_le (T ω) (hT ω) k (e y)).trans ?_)
    rw [norm_e, one_pow]

theorem measurable_entry [Countable I] [Countable J] [MeasurableSpace Ω]
    {T : Ω → L2 J →L[ℂ] L2 I} (hm : MeasOp T) (hT : ∀ ω, ‖T ω‖ ≤ 1) (k : ℕ) (x : I) (y : J) :
    Measurable fun ω => entry T k ω x y := by
  have h : MeasOp fun ω => Vk (T ω) k :=
    hm.adjoint.comp ((hm.comp hm.adjoint).cfc (fun ω => comp_adjoint_nonneg (T ω))
      (fun ω => norm_comp_adjoint_le (T ω) (hT ω)) (continuous_sq k))
  exact ((measurable_coeff (h (e x)) y).norm.pow_const 2).ennreal_ofReal

theorem entry_conj (T : Ω → L2 J →L[ℂ] L2 I) (hT : ∀ ω, ‖T ω‖ ≤ 1) (k : ℕ) (ω ω' : Ω)
    (s : I ≃ I) (t : J ≃ J) (h : ∀ w, T ω' (perm t w) = perm s (T ω w)) (x : I) (y : J) :
    entry T k ω' (s x) (t y) = entry T k ω x y := by
  have h' := Vk_conj (T ω) (perm s) (perm t) (hT ω) k (T ω') h (e x)
  rw [perm_e] at h'
  rw [entry, entry, h', perm_apply, Equiv.symm_apply_apply]

end Fields

/-- The dimension of the closure of the range is the limit of the sums of entries. -/
theorem lintegral_dim_le {I J Ω : Type*} [DecidableEq I] [DecidableEq J] [Countable I]
    [Countable J] [MeasurableSpace Ω] {T : Ω → L2 J →L[ℂ] L2 I} (hm : MeasOp T)
    (hT : ∀ ω, ‖T ω‖ ≤ 1) (ν : Measure Ω) (s : Finset I) (B : ℝ≥0∞)
    (hB : ∀ k, ∑ x ∈ s, ∫⁻ ω, ∑' y, entry T k ω x y ∂ν ≤ B) :
    ∑ x ∈ s, ∫⁻ ω, ENNReal.ofReal (‖(crange (T ω)).starProjection (e x)‖ ^ 2) ∂ν ≤ B := by
  set f : ℕ → Ω → ℝ≥0∞ := fun k ω => ∑ x ∈ s, ∑' y, entry T k ω x y with hf
  have hfm : ∀ k, Measurable (f k) := fun k => Finset.measurable_fun_sum _ fun x _ =>
    measurable_tsum_ennreal fun y => measurable_entry hm hT k x y
  have hlim : ∀ ω, Tendsto (fun k => f k ω) atTop
      (𝓝 (∑ x ∈ s, ENNReal.ofReal (‖(crange (T ω)).starProjection (e x)‖ ^ 2))) := by
    intro ω
    refine tendsto_finsetSum _ fun x _ => ?_
    simp only [tsum_entry_col]
    exact ENNReal.tendsto_ofReal (tendsto_norm_sq_Vk (T ω) (hT ω) (e x))
  have hsm : ∀ x ∈ s, Measurable fun ω =>
      ENNReal.ofReal (‖(crange (T ω)).starProjection (e x)‖ ^ 2) := by
    intro x _
    refine measurable_of_tendsto_metrizable
      (f := fun k ω => ∑' y, entry T k ω x y)
      (fun k => measurable_tsum_ennreal fun y => measurable_entry hm hT k x y)
      (tendsto_pi_nhds.2 fun ω => ?_)
    simp only [tsum_entry_col]
    exact ENNReal.tendsto_ofReal (tendsto_norm_sq_Vk (T ω) (hT ω) (e x))
  rw [← lintegral_finsetSum _ hsm]
  have e1 : ∫⁻ ω, ∑ x ∈ s, ENNReal.ofReal (‖(crange (T ω)).starProjection (e x)‖ ^ 2) ∂ν =
      ∫⁻ ω, liminf (fun k => f k ω) atTop ∂ν :=
    lintegral_congr fun ω => ((hlim ω).liminf_eq).symm
  rw [e1]
  refine (lintegral_liminf_le hfm).trans (liminf_le_of_frequently_le'
    (Frequently.of_forall fun k => ?_))
  rw [hf]
  rw [lintegral_finsetSum _ fun x _ =>
    measurable_tsum_ennreal fun y => measurable_entry hm hT k x y]
  exact hB k

end RankOneMERigidity.Lib.Pull
