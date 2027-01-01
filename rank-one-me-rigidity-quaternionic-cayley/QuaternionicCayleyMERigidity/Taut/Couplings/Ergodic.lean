/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Fibre
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Almost every fibre over the space of orbits is ergodic

A countable group `Γ` acts on a finite measure space `(X, μ)` and preserves `μ`. Let `κ b` be the
disintegration of `μ` over the space of orbits. Then almost every `κ b` is invariant and ergodic
(`ae_invariant`, `ae_ergodic`). This is the classical ergodic decomposition.

The proof uses Hilbert space only. For a measurable set `A` the function `1_A - κ b (A)` is
orthogonal to all invariant functions in `L²(μ)`, so it is a limit of sums of functions
`f ∘ γ - f`. Such a sum has integral `0` over every invariant set, for almost every `κ b` and for all
invariant sets at once. In the limit, `κ b (A ∩ S) = κ b (A) * κ b (S)` for all invariant `S`. With
`A` from a countable algebra that generates everything one can take `A = S`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableSpace X] {μ : Measure X}

/-- The span of the functions `f ∘ γ - f` in `L²(μ)`. -/
noncomputable def coboundaries (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {v | ∃ (γ : Γ) (f : Lp ℝ 2 μ),
    v = Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) f - f}

omit [Countable Γ] in
/-- A function that is orthogonal to all `f ∘ γ - f` is invariant. -/
theorem invariant_of_mem_orthogonal (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ)
    {w : Lp ℝ 2 μ} (hw : w ∈ (coboundaries hμ).orthogonal) (γ : Γ) :
    ∀ᵐ x ∂μ, w (γ • x) = w x := by
  have h1 : inner ℝ (Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) w - w) w = 0 :=
    (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨γ, w, rfl⟩)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h1
  have h2 : ‖Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) w - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h1, Lp.norm_compMeasurePreserving]
    ring
  have h3 : Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) w = w :=
    sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))
  have h4 := Lp.coeFn_compMeasurePreserving w (hμ γ)
  rw [h3] at h4
  filter_upwards [h4] with x hx
  exact hx.symm

variable [IsFiniteMeasure μ] {κ : Kernel (OrbitSpace Γ X) X} [IsMarkovKernel κ]

/-- Almost every fibre measure is invariant. -/
theorem ae_invariant [MeasurableSpace.CountablyGenerated X]
    (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ)
    (h : IsDisintegration μ (orbitMap Γ) κ) :
    ∀ᵐ b ∂μ.map (orbitMap Γ), ∀ γ : Γ, (κ b).map (fun x => γ • x) = κ b :=
  ae_all_iff.2 fun γ => h.ae_map_eq measurable_orbitMap (hμ γ) (orbitMap_smul γ)

/-- A sum of functions `f ∘ γ - f` has integral `0` over all invariant sets, for almost every
fibre. -/
theorem ae_setIntegral_eq_zero [MeasurableSpace.CountablyGenerated X]
    (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ)
    (h : IsDisintegration μ (orbitMap Γ) κ) {v : Lp ℝ 2 μ} (hv : v ∈ coboundaries hμ) :
    ∀ᵐ b ∂μ.map (orbitMap Γ), Integrable v (κ b) ∧ ∀ S : Set X, MeasurableSet S →
      (∀ γ : Γ, (fun x => γ • x) ⁻¹' S = S) → ∫ x in S, v x ∂κ b = 0 := by
  have hp : Measurable (orbitMap Γ : X → OrbitSpace Γ X) := measurable_orbitMap
  have hint : ∀ f : Lp ℝ 2 μ, Integrable f μ := fun f => (Lp.memLp f).integrable one_le_two
  refine Submodule.span_induction (p := fun (v : Lp ℝ 2 μ) _ => ∀ᵐ b ∂μ.map (orbitMap Γ),
    Integrable v (κ b) ∧ ∀ S : Set X, MeasurableSet S → (∀ γ : Γ, (fun x => γ • x) ⁻¹' S = S) →
      ∫ x in S, v x ∂κ b = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨γ, f, rfl⟩
    filter_upwards [h.ae hp (Lp.coeFn_sub (Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) f) f),
      h.ae hp (Lp.coeFn_compMeasurePreserving f (hμ γ)), h.integrable hp (hint f),
      ae_invariant hμ h] with b h1 h2 h3 h4
    have e : ⇑(Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) f - f : Lp ℝ 2 μ) =ᵐ[κ b]
        fun x => f (γ • x) - f x := by
      filter_upwards [h1, h2] with x u w
      have u' : (Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) f - f : Lp ℝ 2 μ) x =
          (Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) f : Lp ℝ 2 μ) x - f x := u
      have w' : (Lp.compMeasurePreserving (fun x : X => γ • x) (hμ γ) f : Lp ℝ 2 μ) x =
          f (γ • x) := w
      rw [u', w']
    have hmp : MeasurePreserving (fun x : X => γ • x) (κ b) (κ b) := ⟨(hμ γ).measurable, h4 γ⟩
    have h5 : Integrable (fun x => f (γ • x)) (κ b) := hmp.integrable_comp_of_integrable h3
    refine ⟨(h5.sub h3).congr e.symm, fun S hS hSi => ?_⟩
    have h6 : ∫ x in S, f (γ • x) ∂κ b = ∫ x in S, f x ∂κ b := by
      have h7 := setIntegral_map (μ := κ b) (g := fun x : X => γ • x) (f := f) hS
        (by rw [h4 γ]; exact h3.1) (hμ γ).measurable.aemeasurable
      rw [h4 γ, hSi γ] at h7
      exact h7.symm
    rw [integral_congr_ae (ae_restrict_of_ae e), integral_sub h5.restrict h3.restrict, h6, sub_self]
  · filter_upwards [h.ae hp (Lp.coeFn_zero ℝ 2 μ)] with b h1
    have h1' : ((0 : Lp ℝ 2 μ) : X → ℝ) =ᵐ[κ b] fun _ => (0 : ℝ) := h1
    refine ⟨(integrable_const (0 : ℝ)).congr h1'.symm, fun S _ _ => ?_⟩
    exact integral_eq_zero_of_ae (ae_restrict_of_ae h1)
  · intro v w _ _ hv hw
    filter_upwards [hv, hw, h.ae hp (Lp.coeFn_add v w)] with b h1 h2 h3
    have h3' : ((v + w : Lp ℝ 2 μ) : X → ℝ) =ᵐ[κ b] (v : X → ℝ) + (w : X → ℝ) := h3
    refine ⟨(h1.1.add h2.1).congr h3'.symm, fun S hS hSi => ?_⟩
    have h4 : ∫ x in S, (v + w : Lp ℝ 2 μ) x ∂κ b = ∫ x in S, (v x + w x) ∂κ b :=
      integral_congr_ae (ae_restrict_of_ae h3)
    rw [h4, integral_add h1.1.restrict h2.1.restrict, h1.2 S hS hSi, h2.2 S hS hSi, add_zero]
  · intro c v _ hv
    filter_upwards [hv, h.ae hp (Lp.coeFn_smul c v)] with b h1 h2
    have h2' : ((c • v : Lp ℝ 2 μ) : X → ℝ) =ᵐ[κ b] fun x => c * v x := h2
    refine ⟨(h1.1.const_mul c).congr h2'.symm, fun S hS hSi => ?_⟩
    have h4 : ∫ x in S, (c • v : Lp ℝ 2 μ) x ∂κ b = ∫ x in S, c * v x ∂κ b :=
      integral_congr_ae (ae_restrict_of_ae h2)
    rw [h4, integral_const_mul, h1.2 S hS hSi, mul_zero]

/-- The function `1_A - κ b (A)`, where `b` is the orbit of `x`. -/
noncomputable def deviation (κ : Kernel (OrbitSpace Γ X) X) (A : Set X) (x : X) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) x - (κ (orbitMap Γ x)).real A

omit [Countable Γ] in
theorem memLp_deviation {A : Set X} (hA : MeasurableSet A) : MemLp (deviation κ A) 2 μ := by
  have hφ : Measurable fun x : X => (κ (orbitMap Γ x)).real A :=
    (κ.measurable_coe hA).ennreal_toReal.comp measurable_orbitMap
  have h1 : MemLp (fun x : X => (κ (orbitMap Γ x)).real A) 2 μ := by
    refine MemLp.of_bound hφ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  exact (memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ A))).sub h1

variable (μ κ) in
omit [Countable Γ] in
/-- The deviation as an element of `L²(μ)`. -/
noncomputable def deviationLp {A : Set X} (hA : MeasurableSet A) : Lp ℝ 2 μ :=
  MemLp.toLp (deviation κ A) (memLp_deviation hA)

omit [Countable Γ] in
theorem coeFn_deviationLp {A : Set X} (hA : MeasurableSet A) :
    (deviationLp μ κ hA : X → ℝ) =ᵐ[μ] deviation κ A :=
  MemLp.coeFn_toLp (memLp_deviation hA)

/-- The deviation is orthogonal to every invariant function. -/
theorem inner_deviation_eq_zero (h : IsDisintegration μ (orbitMap Γ) κ)
    (hm : ∀ γ : Γ, Measurable fun x : X => γ • x) {A : Set X} (hA : MeasurableSet A)
    {w : Lp ℝ 2 μ} (hw : ∀ γ : Γ, ∀ᵐ x ∂μ, w (γ • x) = w x) :
    inner ℝ w (deviationLp μ κ hA) = 0 := by
  have hp : Measurable (orbitMap Γ : X → OrbitSpace Γ X) := measurable_orbitMap
  obtain ⟨g, hg, hgw⟩ := exists_factor hm (Lp.stronglyMeasurable w).measurable hw 0
  let F : OrbitSpace Γ X × X → ℝ := fun z =>
    g z.1 * (A.indicator (fun _ => (1 : ℝ)) z.2 - (κ z.1).real A)
  have hF : Measurable F := by
    have h1 : Measurable fun z : OrbitSpace Γ X × X => g z.1 := hg.comp measurable_fst
    have h2 : Measurable fun z : OrbitSpace Γ X × X => A.indicator (fun _ => (1 : ℝ)) z.2 :=
      (measurable_const.indicator hA).comp measurable_snd
    have h3 : Measurable fun z : OrbitSpace Γ X × X => (κ z.1).real A :=
      (κ.measurable_coe hA).ennreal_toReal.comp measurable_fst
    exact h1.mul (h2.sub h3)
  have hpi : Measurable fun x : X => (orbitMap Γ x, x) := hp.prodMk measurable_id
  have e : (fun x => inner ℝ (w x) (deviationLp μ κ hA x)) =ᵐ[μ]
      fun x => F (orbitMap Γ x, x) := by
    filter_upwards [hgw, coeFn_deviationLp (μ := μ) (κ := κ) hA] with x h1 h2
    rw [h2, ← h1, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have hFi : Integrable F (μ.map (orbitMap Γ) ⊗ₘ κ) := by
    rw [h.eq]
    exact (integrable_map_measure hF.aestronglyMeasurable hpi.aemeasurable).2
      ((L2.integrable_inner (𝕜 := ℝ) w (deviationLp μ κ hA)).congr e)
  calc inner ℝ w (deviationLp μ κ hA)
      = ∫ x, inner ℝ (w x) (deviationLp μ κ hA x) ∂μ := L2.inner_def _ _
    _ = ∫ x, F (orbitMap Γ x, x) ∂μ := integral_congr_ae e
    _ = ∫ z, F z ∂(μ.map (orbitMap Γ) ⊗ₘ κ) := by
        rw [h.eq]
        exact (integral_map hpi.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ b, ∫ x, F (b, x) ∂κ b ∂μ.map (orbitMap Γ) := Measure.integral_compProd hFi
    _ = 0 := by
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun b => ?_)
        change ∫ x, g b * (A.indicator (fun _ => (1 : ℝ)) x - (κ b).real A) ∂κ b = 0
        have i1 : Integrable (A.indicator fun _ : X => (1 : ℝ)) (κ b) :=
          (integrable_const (1 : ℝ)).indicator hA
        have i2 : Integrable (fun _ : X => (κ b).real A) (κ b) := integrable_const _
        rw [integral_const_mul, integral_sub i1 i2, integral_indicator_const _ hA, integral_const,
          probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul, sub_self, mul_zero]

/-- The deviation is a limit of sums of functions `f ∘ γ - f`, also in the mean. -/
theorem exists_approx (h : IsDisintegration μ (orbitMap Γ) κ)
    (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) {A : Set X} (hA : MeasurableSet A)
    (n : ℕ) : ∃ v ∈ coboundaries hμ,
      ∫⁻ x, ‖deviationLp μ κ hA x - v x‖ₑ ∂μ ≤ (n : ℝ≥0∞)⁻¹ := by
  let a : Lp ℝ 2 μ := deviationLp μ κ hA
  have hcl : a ∈ closure (coboundaries hμ : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
    exact SetLike.mem_coe.2 ((Submodule.mem_orthogonal _ _).2 fun w hw => inner_deviation_eq_zero h
      (fun γ => (hμ γ).measurable) hA (invariant_of_mem_orthogonal hμ hw))
  let C : ℝ≥0∞ := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top μ univ)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨r, hr, hrC⟩ := ENNReal.exists_nnreal_pos_mul_lt hC
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1 hcl r (NNReal.coe_pos.2 hr)
  have h3 : ‖a - v‖ₑ ≤ r := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal (p := r), ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hd.le
  refine ⟨v, hv, ?_⟩
  calc ∫⁻ x, ‖a x - v x‖ₑ ∂μ = ∫⁻ x, ‖(a - v : Lp ℝ 2 μ) x‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub a v] with x hx
        rw [hx, Pi.sub_apply]
    _ = eLpNorm (a - v : Lp ℝ 2 μ) 1 μ := 
        (eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable _).aestronglyMeasurable).symm
    _ ≤ eLpNorm (a - v : Lp ℝ 2 μ) 2 μ * C := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        (Lp.stronglyMeasurable _).aestronglyMeasurable
    _ ≤ r * C := by
        rw [← Lp.eNorm_def]
        gcongr
    _ ≤ (n : ℝ≥0∞)⁻¹ := hrC.le

/-- For almost every fibre, every invariant set is independent of `A`. -/
theorem ae_independent [MeasurableSpace.CountablyGenerated X]
    (h : IsDisintegration μ (orbitMap Γ) κ)
    (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ b ∂μ.map (orbitMap Γ), ∀ S : Set X, MeasurableSet S →
      (∀ γ : Γ, (fun x => γ • x) ⁻¹' S = S) →
        (κ b).real (A ∩ S) = (κ b).real A * (κ b).real S := by
  have hp : Measurable (orbitMap Γ : X → OrbitSpace Γ X) := measurable_orbitMap
  let a : Lp ℝ 2 μ := deviationLp μ κ hA
  choose v hv hvn using exists_approx h hμ hA
  have hmeas : ∀ n, Measurable fun x => ‖a x - v n x‖ₑ := fun n =>
    ((Lp.stronglyMeasurable a).measurable.sub (Lp.stronglyMeasurable (v n)).measurable).enorm
  have h1 : ∀ᵐ b ∂μ.map (orbitMap Γ), ⨅ n, ∫⁻ x, ‖a x - v n x‖ₑ ∂κ b = 0 := by
    have hI : ∫⁻ b, ⨅ n, ∫⁻ x, ‖a x - v n x‖ₑ ∂κ b ∂μ.map (orbitMap Γ) = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
      have h2 : ∫⁻ b, ⨅ n, ∫⁻ x, ‖a x - v n x‖ₑ ∂κ b ∂μ.map (orbitMap Γ) ≤
          ∫⁻ b, ∫⁻ x, ‖a x - v n x‖ₑ ∂κ b ∂μ.map (orbitMap Γ) :=
        lintegral_mono fun b => iInf_le (fun n => ∫⁻ x, ‖a x - v n x‖ₑ ∂κ b) n
      exact not_le.2 hn (h2.trans ((h.lintegral_eq hp (hmeas n)).le.trans (hvn n)))
    exact (lintegral_eq_zero_iff (Measurable.iInf fun n => (hmeas n).lintegral_kernel)).1 hI
  filter_upwards [h1, ae_all_iff.2 fun n => ae_setIntegral_eq_zero hμ h (hv n),
    h.ae hp (coeFn_deviationLp (μ := μ) (κ := κ) hA),
    h.ae_fibre hp (g := fun b => (κ b).real A) (κ.measurable_coe hA).ennreal_toReal,
    h.integrable hp ((Lp.memLp a).integrable one_le_two)] with b e1 e2 e3 e4 e5 S hS hSi
  have e6 : (a : X → ℝ) =ᵐ[κ b] fun x => A.indicator (fun _ => (1 : ℝ)) x - (κ b).real A := by
    filter_upwards [e3, e4] with x u w
    have w' : (κ (orbitMap Γ x)).real A = (κ b).real A := w
    rw [← w']
    exact u
  have e7 : ∫ x in S, a x ∂κ b = (κ b).real (A ∩ S) - (κ b).real A * (κ b).real S := by
    have i1 : Integrable (A.indicator fun _ : X => (1 : ℝ)) ((κ b).restrict S) :=
      (integrable_const (1 : ℝ)).indicator hA
    have i2 : Integrable (fun _ : X => (κ b).real A) ((κ b).restrict S) := integrable_const _
    rw [integral_congr_ae (ae_restrict_of_ae e6), integral_sub i1 i2,
      integral_indicator_const _ hA, integral_const, measureReal_restrict_apply hA,
      measureReal_restrict_apply_univ, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm ((κ b).real S)]
  have e8 : ‖∫ x in S, a x ∂κ b‖ₑ ≤ ⨅ n, ∫⁻ x, ‖a x - v n x‖ₑ ∂κ b := by
    refine le_iInf fun n => ?_
    have e9 : ∫ x in S, a x ∂κ b = ∫ x in S, (a x - v n x) ∂κ b := by
      rw [integral_sub e5.restrict (e2 n).1.restrict, (e2 n).2 S hS hSi, sub_zero]
    rw [e9]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_le_lintegral _ _)
  rw [e1] at e8
  have e9 : ∫ x in S, a x ∂κ b = 0 := enorm_eq_zero.1 (le_antisymm e8 zero_le)
  rw [e7] at e9
  exact sub_eq_zero.1 e9

/-- **Almost every fibre is ergodic.** -/
theorem ae_ergodic [MeasurableSpace.CountablyGenerated X]
    (h : IsDisintegration μ (orbitMap Γ) κ)
    (hμ : ∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) :
    ∀ᵐ b ∂μ.map (orbitMap Γ), ∀ S : Set X, MeasurableSet S →
      (∀ γ : Γ, (fun x => γ • x) ⁻¹' S = S) → κ b S = 0 ∨ κ b Sᶜ = 0 := by
  let 𝒜 : Set (Set X) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have hc : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have halg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have hm : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA => by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  filter_upwards [(ae_ball_iff hc).2 fun A hA => ae_independent h hμ (hm A hA)] with b hb S hS hSi
  have h1 : (κ b).restrict S = κ b S • κ b := by
    refine ext_of_generate_finite 𝒜 hgen (fun s hs t ht _ => halg.inter_mem hs ht)
      (fun A hA => ?_) ?_
    · have h2 := hb A hA S hS hSi
      rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at h2
      rw [Measure.restrict_apply (hm A hA), h2, Measure.smul_apply, smul_eq_mul, mul_comm]
    · rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  by_cases h0 : κ b S = 0
  · exact Or.inl h0
  · right
    have h2 : (κ b).restrict S S = (κ b S • κ b) S := by rw [h1]
    rw [Measure.restrict_apply hS, inter_self, Measure.smul_apply, smul_eq_mul] at h2
    have h3 : κ b S * 1 = κ b S * κ b S := by rw [mul_one]; exact h2
    rw [prob_compl_eq_zero_iff hS]
    exact ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 h3).symm

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
