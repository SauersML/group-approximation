/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Bary.Natural
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

/-!
# Barycentres of mixtures

The barycentre of `cos² s · ν_y + sin² s · Ψ_* ν_z` is continuously differentiable in `(s, y, z)`,
and its derivative in `(y, z)` is the sum of two terms as in the formula of G. Besson, G. Courtois
and S. Gallot for one measure (`mixed_smooth`). The proof writes the mixture as the image of one
smooth density on two copies of the boundary.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Bary

/-! ### More about smooth families -/

namespace SmoothFamily

variable {E E' W Z Z' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace Z]
  [MeasurableSpace Z'] {lam : Measure Z} {lam' : Measure Z'} {U : Set E}

theorem mono {f : E → Z → W} {f' : E → Z → E →L[ℝ] W} (h : SmoothFamily lam U f f') {U' : Set E}
    (ho : IsOpen U') (hs : U' ⊆ U) : SmoothFamily lam U' f f' where
  isOpen := ho
  measurable p hp := h.measurable p (hs hp)
  measurable_deriv p hp := h.measurable_deriv p (hs hp)
  hasFDerivAt p hp := h.hasFDerivAt p (hs hp)
  continuousOn z := (h.continuousOn z).mono hs
  bounded p hp := h.bounded p (hs hp)

/-- A family pulled back by a linear map of the parameters. -/
theorem comp_clm {f : E → Z → W} {f' : E → Z → E →L[ℝ] W} (h : SmoothFamily lam U f f')
    (c : E' →L[ℝ] E) :
    SmoothFamily lam (c ⁻¹' U) (fun p z => f (c p) z) fun p z => f' (c p) z ∘L c where
  isOpen := h.isOpen.preimage c.continuous
  measurable p hp := h.measurable (c p) hp
  measurable_deriv p hp :=
    (continuous_id.clm_comp continuous_const).comp_aestronglyMeasurable
      (h.measurable_deriv (c p) hp)
  hasFDerivAt p hp z := (h.hasFDerivAt (c p) hp z).comp p c.hasFDerivAt
  continuousOn z :=
    (continuous_id.clm_comp continuous_const).comp_continuousOn
      ((h.continuousOn z).comp c.continuous.continuousOn fun _ hp => hp)
  bounded p hp := by
    obtain ⟨C, hC⟩ := h.bounded (c p) hp
    refine ⟨max C (|C| * ‖c‖), ?_⟩
    filter_upwards [c.continuous.continuousAt.eventually hC] with q hq z
    refine ⟨(hq z).1.trans (le_max_left _ _), ?_⟩
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right ((hq z).2.trans (le_abs_self C)) (norm_nonneg _)

/-- A function of the parameter alone. -/
theorem of_const {a : E → W} {a' : E → E →L[ℝ] W} (hU : IsOpen U)
    (ha : ∀ p ∈ U, HasFDerivAt a (a' p) p) (ha' : ContinuousOn a' U) :
    SmoothFamily lam U (fun p _ => a p) fun p _ => a' p where
  isOpen := hU
  measurable _ _ := aestronglyMeasurable_const
  measurable_deriv _ _ := aestronglyMeasurable_const
  hasFDerivAt p hp _ := ha p hp
  continuousOn _ := ha'
  bounded p hp := by
    have h1 : ∀ᶠ q in 𝓝 p, ‖a q‖ < ‖a p‖ + 1 :=
      (ha p hp).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
    have h2 : ∀ᶠ q in 𝓝 p, ‖a' q‖ < ‖a' p‖ + 1 :=
      (ha'.continuousAt (hU.mem_nhds hp)).norm.eventually_lt continuousAt_const (lt_add_one _)
    refine ⟨max (‖a p‖ + 1) (‖a' p‖ + 1), ?_⟩
    filter_upwards [h1, h2] with q h3 h4 _
    exact ⟨h3.le.trans (le_max_left _ _), h4.le.trans (le_max_right _ _)⟩

theorem measurableEmbedding_sumInl : MeasurableEmbedding (Sum.inl : Z → Z ⊕ Z') :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.2 hs⟩

theorem measurableEmbedding_sumInr : MeasurableEmbedding (Sum.inr : Z' → Z ⊕ Z') :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.2 hs⟩

/-- Two families on the disjoint union of two spaces. -/
theorem sumElim {f : E → Z → W} {f' : E → Z → E →L[ℝ] W} {g : E → Z' → W}
    {g' : E → Z' → E →L[ℝ] W} (hf : SmoothFamily lam U f f') (hg : SmoothFamily lam' U g g') :
    SmoothFamily (lam.map Sum.inl + lam'.map Sum.inr) U (fun p => Sum.elim (f p) (g p))
      fun p => Sum.elim (f' p) (g' p) where
  isOpen := hf.isOpen
  measurable p hp := aestronglyMeasurable_add_measure_iff.2
    ⟨measurableEmbedding_sumInl.aestronglyMeasurable_map_iff.2 (hf.measurable p hp),
      measurableEmbedding_sumInr.aestronglyMeasurable_map_iff.2 (hg.measurable p hp)⟩
  measurable_deriv p hp := aestronglyMeasurable_add_measure_iff.2
    ⟨measurableEmbedding_sumInl.aestronglyMeasurable_map_iff.2 (hf.measurable_deriv p hp),
      measurableEmbedding_sumInr.aestronglyMeasurable_map_iff.2 (hg.measurable_deriv p hp)⟩
  hasFDerivAt p hp z := by
    cases z with
    | inl z => exact hf.hasFDerivAt p hp z
    | inr z => exact hg.hasFDerivAt p hp z
  continuousOn z := by
    cases z with
    | inl z => exact hf.continuousOn z
    | inr z => exact hg.continuousOn z
  bounded p hp := by
    obtain ⟨C, hC⟩ := hf.bounded p hp
    obtain ⟨D, hD⟩ := hg.bounded p hp
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD] with q h1 h2 z
    cases z with
    | inl z => exact ⟨(h1 z).1.trans (le_max_left _ _), (h1 z).2.trans (le_max_left _ _)⟩
    | inr z => exact ⟨(h2 z).1.trans (le_max_right _ _), (h2 z).2.trans (le_max_right _ _)⟩

end SmoothFamily

/-- The image of a density. -/
theorem withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {i : α → β}
    (hi : Measurable i) {f : β → ℝ≥0∞} (hf : Measurable f) (ν : Measure α) :
    (ν.map i).withDensity f = (ν.withDensity fun x => f (i x)).map i := by
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_map hs hf hi, Measure.map_apply hi hs,
    withDensity_apply _ (hi hs)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

omit [InnerProductSpace ℝ V] [BorelSpace V] in
/-- A sum of two measures with densities as the image of one measure with a density. -/
theorem weighted_sumElim (ν : Measure (Boundary V)) {Ψ : Boundary V → Boundary V}
    (hΨ : Measurable Ψ) {f g : Boundary V → ℝ} (hf : Measurable f) (hg : Measurable g) :
    weighted (ν.map Sum.inl + ν.map Sum.inr) (Sum.elim id Ψ) (Sum.elim f g) =
      (ν.withDensity fun ξ => ENNReal.ofReal (f ξ)) +
        (ν.withDensity fun ξ => ENNReal.ofReal (g ξ)).map Ψ := by
  have h1 : Measurable fun z : Boundary V ⊕ Boundary V => ENNReal.ofReal (Sum.elim f g z) :=
    (hf.sumElim hg).ennreal_ofReal
  have h2 : Measurable (Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) :=
    measurable_id.sumElim hΨ
  have e1 : (Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) ∘ Sum.inl = id := rfl
  have e2 : (Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) ∘ Sum.inr = Ψ := rfl
  rw [weighted, withDensity_add_measure, Measure.map_add _ _ h2,
    withDensity_map_eq measurable_inl h1, withDensity_map_eq measurable_inr h1,
    Measure.map_map h2 measurable_inl, Measure.map_map h2 measurable_inr, e1, e2]
  simp only [Measure.map_id, Sum.elim_inl, Sum.elim_inr]

namespace Lines

/-- The parameters of a mixture: an angle and two points of the ball. -/
def mixDomain (V : Type*) [NormedAddCommGroup V] : Set (ℝ × V × V) :=
  univ ×ˢ (ball 0 1 ×ˢ ball 0 1)

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isOpen_mixDomain : IsOpen (mixDomain V) :=
  isOpen_univ.prod (isOpen_ball.prod isOpen_ball)

/-- The density of a mixture, on two copies of the boundary. -/
noncomputable def mixDensity (L : Lines V) (h : ℝ) (p : ℝ × V × V) :
    Boundary V ⊕ Boundary V → ℝ :=
  Sum.elim (fun ξ => Real.cos p.1 ^ 2 * Real.exp (-h * L.busemann ξ p.2.1))
    fun ξ => Real.sin p.1 ^ 2 * Real.exp (-h * L.busemann ξ p.2.2)

/-- The mixture `cos² s · ν_y + sin² s · Ψ_* ν_z`. -/
noncomputable def mixed (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ)
    (Ψ : Boundary V → Boundary V) (p : ℝ × V × V) : Measure (Boundary V) :=
  ENNReal.ofReal (Real.cos p.1 ^ 2) • L.visual ν h p.2.1 +
    ENNReal.ofReal (Real.sin p.1 ^ 2) • (L.visual ν h p.2.2).map Ψ

omit [BorelSpace V] in
theorem withDensity_const_mul (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (y : V) :
    (ν.withDensity fun ξ => ENNReal.ofReal (c * Real.exp (-h * L.busemann ξ y))) =
      ENNReal.ofReal c • L.visual ν h y := by
  have h1 : (fun ξ => ENNReal.ofReal (c * Real.exp (-h * L.busemann ξ y))) =
      ENNReal.ofReal c • fun ξ => ENNReal.ofReal (Real.exp (-h * L.busemann ξ y)) :=
    funext fun _ => ENNReal.ofReal_mul hc
  rw [h1, withDensity_smul' _ _ ENNReal.ofReal_ne_top, visual]

variable [FiniteDimensional ℝ V]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem continuous_exp_busemann (L : Lines V) (h : ℝ) {y : V} (hy : y ∈ ball (0 : V) 1) :
    Continuous fun ξ : Boundary V => Real.exp (-h * L.busemann ξ y) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_left L.continuousOn_busemann hy))

omit [FiniteDimensional ℝ V] in
theorem weighted_mixDensity (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ)
    {Ψ : Boundary V → Boundary V} (hΨ : Measurable Ψ) {p : ℝ × V × V} (hp : p ∈ mixDomain V) :
    weighted (ν.map Sum.inl + ν.map Sum.inr) (Sum.elim id Ψ) (L.mixDensity h p) =
      L.mixed ν h Ψ p := by
  have hf : ∀ (c : ℝ) (y : V), y ∈ ball (0 : V) 1 →
      Measurable fun ξ : Boundary V => c * Real.exp (-h * L.busemann ξ y) := fun c y hy =>
    (continuous_const.mul (L.continuous_exp_busemann h hy)).measurable
  rw [mixDensity, weighted_sumElim ν hΨ (hf (Real.cos p.1 ^ 2) p.2.1 hp.2.1)
      (hf (Real.sin p.1 ^ 2) p.2.2 hp.2.2),
    withDensity_const_mul L ν h (sq_nonneg _), withDensity_const_mul L ν h (sq_nonneg _),
    Measure.map_smul, mixed]

/-- The density of the mixture is a smooth family. -/
theorem exists_mixDeriv (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) :
    ∃ w' : ℝ × V × V → Boundary V ⊕ Boundary V → (ℝ × V × V) →L[ℝ] ℝ,
      SmoothFamily (ν.map Sum.inl + ν.map Sum.inr) (mixDomain V) (L.mixDensity h) w' ∧
      (∀ p ξ v v', w' p (Sum.inl ξ) (0, v, v') = Real.cos p.1 ^ 2 *
        (Real.exp (-h * L.busemann ξ p.2.1) * (-h * ⟪L.grad ξ p.2.1, v⟫))) ∧
      ∀ p ξ v v', w' p (Sum.inr ξ) (0, v, v') = Real.sin p.1 ^ 2 *
        (Real.exp (-h * L.busemann ξ p.2.2) * (-h * ⟪L.grad ξ p.2.2, v'⟫)) := by
  have h1 := L.smoothFamily_density h ν measurable_id
  have hcos : ContDiff ℝ 1 fun s : ℝ => Real.cos s ^ 2 := Real.contDiff_cos.pow 2
  have hsin : ContDiff ℝ 1 fun s : ℝ => Real.sin s ^ 2 := Real.contDiff_sin.pow 2
  have h2 : SmoothFamily ν univ (fun (s : ℝ) (_ : Boundary V) => Real.cos s ^ 2)
      fun s _ => fderiv ℝ (fun s : ℝ => Real.cos s ^ 2) s :=
    .of_const isOpen_univ (fun s _ => (hcos.differentiable one_ne_zero s).hasFDerivAt)
      (hcos.continuous_fderiv one_ne_zero).continuousOn
  have h3 : SmoothFamily ν univ (fun (s : ℝ) (_ : Boundary V) => Real.sin s ^ 2)
      fun s _ => fderiv ℝ (fun s : ℝ => Real.sin s ^ 2) s :=
    .of_const isOpen_univ (fun s _ => (hsin.differentiable one_ne_zero s).hasFDerivAt)
      (hsin.continuous_fderiv one_ne_zero).continuousOn
  let c₁ : (ℝ × V × V) →L[ℝ] ℝ × V := (ContinuousLinearMap.fst ℝ ℝ (V × V)).prod
    (ContinuousLinearMap.fst ℝ V V ∘L ContinuousLinearMap.snd ℝ ℝ (V × V))
  let c₂ : (ℝ × V × V) →L[ℝ] ℝ × V := (ContinuousLinearMap.fst ℝ ℝ (V × V)).prod
    (ContinuousLinearMap.snd ℝ V V ∘L ContinuousLinearMap.snd ℝ ℝ (V × V))
  have h4 := ((h2.smul_prod h1).comp_clm c₁).mono isOpen_mixDomain
    fun p hp => ⟨mem_univ _, hp.2.1⟩
  have h5 := ((h3.smul_prod h1).comp_clm c₂).mono isOpen_mixDomain
    fun p hp => ⟨mem_univ _, hp.2.2⟩
  refine ⟨_, h4.sumElim h5, fun p ξ v v' => ?_, fun p ξ v v' => ?_⟩
  · change Real.cos p.1 ^ 2 • (Real.exp (-h * L.busemann ξ p.2.1) • (-h) • ⟪L.grad ξ p.2.1, v⟫) +
      fderiv ℝ (fun s : ℝ => Real.cos s ^ 2) p.1 0 • Real.exp (-h * L.busemann ξ p.2.1) = _
    simp only [map_zero, smul_eq_mul, zero_mul, add_zero]
  · change Real.sin p.1 ^ 2 • (Real.exp (-h * L.busemann ξ p.2.2) • (-h) • ⟪L.grad ξ p.2.2, v'⟫) +
      fderiv ℝ (fun s : ℝ => Real.sin s ^ 2) p.1 0 • Real.exp (-h * L.busemann ξ p.2.2) = _
    simp only [map_zero, smul_eq_mul, zero_mul, add_zero]

variable {L : Lines V} {ν : Measure (Boundary V)} {h : ℝ}

omit [FiniteDimensional ℝ V] in
theorem IsVisual.isProbabilityMeasure_mixed (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Ψ : Boundary V → Boundary V} (hΨ : Measurable Ψ) {p : ℝ × V × V} (hp : p ∈ mixDomain V) :
    IsProbabilityMeasure (L.mixed ν h Ψ p) := by
  haveI := hν.isProbabilityMeasure hL hp.2.1
  haveI := hν.isProbabilityMeasure hL hp.2.2
  haveI := Measure.isProbabilityMeasure_map (μ := L.visual ν h p.2.2) hΨ.aemeasurable
  refine ⟨?_⟩
  rw [mixed, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Real.cos_sq_add_sin_sq, ENNReal.ofReal_one]

omit [FiniteDimensional ℝ V] in
theorem IsVisual.smallAtoms_mixed (hL : L.Homogeneous) (hν : L.IsVisual ν h)
    {Ψ : Boundary V → Boundary V} (hΨ : Admissible ν Ψ) {p : ℝ × V × V} (hp : p ∈ mixDomain V) :
    SmallAtoms (L.mixed ν h Ψ p) := by
  haveI := hν.isProbabilityMeasure_mixed hL hΨ.measurable hp
  refine SmallAtoms.of_noAtoms (IsProbabilityMeasure.ne_zero _) fun ξ => ?_
  have h1 : L.visual ν h p.2.1 {ξ} = 0 := withDensity_absolutelyContinuous _ _ (hν.noAtoms ξ)
  have h2 : (L.visual ν h p.2.2).map Ψ {ξ} = 0 :=
    hΨ.map_singleton (withDensity_absolutelyContinuous _ _) ξ
  rw [mixed, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, h1, h2, smul_zero,
    smul_zero, add_zero]

omit [FiniteDimensional ℝ V] in
theorem integral_visual_eq (L : Lines V) (ν : Measure (Boundary V)) (h : ℝ) {y : V}
    (hy : y ∈ ball (0 : V) 1) {F : Boundary V → ℝ} (hF : AEStronglyMeasurable F ν) :
    ∫ ξ, F ξ ∂(L.visual ν h y) = ∫ ξ, Real.exp (-h * L.busemann ξ y) * F ξ ∂ν := by
  have h1 : weighted ν id (fun ξ => Real.exp (-h * L.busemann ξ y)) = L.visual ν h y := by
    rw [weighted, Measure.map_id, visual]
  have h2 := integral_weighted (lam := ν) (F := F) measurable_id
    (L.continuous_exp_busemann h hy).aestronglyMeasurable (fun _ => (Real.exp_pos _).le)
    (by rw [h1]; exact hF.mono_ac (withDensity_absolutelyContinuous _ _))
  rw [h1] at h2
  exact h2

/-- The barycentre of a mixture depends smoothly on all parameters, and its derivative for a change
of the two points, after a motion that takes the barycentre to the centre. -/
theorem mixed_smooth (hL : L.Homogeneous) (hν : L.IsVisual ν h) {Ψ : Boundary V → Boundary V}
    (hΨ : Admissible ν Ψ) :
    ContDiffOn ℝ 1 (fun p => L.bar (L.mixed ν h Ψ p)) (mixDomain V) ∧
      ∀ p ∈ mixDomain V, ∀ g : L.Motion, g.toFun (L.bar (L.mixed ν h Ψ p)) = 0 → ∀ v v' u : V,
        ⟪L.hess ((L.mixed ν h Ψ p).map g.bd)
            (fderiv ℝ (fun p => g.toFun (L.bar (L.mixed ν h Ψ p))) p (0, v, v')), u⟫ =
          Real.cos p.1 ^ 2 * (-h * ∫ ξ, ⟪L.grad ξ p.2.1, v⟫ * ⟪(g.bd ξ : V), u⟫
            ∂(L.visual ν h p.2.1)) +
          Real.sin p.1 ^ 2 * (-h * ∫ ξ, ⟪L.grad ξ p.2.2, v'⟫ * ⟪(g.bd (Ψ ξ) : V), u⟫
            ∂(L.visual ν h p.2.2)) := by
  haveI := hν.prob
  obtain ⟨w', hw, hl, hr⟩ := L.exists_mixDeriv ν h
  have hΨ' : Measurable (Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) :=
    measurable_id.sumElim hΨ.measurable
  have he : ∀ p ∈ mixDomain V, weighted (ν.map Sum.inl + ν.map Sum.inr) (Sum.elim id Ψ)
      (L.mixDensity h p) = L.mixed ν h Ψ p := fun p hp =>
    L.weighted_mixDensity ν h hΨ.measurable hp
  have h0 : ∀ p ∈ mixDomain V, ∀ z, 0 ≤ L.mixDensity h p z := by
    intro p _ z
    cases z with
    | inl ξ => exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    | inr ξ => exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  obtain ⟨h1, h2⟩ := barSmooth hL _ _ (mixDomain V) (L.mixDensity h) w' inferInstance hΨ' hw h0
    fun p hp => by
      rw [he p hp]
      exact hν.smallAtoms_mixed hL hΨ hp
  refine ⟨h1.congr fun p hp => by rw [he p hp], fun p hp g hg v v' u => ?_⟩
  have h3 := h2 p hp g (by rwa [he p hp]) (0, v, v') u
  have h4 : fderiv ℝ (fun p => g.toFun (L.bar (weighted (ν.map Sum.inl + ν.map Sum.inr)
      (Sum.elim id Ψ) (L.mixDensity h p)))) p =
      fderiv ℝ (fun p => g.toFun (L.bar (L.mixed ν h Ψ p))) p := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_mixDomain.mem_nhds hp] with q hq
    rw [he q hq]
  rw [he p hp, h4] at h3
  rw [h3]
  -- the integral over the two copies of the boundary
  have hgm : ∀ {Θ : Boundary V → Boundary V}, Measurable Θ →
      Measurable fun ξ : Boundary V => ⟪(g.bd (Θ ξ) : V), u⟫ := fun hΘ => by
    have h5 : Continuous fun ξ : Boundary V => ⟪(ξ : V), u⟫ := by fun_prop
    exact h5.measurable.comp (g.bd.measurable.comp hΘ)
  have hi : Integrable (fun z : Boundary V ⊕ Boundary V => w' p z (0, v, v') *
      ⟪(g.bd ((Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) z) : V), u⟫)
      (ν.map Sum.inl + ν.map Sum.inr) := by
    have h5 := (hw.integrable_deriv hp).apply_continuousLinearMap ((0, v, v') : ℝ × V × V)
    have h6 : Measurable fun z : Boundary V ⊕ Boundary V =>
        ⟪(g.bd ((Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) z) : V), u⟫ := by
      have h7 : Continuous fun ξ : Boundary V => ⟪(ξ : V), u⟫ := by fun_prop
      exact h7.measurable.comp (g.bd.measurable.comp hΨ')
    refine h5.mul_bdd (c := ‖u‖) h6.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h7 := abs_real_inner_le_norm
      (g.bd ((Sum.elim id Ψ : Boundary V ⊕ Boundary V → Boundary V) z) : V) u
    rwa [norm_bd, one_mul] at h7
  have hi' := integrable_add_measure.1 hi
  rw [integral_add_measure hi'.1 hi'.2,
    SmoothFamily.measurableEmbedding_sumInl.integral_map,
    SmoothFamily.measurableEmbedding_sumInr.integral_map]
  have hgrad : ∀ {y : V} (_ : y ∈ ball (0 : V) 1) (v : V),
      Continuous fun ξ : Boundary V => ⟪L.grad ξ y, v⟫ := fun hy v =>
    (continuous_left L.continuousOn_grad hy).inner continuous_const
  have m1 : Measurable fun ξ : Boundary V => ⟪L.grad ξ p.2.1, v⟫ * ⟪(g.bd ξ : V), u⟫ :=
    (hgrad hp.2.1 v).measurable.mul (hgm measurable_id)
  have m2 : Measurable fun ξ : Boundary V => ⟪L.grad ξ p.2.2, v'⟫ * ⟪(g.bd (Ψ ξ) : V), u⟫ :=
    (hgrad hp.2.2 v').measurable.mul (hgm hΨ.measurable)
  rw [L.integral_visual_eq ν h hp.2.1 m1.aestronglyMeasurable,
    L.integral_visual_eq ν h hp.2.2 m2.aestronglyMeasurable]
  simp only [← integral_const_mul]
  refine congrArg₂ (· + ·) (integral_congr_ae (ae_of_all _ fun ξ => ?_))
    (integral_congr_ae (ae_of_all _ fun ξ => ?_))
  · simp only [hl, Sum.elim_inl, id]
    ring
  · simp only [hr, Sum.elim_inr]
    ring

end Lines

end HyperbolicLatticeCouplings.Lib.Taut.Bary
