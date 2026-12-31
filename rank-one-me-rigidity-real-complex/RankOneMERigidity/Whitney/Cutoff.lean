/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Estimates

/-!
# Square integrable closed forms are Whitney forms of their integrals, up to exact forms

For a closed form `a` which decays on the orbit, `a ∓ W(I a)` is a limit in `L²` of derivatives of
smooth compactly supported forms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset Filter
open scoped ContDiff Topology ENNReal NNReal

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E] [Countable Γ]

/-- A measurable fundamental domain with compact closure, for an invariant measure. -/
structure Domain (c : Cover Γ E) (μ : Measure E) where
  D : Set E
  measurable : MeasurableSet D
  compact : IsCompact (closure D)
  finite : μ D ≠ ⊤
  unique : ∀ y : E, ∃! g : Γ, g • y ∈ D
  invariant : ∀ g : Γ, MeasurePreserving (fun y : E => g • y) μ μ

namespace Domain

variable {c : Cover Γ E} {μ : Measure E} (P : Domain c μ)

theorem exists_rep (y : E) : ∃ g : Γ, ∃ z ∈ P.D, y = g • z := by
  obtain ⟨g, hg, -⟩ := P.unique y
  exact ⟨g⁻¹, g • y, hg, (inv_smul_smul g y).symm⟩

/-- A function bounded by `s g` on `g • D` with `s` square summable is square integrable. -/
theorem lintegral_le {f : E → ℝ≥0∞} (hf : Measurable f) {s : Γ → ℝ≥0∞}
    (h : ∀ g : Γ, ∀ z ∈ P.D, f (g • z) ≤ s g) :
    ∫⁻ y, f y ^ 2 ∂μ ≤ (∑' g : Γ, s g ^ 2) * μ P.D := by
  set T : Γ → Set E := fun g => (fun y : E => g⁻¹ • y) ⁻¹' P.D with hT
  have hTm : ∀ g, MeasurableSet (T g) := fun g => P.measurable.preimage (P.invariant g⁻¹).measurable
  have hcover : (⋃ g, T g) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_
    obtain ⟨g, z, hz, rfl⟩ := P.exists_rep y
    exact ⟨g, by change g⁻¹ • g • z ∈ P.D; rwa [inv_smul_smul]⟩
  have hdisj : Pairwise fun a b => Disjoint (T a) (T b) := by
    intro a b hab
    refine Set.disjoint_left.2 fun y ha hb => hab ?_
    obtain ⟨g, -, hu⟩ := P.unique y
    exact inv_injective ((hu _ ha).trans (hu _ hb).symm)
  rw [← setLIntegral_univ, ← hcover, lintegral_iUnion hTm hdisj, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun g => ?_
  have hm : μ (T g) = μ P.D :=
    (P.invariant g⁻¹).measure_preimage P.measurable.nullMeasurableSet
  rw [← hm, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun y hy => ?_
  have h1 := h g (g⁻¹ • y) hy
  rw [smul_inv_smul] at h1
  exact pow_le_pow_left' h1 2

end Domain

namespace Frame

variable {c : Cover Γ E} (F : Frame c)

/-- A form of degree `n` decays on the orbit. -/
def Decays (a : Graded E) (n : ℕ) : Prop :=
  ∀ B : Set E, IsCompact B → ∃ s : Γ → ℝ≥0, Summable (fun g => (s g : ℝ) ^ 2) ∧
    ∀ g : Γ, ∀ w ∈ B, ‖F.nz a n (g • w)‖ ≤ s g

theorem continuous_nz {b : Graded E} {n : ℕ} (hb : ContDiff ℝ ∞ (b n)) :
    Continuous (F.nz b n) :=
  (RankOneMERigidity.Lib.Forms.contDiff_compForm (n := 0)).continuous.comp
    (hb.continuous.prodMk F.cont_symm)

/-- The cut off functions. -/
noncomputable def bump (c : Cover Γ E) (T : Finset Γ) (y : E) : ℝ := ∑ g ∈ T, c.φ g y

theorem contDiff_bump (T : Finset Γ) : ContDiff ℝ ∞ (bump c T) :=
  ContDiff.sum fun g _ => c.contDiff_φ g

theorem bump_nonneg (T : Finset Γ) (y : E) : 0 ≤ bump c T y := sum_nonneg fun _ _ => c.φ_nonneg _ _

theorem bump_le_one (T : Finset Γ) (y : E) : bump c T y ≤ 1 := by
  classical
  have h := c.sum_φ (isCompact_singleton (x := y)) (T := T ∪ c.near _ (isCompact_singleton (x := y)))
    subset_union_right rfl
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => c.φ_nonneg _ _

theorem hasCompactSupport_bump (T : Finset Γ) : HasCompactSupport (bump c T) := by
  have h : ∀ g : Γ, HasCompactSupport (c.φ g) := by
    intro g
    refine HasCompactSupport.intro (c.χ_compact.image (c.smooth g).continuous) fun y hy => ?_
    unfold Cover.φ
    have h0 : c.χ (g⁻¹ • y) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hy ⟨g⁻¹ • y, hm, smul_inv_smul g y⟩
    rw [h0, zero_div]
  refine HasCompactSupport.intro (T.isCompact_biUnion fun g _ => h g) fun y hy => ?_
  refine sum_eq_zero fun g hg => image_eq_zero_of_notMem_tsupport fun hm => hy ?_
  exact Set.mem_biUnion hg hm

/-- The differential of a cut off function is uniformly bounded. -/
theorem exists_dbump_bound (P : Set E) (hP : IsCompact (Metric.cthickening 1 P))
    (hrep : ∀ y : E, ∃ g : Γ, ∃ z ∈ P, y = g • z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset Γ) (y : E),
      ‖(fderiv ℝ (bump c T) y).comp ((F.L y).symm : E →L[ℝ] E)‖ ≤ C := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := F.exists_dφ_bound
  refine ⟨(c.near _ hP).card * C₀, by positivity, fun T y => ?_⟩
  obtain ⟨g, z, hz, rfl⟩ := hrep y
  set S := (c.near _ hP).image fun x => g * x with hS
  have h0 : ∀ i ∉ S, fderiv ℝ (c.φ i) (g • z) = 0 := by
    intro i hi
    have h1 : ∀ᶠ w in 𝓝 z, c.φ (g⁻¹ * i) w = 0 := by
      refine c.φ_eventually_zero hP (fun hm => hi ?_) ?_
      · exact mem_image.2 ⟨g⁻¹ * i, hm, mul_inv_cancel_left _ _⟩
      · exact Filter.mem_of_superset (Metric.ball_mem_nhds z one_pos) fun w hw =>
          Metric.mem_cthickening_of_dist_le w z 1 P hz (le_of_lt hw)
    have h2 : ∀ᶠ w in 𝓝 (g • z), c.φ i w = 0 := by
      have ht : Tendsto (fun w : E => g⁻¹ • w) (𝓝 (g • z)) (𝓝 z) := by
        have h := (c.smooth g⁻¹).continuous.tendsto (g • z)
        rwa [inv_smul_smul] at h
      filter_upwards [ht.eventually h1] with w hw
      have h3 := c.φ_mul g (g⁻¹ * i) (g⁻¹ • w)
      rw [mul_inv_cancel_left, smul_inv_smul] at h3
      rw [h3, hw]
    have e : c.φ i =ᶠ[𝓝 (g • z)] fun _ => (0 : ℝ) := h2
    rw [e.fderiv_eq, fderiv_fun_const]
  have e : (fderiv ℝ (bump c T) (g • z)).comp ((F.L (g • z)).symm : E →L[ℝ] E) =
      ∑ i ∈ T ∩ S, (fderiv ℝ (c.φ i) (g • z)).comp ((F.L (g • z)).symm : E →L[ℝ] E) := by
    have h1 : fderiv ℝ (bump c T) (g • z) = ∑ i ∈ T ∩ S, fderiv ℝ (c.φ i) (g • z) := by
      unfold bump
      rw [fderiv_fun_sum fun i _ => (c.contDiff_φ i).differentiable (by simp) _]
      refine (sum_subset inter_subset_left fun i hi hn => h0 i fun hm => hn ?_).symm
      exact mem_inter.2 ⟨hi, hm⟩
    rw [h1]
    ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i _).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hC₀
  exact_mod_cast (card_le_card inter_subset_right).trans card_image_le

set_option maxHeartbeats 2000000 in
/-- **The analytic half of Step 4.** -/
theorem exists_exact_approx {μ : Measure E} (P : Domain c μ) (k : ℕ) {a : Graded E}
    (ha : Smooth a) (hcl : D a = 0) (hdec : F.Decays a (k + 1)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ η : Field E k, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      eLpNorm (fun y => (a (k + 1) y + sgn k • c.whit (k + 1) (c.integrals a (k + 1)) (k + 1) y -
        extDeriv η y).compContinuousLinearMap ((F.L y).symm : E →L[ℝ] E)) 2 μ < ε := by
  classical
  set D' := closure P.D with hD'
  have hD'c : IsCompact D' := P.compact
  have hA : IsCompact (Metric.cthickening 1 D') := hD'c.cthickening
  have hrep : ∀ y : E, ∃ g : Γ, ∃ z ∈ D', y = g • z := fun y => by
    obtain ⟨g, z, hz, h⟩ := P.exists_rep y
    exact ⟨g, z, subset_closure hz, h⟩
  -- the bounds
  obtain ⟨B₁, hB₁, C₁, hC₁, h₁⟩ := F.exists_homo_bound k hD'c
  obtain ⟨C₂, hC₂, h₂⟩ := F.exists_whit_bound (k + 1) hA
  set S : Finset (Fin (k + 2) → Γ) :=
    (univ : Finset (Fin (k + 2) → c.near _ hA)).image fun x i => (x i).1 with hS
  obtain ⟨B₃, hB₃, C₃, hC₃, h₃⟩ := F.exists_integrals_bound k S
  obtain ⟨C₄, hC₄, h₄⟩ := F.exists_dbump_bound D' hA hrep
  obtain ⟨s, hs, hsa⟩ := hdec (B₁ ∪ B₃ ∪ D') ((hB₁.union hB₃).union hD'c)
  set K : ℝ := 1 + C₂ * (Fintype.card (Fin (k + 2) → c.near _ hA) * C₃) with hK
  set K' : ℝ := |sgn k| + 1 with hK'
  set Ctot : ℝ := (1 + |sgn k| * (C₂ * (Fintype.card (Fin (k + 2) → c.near _ hA) * C₃))) +
    (k + 1) * (C₄ * C₁) with hCtot
  have hCtot0 : 0 ≤ Ctot := by positivity
  -- the exhaustion
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset Γ, ∀ g : Γ, ∀ᶠ N in atTop, g ∈ T N := by
    haveI : Nonempty Γ := ⟨1⟩
    obtain ⟨e, he⟩ := exists_surjective_nat Γ
    refine ⟨fun N => (range N).image e, fun g => ?_⟩
    obtain ⟨n, hn⟩ := he g
    filter_upwards [eventually_gt_atTop n] with N hN
    exact mem_image.2 ⟨n, mem_range.2 hN, hn⟩
  set h : Field E k := c.homo (k + 1) a k with hh
  set w : Field E (k + 1) := c.whit (k + 1) (c.integrals a (k + 1)) (k + 1) with hw
  have hhs : ContDiff ℝ ∞ h := c.contDiff_homo (k + 1) ha k
  have hws : ContDiff ℝ ∞ w := c.contDiff_glob (fun x => Cover.smooth_const0 _) (k + 1)
  set η : ℕ → Field E k := fun N y => bump c (T N) y • h y with hη
  have hηs : ∀ N, ContDiff ℝ ∞ (η N) := fun N => (contDiff_bump (T N)).smul hhs
  -- the derivative of the cut off form
  have hdη : ∀ N y, extDeriv (η N) y =
      alternatizeUncurryFin ((fderiv ℝ (bump c (T N)) y).smulRight (h y)) +
        bump c (T N) y • (a (k + 1) y + sgn k • w y) := by
    intro N y
    have hb : Smooth (c.homo (k + 1) a) := c.contDiff_homo (k + 1) ha
    have h1 := congrFun (congrFun (D_M (φ := fun _ : Unit => bump c (T N))
      (fun _ => contDiff_bump (T N)) () hb) (k + 1)) y
    have h2 := c.global_homotopy ha hcl k y
    change extDeriv (η N) y = alternatizeUncurryFin ((fderiv ℝ (bump c (T N)) y).smulRight (h y)) +
      bump c (T N) y • extDeriv h y at h1
    change extDeriv h y = a (k + 1) y + sgn k • w y at h2
    rw [h1, h2]
  set r : ℕ → E → E [⋀^Fin (k + 1)]→L[ℝ] ℂ := fun N y =>
    (a (k + 1) y + sgn k • w y - extDeriv (η N) y).compContinuousLinearMap
      ((F.L y).symm : E →L[ℝ] E) with hr
  have hrc : ∀ N, Continuous (r N) := by
    intro N
    have h1 : Continuous fun y => a (k + 1) y + sgn k • w y - extDeriv (η N) y := by
      refine Continuous.sub (Continuous.add (ha (k + 1)).continuous ?_)
        (contDiff_extDeriv (hηs N)).continuous
      exact Continuous.const_smul hws.continuous (sgn k)
    exact (RankOneMERigidity.Lib.Forms.contDiff_compForm (n := 0)).continuous.comp
      (h1.prodMk F.cont_symm)
  -- the uniform bound
  have bound : ∀ N (g : Γ), ∀ z ∈ P.D, ‖r N (g • z)‖ ≤ Ctot * s g := by
    intro N g z hz
    have hz' : z ∈ D' := subset_closure hz
    have hsg : (0 : ℝ) ≤ s g := (s g).2
    have ha1 : ‖F.nz a (k + 1) (g • z)‖ ≤ s g := hsa g z (Or.inr hz')
    have hh1 : ‖F.nz (c.homo (k + 1) a) k (g • z)‖ ≤ C₁ * s g :=
      h₁ a ha g _ hsg (fun v hv => hsa g v (Or.inl (Or.inl hv))) z hz'
    have hw1 : ‖F.nz (c.whit (k + 1) (c.integrals a (k + 1))) (k + 1) (g • z)‖ ≤
        C₂ * (Fintype.card (Fin (k + 2) → c.near _ hA) * C₃) * s g := by
      refine (h₂ (c.integrals a (k + 1)) g z hz').trans ?_
      rw [mul_assoc C₂, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x _ => ?_
      exact h₃ a ha g _ hsg (fun v hv => hsa g v (Or.inl (Or.inr hv))) (fun i => (x i).1)
        (mem_image_of_mem _ (mem_univ x))
    set y := g • z with hy
    set A₁ := F.nz a (k + 1) y with hA₁
    set W₁ := F.nz (c.whit (k + 1) (c.integrals a (k + 1))) (k + 1) y with hW₁
    set Z := (alternatizeUncurryFin ((fderiv ℝ (bump c (T N)) y).smulRight (h y))
      ).compContinuousLinearMap ((F.L y).symm : E →L[ℝ] E) with hZ
    have hZle : ‖Z‖ ≤ (k + 1) * (C₄ * (C₁ * s g)) := by
      have e : Z = alternatizeUncurryFin (((fderiv ℝ (bump c (T N)) y).comp
          ((F.L y).symm : E →L[ℝ] E)).smulRight (F.nz (c.homo (k + 1) a) k y)) := by
        ext v
        change alternatizeUncurryFin ((fderiv ℝ (bump c (T N)) y).smulRight (h y))
          (fun j => (F.L y).symm (v j)) = _
        rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply]
        rfl
      rw [e]
      refine (norm_alternatizeUncurryFin_smulRight_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h₄ (T N) y) hh1 (norm_nonneg _) hC₄)
        (by positivity)
    have e : r N y = (1 - bump c (T N) y) • (A₁ + sgn k • W₁) - Z := by
      simp only [hr]
      rw [hdη]
      ext v
      simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, hA₁, hW₁, hZ,
        nz, hw, sub_smul, one_smul]
      ring
    have h0 := bump_nonneg (c := c) (T N) y
    have h1 := bump_le_one (c := c) (T N) y
    have hb : ‖1 - bump c (T N) y‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    have hAW : ‖A₁ + sgn k • W₁‖ ≤
        (1 + |sgn k| * (C₂ * (Fintype.card (Fin (k + 2) → c.near _ hA) * C₃))) * s g := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul, mul_assoc]
      exact add_le_add ha1 (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _))
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hCtot, add_mul]
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hAW)
      (hZle.trans_eq ?_)
    ring
  -- pointwise convergence
  have lim : ∀ y, ∀ᶠ N in atTop, r N y = 0 := by
    intro y
    have hy : IsCompact (Metric.closedBall y 1) := isCompact_closedBall y 1
    have h1 : ∀ᶠ N in atTop, c.near _ hy ⊆ T N := by
      have := (Finset.eventually_all (c.near _ hy)).2 fun g _ => hT g
      filter_upwards [this] with N hN g hg using hN g hg
    filter_upwards [h1] with N hN
    have h2 : bump c (T N) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.closedBall_mem_nhds y one_pos] with v hv
      exact c.sum_φ hy hN hv
    have h3 : bump c (T N) y = 1 := h2.self_of_nhds
    have h4 : fderiv ℝ (bump c (T N)) y = 0 := by rw [h2.fderiv_eq, fderiv_fun_const]
    have h5 : alternatizeUncurryFin ((0 : E →L[ℝ] ℝ).smulRight (h y)) = 0 := by
      have e : (0 : E →L[ℝ] ℝ).smulRight (h y) = 0 := by
        ext u v
        simp
      rw [e]
      exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ)
    simp only [hr]
    rw [hdη, h3, h4, h5, zero_add, one_smul, sub_self]
    ext v
    rfl
  -- dominated convergence
  have key : Tendsto (fun N => ∫⁻ y, ‖r N y‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
    set G : E → ℝ≥0∞ := fun y => ⨆ N, ‖r N y‖ₑ with hG
    have hGm : Measurable G := Measurable.iSup fun N => (hrc N).enorm.measurable
    have hGle : ∀ g : Γ, ∀ z ∈ P.D, G (g • z) ≤ ENNReal.ofReal Ctot * s g := by
      intro g z hz
      refine iSup_le fun N => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hCtot0]
      exact ENNReal.ofReal_le_ofReal (bound N g z hz)
    have hfin : ∫⁻ y, G y ^ 2 ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (P.lintegral_le hGm hGle)
      refine ENNReal.mul_ne_top ?_ P.finite
      have e : ∀ g, (ENNReal.ofReal Ctot * s g) ^ 2 =
          ENNReal.ofReal (Ctot ^ 2) * ENNReal.ofReal ((s g : ℝ) ^ 2) := by
        intro g
        rw [mul_pow, ENNReal.ofReal_pow hCtot0, ENNReal.ofReal_pow (s g).coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
      simp only [e]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.tsum_ofReal_ne_top
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun N y => ‖r N y‖ₑ ^ 2) (f := fun _ => 0) (fun y => G y ^ 2)
      (fun N => (hrc N).enorm.measurable.pow_const 2)
      (fun N => ae_of_all _ fun y => pow_le_pow_left' (le_iSup (fun N => ‖r N y‖ₑ) N) 2)
      hfin (ae_of_all _ fun y => ?_)
    · simpa using h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lim y] with N hN
      rw [hN, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_pow two_ne_zero]
  have key2 : Tendsto (fun N => eLpNorm (r N) 2 μ) atTop (𝓝 0) := by
    have e : ∀ N, eLpNorm (r N) 2 μ = (∫⁻ y, ‖r N y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
      intro N
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hrc N).aestronglyMeasurable]
      norm_num
    have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp key
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    exact h.congr fun N => (e N).symm
  obtain ⟨N, hN⟩ := (key2.eventually (gt_mem_nhds hε)).exists
  refine ⟨η N, hηs N, ?_, hN⟩
  refine HasCompactSupport.intro (hasCompactSupport_bump (c := c) (T N)) fun y hy => ?_
  change bump c (T N) y • h y = 0
  rw [image_eq_zero_of_notMem_tsupport hy]
  ext v
  simp

end Frame

end RankOneMERigidity.Lib.Whitney
